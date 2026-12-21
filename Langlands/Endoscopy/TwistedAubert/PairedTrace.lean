import Langlands.Endoscopy.TwistedAubert.PairedFlag

/-! # Twisted traces from individual comparisons of filtration quotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.PairedFlag
open Finset BaseChange MeasureTheory HarmonicAnalysis
open scoped Classical

universe u v
variable {k : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Fin k → Type v} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {T : Module.End ℂ V} (A : PairedFlag T W)
  {G : Type u} [Group G] (ρ : Representation ℂ G V) (π : ∀ i, Representation ℂ G (W i))

abbrev Fixed := {i : Fin k // A.partner i = i}

def moveTo (i j : Fin k) (e : A.partner i = j) : W i ≃ₗ[ℂ] W j := by
  subst j
  exact A.move i

theorem moveTo_apply (i j : Fin k) (e : A.partner i = j) (x : V)
    (hx : x ∈ A.F (i.val+1)) (ht : T x ∈ A.F (j.val+1)) :
    A.p j (T x) = A.moveTo i j e (A.p i x) := by
  subst j
  exact A.compatible i x hx ht

def fixedAction (i : A.Fixed) : Module.End ℂ (W i.val) :=
  (A.moveTo i.val i.val i.property).toLinearMap

/-- The ordinary filtration is by subrepresentations with the given grade
actions. The composite `T ρ(g) T` also preserves the filtration. -/
structure Actions : Prop where
  stable : ∀ a g x, x ∈ A.F a → ρ g x ∈ A.F a
  twice : ∀ a g x, x ∈ A.F a → T (ρ g (T x)) ∈ A.F a
  quotient : ∀ i g x, x ∈ A.F (i.val+1) → A.p i (ρ g x) = π i g (A.p i x)

variable {A ρ π} (H : A.Actions ρ π) (S : A.Splitting)

include H in
theorem off_diagonal (i : Fin k) (hi : A.partner i ≠ i) (g : G) (w : W i) :
    S.q i (ρ g (T (S.s i w))) = 0 := by
  rcases lt_or_gt_of_ne hi with h|h
  · have hx : ρ g (T (S.s i w)) ∈ A.F i.val := A.mono
      (show (A.partner i).val+1 ≤ i.val from h) (H.stable _ _ _ (S.transformed i w))
    rw [S.agrees _ _ (A.mono (Nat.le_succ _) hx), A.lower_zero _ hx]
  · exact S.vanish _ _ (A.mono (show i.val+1 ≤ (A.partner i).val from h)
      (H.twice _ _ _ (S.inside i w)))

include H in
theorem diagonal (i : A.Fixed) (g : G) (w : W i.val) :
    S.q i.val (ρ g (T (S.s i.val w))) = π i.val g (A.fixedAction i w) := by
  have ht := S.transformed i.val w
  rw [i.property] at ht
  rw [S.agrees _ _ (H.stable _ _ _ ht),H.quotient _ _ _ ht,
    A.moveTo_apply _ _ i.property _ (S.inside _ _) ht,S.section_eq]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (hρ : IsAdmissible ρ) (f : SchwartzBruhat G)

private def diagonalTerm (i : Fin k) : finiteRankEnd (W i) :=
  let R := Character.finiteRankIntegratedAction μ ρ hρ f
  ⟨(S.q i ∘ₗ (R.val ∘ₗ T)) ∘ₗ S.s i,
    ((R.property.comp_right T).comp_left (S.q i)).comp_right (S.s i)⟩

private theorem diagonalTerm_apply (i : Fin k) (w : W i) :
    (diagonalTerm S μ hρ f i).val w =
      AlgebraicIntegral.integral μ
        ((Hecke.actionIntegrand ρ hρ.1 f (T (S.s i w))).map (S.q i)) :=
  (AlgebraicIntegral.integral_linearMap _
    (Hecke.actionIntegrand_finMeasSupp μ ρ hρ.1 f (T (S.s i w))) (S.q i)).symm

include H in
private theorem diagonalTerm_zero (i : Fin k) (hi : A.partner i ≠ i) :
    diagonalTerm S μ hρ f i = 0 := by
  apply Subtype.ext
  ext w
  rw [diagonalTerm_apply]
  have he : (Hecke.actionIntegrand ρ hρ.1 f (T (S.s i w))).map (S.q i) = 0 := by
    ext g
    change S.q i (f g • ρ g (T (S.s i w))) = 0
    rw [map_smul,off_diagonal H S i hi,smul_zero]
  rw [he,AlgebraicIntegral.integral_zero]
  rfl

include H in
private theorem diagonalTerm_trace (i : A.Fixed) (hπ : IsAdmissible (π i.val)) :
    FiniteRankEnd.trace (diagonalTerm S μ hρ f i.val) =
      twistedDistribution μ (π i.val) hπ (A.fixedAction i) f := by
  rw [twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext w
  rw [diagonalTerm_apply]
  change _ = AlgebraicIntegral.integral μ
    (Hecke.actionIntegrand (π i.val) hπ.1 f (A.fixedAction i w))
  congr 1
  ext g
  change S.q i.val (f g • ρ g (T (S.s i.val w))) = f g • π i.val g (A.fixedAction i w)
  rw [map_smul,diagonal H S]

include H in
/-- Only fixed indices contribute. The sections used in the proof need
neither commute with the group nor intertwine the two twists. -/
theorem trace (hπ : ∀ i : A.Fixed, IsAdmissible (π i.val)) :
    twistedDistribution μ ρ hρ T f =
      ∑ i : A.Fixed, twistedDistribution μ (π i.val) (hπ i) (A.fixedAction i) f := by
  obtain ⟨S⟩ := A.splitting
  rw [twistedDistribution_apply,FiniteRankEnd.trace_eq_sum_of_resolution S.s S.q S.total]
  let F := fun i => FiniteRankEnd.trace (diagonalTerm S μ hρ f i)
  calc
    ∑ i, F i = ∑ i ∈ univ.filter (fun i => A.partner i = i), F i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      have hn : A.partner i ≠ i := by simpa using hi
      unfold F
      rw [diagonalTerm_zero H S μ hρ f i hn,map_zero]
    _ = ∑ i : A.Fixed, F i.val := sum_subtype _ (fun _ => by simp) F
    _ = _ := sum_congr rfl fun i _ => diagonalTerm_trace H S μ hρ f i (hπ i)

end Langlands.Endoscopy.TwistedAubert.PairedFlag
