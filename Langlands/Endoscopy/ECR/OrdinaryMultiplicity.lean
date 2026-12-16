import Langlands.Endoscopy.ECR.SeriesTrace
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # Ordinary multiplicities on series with exchanged pairs -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open TwistedExtension MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A property of ordinary representations, constant on equivalence classes. -/
structure OccurrenceTest (G : Type u) [Group G] [TopologicalSpace G] where
  accepts : SmoothRep.{0,u,v} ℂ G → Prop
  invariant : ∀ {B D : SmoothRep.{0,u,v} ℂ G}, B.representation.Equiv D.representation → accepts B → accepts D

namespace OccurrenceTest
variable (P : OccurrenceTest.{u,v} G) {θ : MulAut G}

/-- An exchanged pair contributes either twice or not at all for such a test. -/
def Symmetric (θ : MulAut G) : Prop := ∀ x : Paired.{u,v} θ,
  P.accepts (x.rep.subrepresentation x.pair.left) ↔
    P.accepts (x.rep.subrepresentation x.pair.right)

private def classes (G : Type u) [Group G] [TopologicalSpace G] :
    Setoid {B : SmoothRep.{0,u,v} ℂ G // B.IsAdmissible ∧ B.IsIrreducible} where
  r B D := Nonempty (B.val.representation.Equiv D.val.representation)
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩,fun e => ⟨e.some.symm⟩,
    fun e d => ⟨e.some.trans d.some⟩⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private def char (q : Quotient (classes.{u,v} G)) :=
  Character.distribution μ q.out.val.representation q.out.property.1

private theorem independent : LinearIndependent ℂ (char.{u,v} μ) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let B (i : s) := i.val.out.val
  have hn : Pairwise fun i j : s => ¬ Nonempty ((B i).representation.Equiv (B j).representation) := by
    intro i j hij h
    apply hij
    apply Subtype.ext
    exact i.val.out_eq.symm.trans ((Quotient.sound (s := classes G) h).trans j.val.out_eq)
  have ht := twistedDistribution_linearIndependent_of_iterate μ (1 : MulAut G) continuous_id
    1 (by decide) (fun _ => rfl) (fun i : s => (B i).representation)
    (fun i => i.val.out.property.1) (fun i => i.val.out.property.2) hn
    (fun _ => 1) (fun _ _ => rfl) (fun _ => Function.injective_id)
  have he (i : s) : twistedDistribution μ (B i).representation i.val.out.property.1 1 =
      char μ i.val := twistedDistribution_one μ _ _
  simp only [he] at ht
  exact ht

/-- A linear extension of the indicator on the ordinary character span. -/
structure Counter where
  eval : Distribution G →ₗ[ℂ] ℂ
  irreducible : ∀ (B : SmoothRep.{0,u,v} ℂ G) (h : B.IsAdmissible), B.IsIrreducible →
    eval (Character.distribution μ B.representation h) = if P.accepts B then 1 else 0

/-- The extension outside the span of irreducible admissible characters is arbitrary. -/
def counter : P.Counter μ := by
  let X := Quotient (classes.{u,v} G)
  let weight (q : X) : ℂ := if P.accepts q.out.val then 1 else 0
  have spl := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp (independent.{u,v} μ))
  let R := spl.choose
  have hR := spl.choose_spec
  let L := (Finsupp.linearCombination ℂ weight).comp R
  have hL (q : X) : L (char μ q) = weight q := by
    have h := LinearMap.congr_fun hR (Finsupp.single q 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at h
    rw [show L (char μ q) = _ from LinearMap.comp_apply _ _ _, h,
      Finsupp.linearCombination_single, one_smul]
  refine ⟨L,fun B hb hi => ?_⟩
  let i : {B : SmoothRep.{0,u,v} ℂ G // B.IsAdmissible ∧ B.IsIrreducible} := ⟨B,hb,hi⟩
  let q := Quotient.mk (classes G) i
  let e : q.out.val.representation.Equiv B.representation := Classical.choice
    (show (classes.{u,v} G) q.out i from Quotient.exact q.out_eq)
  have he : char μ q = Character.distribution μ B.representation hb :=
    Character.distribution_eq_of_equivariant μ _ q.out.property.1 _ hb e.toLinearEquiv
      (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x)
  have hiff : P.accepts q.out.val ↔ P.accepts B := ⟨P.invariant e,P.invariant e.symm⟩
  rw [← he, hL]
  simp only [weight,hiff]

variable {P μ} (C : P.Counter μ) {B : SmoothRep.{0,u,v} ℂ G}
    {T : TwistedExtension θ B.representation}
    {f : List (Fixed.{u,v} θ)} {p : List (Paired.{u,v} θ)}

/-- Count fixed occurrences once and pairs twice. -/
theorem Counter.on_series (hp : P.Symmetric θ) (s : Series B T f p) (h : B.IsAdmissible) :
    C.eval (Character.distribution μ B.representation h) =
      ↑((Finset.univ.filter fun i => P.accepts (f.get i).rep).card +
        2 * (Finset.univ.filter fun j => P.accepts
          ((p.get j).rep.subrepresentation (p.get j).pair.left)).card) := by
  have hx (x : Fixed.{u,v} θ) : C.eval (x.ordinary μ) = if P.accepts x.rep then 1 else 0 :=
    C.irreducible _ x.adm x.simple
  have hy (y : Paired.{u,v} θ) : C.eval (y.ordinary μ) =
      2 * (if P.accepts (y.rep.subrepresentation y.pair.left) then 1 else 0) := by
    unfold Paired.ordinary
    rw [map_add]
    exact (congrArg₂ (· + ·)
      (C.irreducible (y.rep.subrepresentation y.pair.left) (sub_adm y.adm _) y.pair.simpleLeft)
      (C.irreducible (y.rep.subrepresentation y.pair.right) (sub_adm y.adm _) y.pair.simpleRight)).trans
      (by rw [hp y, two_mul])
  rw [s.ordinary μ h, map_add, map_sum, map_sum]
  simp only [hx, hy, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- An ordinary count of at most one must occur entirely among the fixed steps. -/
theorem Counter.fixed_count (hp : P.Symmetric θ) (s : Series B T f p) (h : B.IsAdmissible)
    {k : ℕ} (hk : k ≤ 1) (hc : C.eval (Character.distribution μ B.representation h) = ↑k) :
    (Finset.univ.filter fun i => P.accepts (f.get i).rep).card = k := by
  rw [C.on_series hp s h] at hc
  have := Nat.cast_injective (R := ℂ) hc
  omega

end OccurrenceTest
end Langlands.Endoscopy.ECR
