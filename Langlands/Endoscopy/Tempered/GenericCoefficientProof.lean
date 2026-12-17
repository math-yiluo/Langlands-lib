import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Representation.Whittaker.Transport
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Generic occurrences and the trace of an intertwiner -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker

universe g x v j i

section
variable {G : Type g} [Group G] [TopologicalSpace G]
    {U : Subgroup G} {χ : U →* ℂˣ}
    {X : Type x} [AddCommGroup X] [Module ℂ X]
    {R : Representation ℂ G X} (D : Splitting.{g,x,v,i} R)

omit [TopologicalSpace G] in
private theorem has_iff_nontrivial (ρ : Representation ℂ G X) :
    HasFunctional (N := U) (θ := χ) ρ ↔ Nontrivial (functionals U χ ρ) := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨ℓ, 0, fun h => hℓ (congrArg Subtype.val h)⟩
  · intro hn
    obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ ρ)
    exact ⟨ℓ, fun h => hℓ (Subtype.ext h)⟩

private theorem lift_ne_zero (a : D.I)
    (ℓ : functionals U χ (D.rep a)) (hℓ : ℓ ≠ 0) :
    functionalsComap (D.proj a) ℓ ≠ 0 := by
  intro h
  apply hℓ
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  have h' := LinearMap.congr_fun (congrArg Subtype.val h) (D.inc a y)
  change ℓ.val (D.proj a (D.inc a y)) = 0 at h'
  rwa [D.retract] at h'

private theorem unique_of_line (hdim : Module.finrank ℂ (functionals U χ R) = 1) :
    ∃ a, Nontrivial (functionals U χ (D.rep a)) ∧
      ∀ b, Nontrivial (functionals U χ (D.rep b)) → b = a := by
  have hn : Nontrivial (functionals U χ R) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hdim]; exact Nat.one_pos)
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ R)
  have hex : ∃ a, ∃ y, ℓ.val (D.inc a y) ≠ 0 := by
    by_contra! hz
    apply hℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change ℓ.val y = 0
    rw [← D.total y, map_sum]
    exact Finset.sum_eq_zero fun a _ => hz a _
  obtain ⟨a, y, hy⟩ := hex
  refine ⟨a, ⟨functionalsComap (D.inc a) ℓ, 0, ?_⟩, ?_⟩
  · intro h
    exact hy (LinearMap.congr_fun (congrArg Subtype.val h) y)
  · intro b hb
    by_contra hba
    obtain ⟨m, hm⟩ := exists_ne (0 : functionals U χ (D.rep b))
    let η := functionalsComap (D.proj b) m
    have he : η ≠ 0 := lift_ne_zero D b m hm
    have hmem : ℓ ∈ Submodule.span ℂ {η} := by
      rw [(finrank_eq_one_iff_of_nonzero η he).mp hdim]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply hy
    rw [← hc]
    change c * m.val (D.proj b (D.inc a y)) = 0
    rw [D.orthogonal b a hba, map_zero, mul_zero]

private theorem scalarDiagonal (T : R.IntertwiningMap R) (a : D.I) :
    ∃ c : ℂ, ∀ y, D.proj a (T (D.inc a y)) = c • y := by
  obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism (D.rep a) (D.adm a) (D.irr a)
    ((D.proj a).comp (T.comp (D.inc a)))
  exact ⟨c, fun y => congrArg (fun f : (D.rep a).IntertwiningMap (D.rep a) => f y) hc⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

private theorem traceExpansion (ha : IsAdmissible R)
    (T : R.IntertwiningMap R) (c : D.I → ℂ)
    (hc : ∀ a y, D.proj a (T (D.inc a y)) = c a • y) (f : SchwartzBruhat G) :
    BaseChange.twistedDistribution μ R ha T.toLinearMap f =
      ∑ a, c a * Character.distribution μ (D.rep a) (D.adm a) f := by
  let F : finiteRankEnd X :=
    ⟨(Character.finiteRankIntegratedAction μ R ha f).val.comp T.toLinearMap,
      (Character.finiteRankIntegratedAction μ R ha f).property.comp_right T.toLinearMap⟩
  let P (a : D.I) := (D.proj a).toLinearMap.comp F.val
  have hp (a : D.I) : (P a).HasNoetherianRange := F.property.comp_left _
  let S (a : D.I) : finiteRankEnd X :=
    ⟨(D.inc a).toLinearMap.comp (P a), (hp a).comp_left _⟩
  have hF : F = ∑ a, S a := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    exact (D.total (F.val y)).symm
  change FiniteRankEnd.trace F = _
  rw [hF, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdiag : (⟨(P a).comp (D.inc a).toLinearMap, (hp a).comp_right _⟩ :
      finiteRankEnd (D.V a)) =
      c a • Character.finiteRankIntegratedAction μ (D.rep a) (D.adm a) f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change D.proj a (Hecke.integratedAction μ R ha.1 f (T (D.inc a y))) =
      c a • Hecke.integratedAction μ (D.rep a) (D.adm a).1 f y
    rw [Hecke.integratedAction_intertwiner μ ha.1 (D.adm a).1, hc, map_smul]
  exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange (P a) (hp a)
    (D.inc a).toLinearMap).trans (by rw [hdiag, map_smul]; rfl)

end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ)
    {J : Type j} [Fintype J] {X : J → Type x} [∀ b, AddCommGroup (X b)]
    [∀ b, Module ℂ (X b)] {R : ∀ b, Representation ℂ G (X b)}
    (D : ∀ b, Splitting.{g,x,v,i} (R b))

/-- Interpolate on the equivalence classes of the constituents. -/
private theorem testForOccurrences :
    ∃ f : SchwartzBruhat G, ∀ a, theta μ D a f = if Generic D U χ a then 1 else 0 := by
  let V (a : Occ D) := (D a.1).V a.2
  let ρ (a : Occ D) : Representation ℂ G (V a) := (D a.1).rep a.2
  have ha (a : Occ D) : IsAdmissible (ρ a) := (D a.1).adm a.2
  have hi (a : Occ D) : (ρ a).IsIrreducible := (D a.1).irr a.2
  let E : Setoid (Occ D) :=
    { r := fun a b => Nonempty ((ρ a).Equiv (ρ b))
      iseqv := ⟨fun a => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩ }
  let _ : Fintype (Quotient E) := Fintype.ofFinite _
  have hp : Pairwise fun a b : Quotient E => ¬ Nonempty ((ρ a.out).Equiv (ρ b.out)) := by
    intro a b hab he
    apply hab
    exact (Quotient.out_eq a).symm.trans
      ((Quotient.sound (s := E) he).trans (Quotient.out_eq b))
  obtain ⟨f, hf⟩ := BaseChange.exists_twistedDistribution_test_values μ (MulEquiv.refl G)
    (BaseChange.exists_compact_openSubgroup_symm_mem (MulEquiv.refl G) continuous_id
      1 Nat.one_pos (fun _ => rfl))
    (fun a : Quotient E => ρ a.out) (fun a => ha a.out) (fun a => hi a.out)
    hp (fun _ => 1) (fun _ _ => rfl) (fun _ => Function.injective_id)
    (fun a => if Generic D U χ a.out then 1 else 0)
  refine ⟨f, fun a => ?_⟩
  let q := Quotient.mk E a
  obtain ⟨e⟩ : Nonempty ((ρ q.out).Equiv (ρ a)) := Quotient.mk_out (s := E) a
  have hgen : Generic D U χ q.out ↔ Generic D U χ a :=
    (has_iff_nontrivial (U := U) (χ := χ) (ρ q.out)).symm.trans
      ((hasFunctional_iff_of_equiv e).trans (has_iff_nontrivial (ρ a)))
  have heq := Character.distribution_eq_of_equivariant μ (ρ q.out) (ha _) (ρ a) (ha _)
    e.toLinearEquiv e.toIntertwiningMap.isIntertwining
  have hq := hf q
  rw [BaseChange.twistedDistribution_one, heq, hgen] at hq
  exact hq

end

/-- Expand the paired operators by diagonal scalars. Only the unique generic
occurrence contributes to the test separating generic from nongeneric classes. -/
theorem genericCoefficient : GenericCoefficientStatement.{g,x,v,j,i} := by
  intro G _ _ _ _ _ _ _ _ μ _ U χ J _ X _ _ R hR T D b₀ hdim hother hfix
  obtain ⟨i₀, hi, huniq⟩ := unique_of_line (D b₀) hdim
  let a₀ : Occ D := ⟨b₀, i₀⟩
  have hg : Generic D U χ a₀ := hi
  have hu (a : Occ D) (h : Generic D U χ a) : a = a₀ := by
    obtain ⟨b, j⟩ := a
    change Nontrivial (functionals U χ ((D b).rep j)) at h
    by_cases hbb : b = b₀
    · subst b
      exact congrArg (Sigma.mk b₀) (huniq j h)
    · obtain ⟨m, hm⟩ := exists_ne (0 : functionals U χ ((D b).rep j))
      exact (hother b hbb ⟨_, _, lift_ne_zero (D b) j m hm⟩).elim
  choose c hc using fun a : Occ D => scalarDiagonal (D a.1) (T a.1) a.2
  have h1 : c a₀ = 1 := by
    have hn := CharacterSeparation.nontrivial_of_isIrreducible ((D b₀).irr i₀)
    obtain ⟨y, hy⟩ := exists_ne (0 : (D b₀).V i₀)
    have h := hc a₀ y
    rw [hfix a₀ hg, (D a₀.1).retract] at h
    exact smul_left_injective ℂ hy (h.symm.trans (one_smul ℂ y).symm)
  have htrace (f : SchwartzBruhat G) :
      operatorSum μ R hR T f = ∑ a, c a * theta μ D a f := by
    rw [operatorSum, LinearMap.sum_apply, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b _ => traceExpansion (D b) μ (hR b) (T b)
      (fun j => c ⟨b, j⟩) (fun j => hc ⟨b, j⟩) f
  have hsum : (∑ a, if Generic D U χ a then c a else 0) = 1 := by
    rw [Fintype.sum_eq_single a₀]
    · rw [ite_eq_left hg, h1]
    · exact fun a ha => ite_eq_right (mt (hu a) ha)
  obtain ⟨f, hf⟩ := testForOccurrences μ U χ D
  have hval : operatorSum μ R hR T f = 1 := by
    simp only [htrace, hf, mul_ite, mul_one, mul_zero]
    exact hsum
  refine ⟨c, hc, htrace, ⟨a₀, rfl, hg, hu, h1⟩, hsum, f, ?_, hf, hval⟩
  intro h
  rw [h, map_zero] at hval
  exact zero_ne_one hval

end Langlands.Endoscopy.Tempered
