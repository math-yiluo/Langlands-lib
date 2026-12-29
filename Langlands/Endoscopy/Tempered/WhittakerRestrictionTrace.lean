import Langlands.Endoscopy.Tempered.WhittakerRestrictionTraceStatement
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Endoscopy.Tempered.PinnedTraceProof
import Langlands.Endoscopy.Tempered.ResidualWhittakerCount
import Langlands.Endoscopy.Tempered.SignedTableAction
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.LinearAlgebra.FiniteRankTraceExact

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker BaseChange
open scoped Classical
universe g x v j i

namespace WhittakerRestriction
section
variable {G : Type g} [Group G] [TopologicalSpace G] {V : Type x}
    [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    (D : Splitting.{g,x,v,i} R) (U : Subgroup G) (χ : U →* ℂˣ)

/-- Count copies, even when the same irreducible occurs more than once. -/
theorem count (h : ∀ a, Outer.AtMostOne U χ (D.rep a)) :
    Module.finrank ℂ (functionals U χ R) =
      ∑ a, if Nontrivial (functionals U χ (D.rep a)) then 1 else 0 := by
  have : ∀ a, FiniteDimensional ℂ (functionals U χ (D.rep a)) := by
    intro a
    rcases h a with h₀ | h₁
    · infer_instance
    · exact Module.finite_of_finrank_eq_succ h₁
  rw [(PinnedTrace.decompose D U χ).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hn
  · exact (h a).resolve_left (not_subsingleton _)
  · have := not_nontrivial_iff_subsingleton.mp hn
    exact Module.finrank_zero_of_subsingleton

private theorem scalar (T : R.IntertwiningMap R) (a : D.I) :
    ∃ c : ℂ, ∀ y, D.proj a (T (D.inc a y)) = c • y := by
  obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism (D.rep a) (D.adm a) (D.irr a)
    ((D.proj a).comp (T.comp (D.inc a)))
  exact ⟨c, fun y => congrArg (fun f : (D.rep a).IntertwiningMap (D.rep a) => f y) hc⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

/-- A diagonal expansion for a splitting whose summands need not be in
the universe of the ambient representation. -/
theorem expansion (ha : IsAdmissible R) (T : R.IntertwiningMap R) (c : D.I → ℂ)
    (hc : ∀ a y, D.proj a (T (D.inc a y)) = c a • y) (f : SchwartzBruhat G) :
    twistedDistribution μ R ha T.toLinearMap f =
      ∑ a, c a * Character.distribution μ (D.rep a) (D.adm a) f := by
  let F : finiteRankEnd V :=
    ⟨(Character.finiteRankIntegratedAction μ R ha f).val.comp T.toLinearMap,
      (Character.finiteRankIntegratedAction μ R ha f).property.comp_right T.toLinearMap⟩
  let P (a : D.I) := (D.proj a).toLinearMap.comp F.val
  have hp (a : D.I) : (P a).HasNoetherianRange := F.property.comp_left _
  let B (a : D.I) : finiteRankEnd V :=
    ⟨(D.inc a).toLinearMap.comp (P a), (hp a).comp_left _⟩
  have res : F = ∑ a, B a := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    ext y
    rw [LinearMap.sum_apply]
    exact (D.total (F.val y)).symm
  change FiniteRankEnd.trace F = _
  rw [res, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd : (⟨(P a).comp (D.inc a).toLinearMap, (hp a).comp_right _⟩ :
      finiteRankEnd (D.V a)) =
      c a • Character.finiteRankIntegratedAction μ (D.rep a) (D.adm a) f := by
    apply Subtype.ext
    ext y
    change D.proj a (Hecke.integratedAction μ R ha.1 f (T (D.inc a y))) =
      c a • Hecke.integratedAction μ (D.rep a) (D.adm a).1 f y
    rw [Hecke.integratedAction_intertwiner μ ha.1 (D.adm a).1, hc, map_smul]
  exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange (P a) (hp a)
    (D.inc a).toLinearMap).trans (by rw [hd, map_smul]; rfl)

end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (U : Subgroup G) (χ : U →* ℂˣ)
    {J : Type j} [Fintype J] {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    {R : ∀ b, Representation ℂ G (X b)} (D : ∀ b, Splitting.{g,x,v,i} (R b))

/-- Interpolate only on equivalence classes and then evaluate on the original family. -/
theorem indicator :
    ∃ f : SchwartzBruhat G, ∀ a, theta μ D a f = if Generic D U χ a then 1 else 0 := by
  let ρ (a : Occ D) := (D a.1).rep a.2
  have ha (a : Occ D) : IsAdmissible (ρ a) := (D a.1).adm a.2
  let E : Setoid (Occ D) :=
    { r := fun a b => Nonempty ((ρ a).Equiv (ρ b))
      iseqv := ⟨fun a => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩ }
  let _ : Fintype (Quotient E) := Fintype.ofFinite _
  have hp : Pairwise fun a b : Quotient E => ¬ Nonempty ((ρ a.out).Equiv (ρ b.out)) := by
    intro a b hab he
    exact hab ((Quotient.out_eq a).symm.trans
      ((Quotient.sound (s := E) he).trans (Quotient.out_eq b)))
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values μ (MulEquiv.refl G)
    (exists_compact_openSubgroup_symm_mem (MulEquiv.refl G) continuous_id
      1 Nat.one_pos (fun _ => rfl))
    (fun a : Quotient E => ρ a.out) (fun a => ha a.out) (fun a => (D a.out.1).irr a.out.2)
    hp (fun _ => 1) (fun _ _ => rfl) (fun _ => Function.injective_id)
    (fun a => if Generic D U χ a.out then 1 else 0)
  refine ⟨f, fun a => ?_⟩
  let q := Quotient.mk E a
  obtain ⟨e⟩ : Nonempty ((ρ q.out).Equiv (ρ a)) := Quotient.mk_out (s := E) a
  let L : functionals U χ (ρ q.out) ≃ₗ[ℂ] functionals U χ (ρ a) :=
    LinearEquiv.ofLinearMap (functionalsComap e.symm.toIntertwiningMap)
      (functionalsComap e.toIntertwiningMap)
      (by ext ℓ y; exact congrArg ℓ.val (e.apply_symm_apply y))
      (by ext ℓ y; exact congrArg ℓ.val (e.symm_apply_apply y))
  have hg : Generic D U χ q.out ↔ Generic D U χ a := by
    change Nontrivial (functionals U χ (ρ q.out)) ↔ Nontrivial (functionals U χ (ρ a))
    constructor
    · intro h
      exact L.injective.nontrivial
    · intro h
      exact L.symm.injective.nontrivial
  have heq := Character.distribution_eq_of_equivariant μ (ρ q.out) (ha _) (ρ a) (ha _)
    e.toLinearEquiv e.toIntertwiningMap.isIntertwining
  have hq := hf q
  rw [twistedDistribution_one, heq, hg] at hq
  exact hq

end
end WhittakerRestriction
open WhittakerRestriction

/-- The rank sum measures all generic copies in the restricted trace. -/
theorem whittakerRestrictionTrace : WhittakerRestrictionTraceStatement.{g,x,v,j,i} := by
  intro G _ _ _ _ _ _ _ _ H hH _ _ _ μ _ ν _ hν hm J _ X _ _ R hR hS T D N ξ hN
    U χ hfix hdim hmult
  let S (b : J) : Representation ℂ H (X b) := (R b).comp H.subtype
  let Z (b : J) := onSubgroup H (T b)
  have hg : FixesGeneric Z D U χ := by
    apply fixesGeneric_of_all
    exact fun b ℓ y => hfix b ((ResidualCount.restrict hN ξ (R b)).symm ℓ) y
  have hn : (∑ a : Occ D, if Generic D U χ a then 1 else 0) = H.index := by
    rw [Fintype.sum_sigma, ← hdim]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(ResidualCount.restrict hN ξ (R b)).finrank_eq]
    exact (count (D b) U χ (hmult b)).symm
  choose c hc using fun a : Occ D => scalar (D a.1) (Z a.1) a.2
  have h1 (a : Occ D) (ha : Generic D U χ a) : c a = 1 := by
    have := CharacterSeparation.nontrivial_of_isIrreducible ((D a.1).irr a.2)
    obtain ⟨y, hy⟩ := exists_ne (0 : (D a.1).V a.2)
    have h := hc a y
    rw [hg a ha, (D a.1).retract] at h
    exact smul_left_injective ℂ hy (h.symm.trans (one_smul ℂ y).symm)
  have hsum : (∑ a, if Generic D U χ a then c a / H.index else 0) = 1 := by
    have hm' : (H.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [← div_self hm']
    conv_rhs => lhs; rw [← hn, Nat.cast_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : Generic D U χ a
    · simp [ha, h1 a ha]
    · simp [ha]
  have hr (f : SchwartzBruhat H) : operatorSum μ R hR T (cosetTest H hH 1 f) =
      operatorSum ν S hS Z f := by
    rw [operatorSum, operatorSum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cosetRestriction H hH μ ν hν (R b) (hR b) (hS b) 1, map_one]
    rfl
  have ht (f : SchwartzBruhat H) : operatorSum μ R hR T (cosetTest H hH 1 f) / H.index =
      ∑ a, c a / H.index * theta ν D a f := by
    rw [hr, operatorSum, LinearMap.sum_apply, Finset.sum_div, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [expansion (D b) ν (hS b) (Z b) (fun k => c ⟨b,k⟩) (fun k => hc ⟨b,k⟩), Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => (div_mul_eq_mul_div _ _ _).symm
  obtain ⟨f,hf⟩ := indicator ν U χ D
  refine ⟨hg, hn, c, hc, h1, hsum, fun f => ⟨hr f, ht f⟩, f, hf, ?_⟩
  simpa only [ht, hf, mul_ite, mul_one, mul_zero] using hsum

end Langlands.Endoscopy.Tempered
