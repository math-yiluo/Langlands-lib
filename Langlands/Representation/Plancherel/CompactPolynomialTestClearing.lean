import Langlands.Representation.Plancherel.ContinuedCompactTestEvaluation
import Langlands.Representation.Plancherel.CompactIntertwiningComposition
import Langlands.Representation.Jacquet.Localization

/-!
# Denominator clearing by compact polynomial tests
-/

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

open Aubert.General Induction UnramifiedOperatorFamily

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : GroupScheme (Spec (CommRingCat.of F))) [TopologicalSpace (rationalPoints L)]

local notation "ν" => (fun ψ => (rationalNormCharacters L ψ).toMul)
local notation "X" => unramifiedCharacters (G := rationalPoints L) ν

section PolynomialSamples

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G)) (hδ : IsUnimodularModulus U hU)
  (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hr : Continuous h.projection)
  (e : rationalPoints L ≃ₜ* M) (hν : ∀ ψ, Continuous (rationalNormCharacters L ψ).toMul)
  (A : SmoothRep ℂ M)
  {Y : Type*} [TopologicalSpace Y] (j : Y → G)

local notation "νM" => (fun ψ => (ν ψ).comp e.symm.toMulEquiv.toMonoidHom)
local notation "ξ" => unramifiedCharactersHomeomorph e ν
local notation "C" => CompactInductionPicture h K A
local notation "sample" => fun (f : C) => compactTestSectionValues L h hU hδ K hP hK hPK hr e hν A f j

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency.types false in
private def compactTestEvaluation (y : Y) (z : X) : C →ₗ[ℂ] A :=
  let k := unramifiedLeviInductionCompactEquiv h hU hδ K hP hK hPK νM
    (fun ψ => (hν ψ).comp e.symm.continuous) hr (ξ z) A
  { toFun := fun f => Induction.eval P _ (k.symm f) (j y)
    map_add' := fun f g => congrArg (fun w => Induction.eval P _ w (j y)) (map_add k.symm f g)
    map_smul' := fun a f => congrArg (fun w => Induction.eval P _ w (j y)) (map_smul k.symm a f) }

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Polynomial compact-picture sections have common local constancy in the
test variable and polynomial values in the character variable. -/
theorem compactTestSectionValues_of_polynomialFamily (hj : Continuous j)
    (f : X → C) (hf : IsPolynomialOn Set.univ (fun z => f z.val)) :
    IsLocallyConstant (fun y z => sample (f z) y z) ∧
      ∀ y, IsPolynomialOn Set.univ (fun z => sample (f z.val) y z.val) := by
  obtain ⟨n, a, g, hg⟩ := hf
  have he (y : Y) (z : X) : sample (f z) y z = ∑ i, (a i).val z • sample (g i) y z := by
    change compactTestEvaluation L h hU hδ K hP hK hPK hr e hν A j y z (f z) = _
    rw [show f z = _ from hg ⟨z, Set.mem_univ _⟩, map_sum]
    simp only [map_smul]
    rfl
  constructor
  · have hh (i : Fin n) : IsLocallyConstant (sample (g i)) :=
      ((compactSectionFamily_isLocallyConstant h hU hδ K hP hK hPK νM
        (fun ψ => (hν ψ).comp e.symm.continuous) hr A (g i)).comp
        (fun v => v ∘ ξ)).comp_continuous hj
    have hs (i : Fin n) : IsLocallyConstant (fun y z => (a i).val z • sample (g i) y z) :=
      (hh i).comp (fun v z => (a i).val z • v z)
    have hsum (s : Finset (Fin n)) :
        IsLocallyConstant (fun y z => ∑ i ∈ s, (a i).val z • sample (g i) y z) := by
      classical
      induction s using Finset.induction_on with
      | empty => exact IsLocallyConstant.of_constant _ (fun y y' => by simp)
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using (hs i).comp₂ ih (fun b c z => b z + c z)
    simpa only [he] using hsum Finset.univ
  · intro y
    have hs (i : Fin n) : IsPolynomialOn Set.univ (fun z => sample (g i) y z.val) := by
      obtain ⟨m, v, hm⟩ := unramifiedCompactExtension_eval_factor h hU hδ K hP hK hPK νM
        (fun ψ => (hν ψ).comp e.symm.continuous) hr A (g i) (j y)
      refine ⟨1, fun _ => unramifiedEvaluationRegular ν (e.symm m), fun _ => v, ?_⟩
      intro z
      simp only [Fin.sum_univ_one, unramifiedEvaluationRegular_apply]
      exact hm (ξ z.val)
    simpa only [he] using IsPolynomialOn.sum Finset.univ
      (f := fun i z => (a i).val z.val • sample (g i) y z.val)
      (fun i _ => (hs i).regular_smul (a i))

end PolynomialSamples

section Continuation

variable {V W E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] (measure : Measure Y) [IsFiniteMeasureOnCompacts measure]
  {Ω D : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters L ψ).toMul))}
  {A : Ω → V →ₗ[ℂ] W}
  (hp : Continuous (rationalValuationImageProjection L)) (hL : IsConnectedReductive L)

include hp hL in
/-- Continue the cross-multiplied compact-test identity with a varying
polynomial input. The identity includes points where the denominator is zero. -/
theorem exists_polynomialEvaluation_of_compactPolynomialTests
    (p : RationalOperatorContinuationData Ω A) (ev : W →ₗ[ℂ] E)
    (f : X → V) (hf : IsPolynomialOn Set.univ (fun z => f z.val))
    (b : Y → X → E) (hlc : IsLocallyConstant b) (hs : HasCompactSupport b)
    (hb : ∀ y, IsPolynomialOn Set.univ (fun z => b y z.val))
    (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω)
    (htest : ∀ z (hz : z ∈ D) (ℓ : E →ₗ[ℂ] ℂ),
      ℓ (ev (A ⟨z, hDΩ hz⟩ (f z))) = ∫ y, ℓ (b y z) ∂measure) :
    ∃ S : X → E, IsPolynomialOn Set.univ (fun z => S z.val) ∧
      ∀ z, ev (p.numerator z (f z)) = p.denominator.val z • S z := by
  let b' (y : Y) (z : (Set.univ : Set X)) := b y z.val
  have hlc' : IsLocallyConstant b' :=
    hlc.comp (fun (g : X → E) (z : (Set.univ : Set X)) => g z.val)
  have hs' : HasCompactSupport b' :=
    hs.comp_left (g := fun (g : X → E) (z : (Set.univ : Set X)) => g z.val) rfl
  let S (z : X) := compactParametricIntegral measure b' hlc' hs' ⟨z, Set.mem_univ _⟩
  have hS : IsPolynomialOn Set.univ (fun z => S z.val) :=
    isPolynomialOn_compactParametricIntegral measure b' hlc' hs' hb
  refine ⟨S, hS, fun z => sub_eq_zero.mp ?_⟩
  have hpoly := ((p.polynomial.apply hf).linearMap ev).sub (hS.regular_smul p.denominator)
  exact rationalUnramifiedPolynomial_eq_zero_of_isOpen L hp hL hD hne
    (show D ⊆ Set.univ from Set.subset_univ _)
    (fun w => ev (p.numerator w.val (f w.val)) - p.denominator.val w.val • S w.val)
    hpoly (by
      intro w hw
      change ev (p.numerator w (f w)) - p.denominator.val w • S w = 0
      have he : ev (A ⟨w, hDΩ hw⟩ (f w)) = S w := by
        apply Module.eval_apply_injective ℂ
        ext ℓ
        exact (htest w hw ℓ).trans
          (compactParametricIntegral_spec measure b' hlc' hs' ⟨w, Set.mem_univ _⟩ ℓ).2.symm
      rw [p.clears ⟨w, hDΩ hw⟩, LinearMap.smul_apply, map_smul, he, sub_self])
    ⟨z, Set.mem_univ _⟩

variable {G : Type*} [Group G]

/-- A polynomial compact representative of a scalar multiple of a Jacquet
class gives a cross-multiplied denominator identity for its evaluation. -/
def CompactJacquetTestClearingStatement
    (p : RationalOperatorContinuationData Ω A) (ev : W →ₗ[ℂ] E)
    (N : Subgroup G) (ρ : X → Representation ℂ G V)
    (c : unramifiedRegularFunctions ν) (v : V) (hDΩ : D ⊆ Ω) : Prop :=
  have := ‹IsFiniteMeasureOnCompacts measure›;
  have := ‹OpensMeasurableSpace Y›;
  IsOpen D → D.Nonempty →
  (∀ z (hz : z ∈ D) (n : N) (w : V),
    ev (A ⟨z, hDΩ hz⟩ (ρ z n w)) = ev (A ⟨z, hDΩ hz⟩ w)) →
  ∀ (f : X → V) (b : Y → X → E),
    IsPolynomialOn Set.univ (fun z => f z.val) →
    IsLocallyConstant b → HasCompactSupport b →
    (∀ y, IsPolynomialOn Set.univ (fun z => b y z.val)) →
    (∀ z ∈ D, Jacquet.Localization.mk (ρ z) N 1 (f z) =
      c.val z • Jacquet.Localization.mk (ρ z) N 1 v) →
    (∀ z (hz : z ∈ D) (ℓ : E →ₗ[ℂ] ℂ),
      ℓ (ev (A ⟨z, hDΩ hz⟩ (f z))) = ∫ y, ℓ (b y z) ∂measure) →
    ∃ S : X → E, IsPolynomialOn Set.univ (fun z => S z.val) ∧
      ∀ z, c.val z • ev (p.numerator z v) = p.denominator.val z • S z

include hp hL in
set_option maxHeartbeats 450000 in
/-- The evaluated operator descends through the Jacquet relations on the
open set of integration. Polynomial uniqueness then gives the clearing
identity over the whole character space. -/
theorem compactJacquetTestClearing
    (p : RationalOperatorContinuationData Ω A) (ev : W →ₗ[ℂ] E)
    (N : Subgroup G) (ρ : X → Representation ℂ G V)
    (c : unramifiedRegularFunctions ν) (v : V) (hDΩ : D ⊆ Ω) :
    CompactJacquetTestClearingStatement L measure p ev N ρ c v hDΩ := by
  intro hD hne hInv f b hf hlc hs hb hclass htest
  obtain ⟨S, hS, he⟩ := exists_polynomialEvaluation_of_compactPolynomialTests
    L measure hp hL p ev f hf b hlc hs hb hD hne hDΩ htest
  refine ⟨S, hS, fun z => ?_⟩
  rw [← he z]
  apply sub_eq_zero.mp
  exact rationalUnramifiedPolynomial_eq_zero_of_isOpen L hp hL hD hne
    (show D ⊆ Set.univ from Set.subset_univ _)
    (fun z => c.val z.val • ev (p.numerator z.val v) - ev (p.numerator z.val (f z.val)))
    ((((p.polynomial v).linearMap ev).regular_smul c).sub
      ((p.polynomial.apply hf).linearMap ev)) (by
      intro w hw
      change c.val w • ev (p.numerator w v) - ev (p.numerator w (f w)) = 0
      let ex := ev.comp (A ⟨w, hDΩ hw⟩)
      let H := Jacquet.Localization.lift (ρ w) N 1 ex
        (fun n y => by simpa only [ex, LinearMap.comp_apply, MonoidHom.one_apply,
          Units.val_one, one_smul] using hInv w hw n y)
      have h := hclass w hw
      rw [← map_smul] at h
      have hv : ev (A ⟨w, hDΩ hw⟩ (f w)) = c.val w • ev (A ⟨w, hDΩ hw⟩ v) := by
        simpa only [H, Jacquet.Localization.lift_mk, map_smul, LinearMap.comp_apply, ex]
          using congrArg H h
      simp only [p.clears ⟨w, hDΩ hw⟩, LinearMap.smul_apply, map_smul, hv,
        smul_comm (c.val w) (p.denominator.val w), sub_self])
    ⟨z, Set.mem_univ _⟩

end Continuation

end Langlands.Plancherel
