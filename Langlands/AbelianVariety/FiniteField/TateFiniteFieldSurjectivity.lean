import Langlands.AbelianVariety.FiniteField.TateLagrangianRanges
import Langlands.AbelianVariety.FiniteField.TateSplitSurjectivity
import Langlands.AbelianScheme.Tate.InvariantRationalPairingProof

/-! # Surjectivity of the rational Tate endomorphism comparison at a splitting prime -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsAbelianVariety Module
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.PolarizedFiniteLevel AbelianScheme.Tate.PrimeAdic
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Modules Langlands.Scheme.Modules

variable {k : Type u} [Field k] [Finite k]
variable (A : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

set_option quotPrecheck false

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Tₖ" => Scheme.specAlgebraicClosure k
local notation "Λ" => Integral A Tₖ ℓ
local notation "V" => Rational A Tₖ ℓ
local notation "i" => toRational A Tₖ ℓ
local notation "π" => rationalTateFrobenius A ℓ

private instance : IsAbelianVariety A.X :=
  (isAbelianVariety_iff_geometricallyConnected A.X).mpr
    ⟨A.proper, A.smooth, A.geometricallyConnected⟩

local notation "intAct" h => monodromy sₖ (geometricFiberFinite sₖ)
  torsionFiniteEtale A ℓ (primePower_isUnit ℓ h)
local notation "ratAct" h => rationalMonodromy sₖ (geometricFiberFinite sₖ)
  torsionFiniteEtale A ℓ (primePower_isUnit ℓ h)

set_option backward.isDefEq.respectTransparency false in
private theorem rationalTateFrobenius_eq_monodromy [Fintype k]
    (hℓ : (ℓ : k) ≠ 0) (hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤))) :
    π = ((ratAct hℓu) (galoisToFundamentalGroup
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)))).toLinearMap := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  have hint : integralTateFrobenius A ℓ =
      ((intAct hℓu) (galoisToFundamentalGroup σ)).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply (tateModuleEquiv A.X ℓ).injective
    change tateModuleEquiv A.X ℓ (integralTateFrobenius A ℓ x) =
      tateModuleEquiv A.X ℓ (abelianSchemeGaloisRepresentation A.X ℓ hℓ σ x)
    rw [tateModuleEquiv_galois]
    exact (tateModuleEquiv_map ℓ (frobenius A.X) x).trans
      (congrArg (fun (t : Module.End ℤ_[ℓ] (tateModule ℓ A.X)) =>
        t (tateModuleEquiv A.X ℓ x)) tateModuleMap_frobenius_eq_galoisRepresentation)
  exact congrArg (LinearMap.baseChange ℚ_[ℓ]) hint

set_option backward.isDefEq.respectTransparency false in
private theorem rationalTateIntertwiner_commutes_galois
    (hℓ : (ℓ : k) ≠ 0) (hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)))
    (f : rationalTateHomFrobenius A A ℓ)
    (σ : Gal(AlgebraicClosure k/k)) (x : V) :
    f.1 ((ratAct hℓu) (galoisToFundamentalGroup σ) x) =
      (ratAct hℓu) (galoisToFundamentalGroup σ) (f.1 x) := by
  let tσ := ((intAct hℓu) (galoisToFundamentalGroup σ)).toLinearMap
  let r : Module.End ℚ_[ℓ] V := tσ.baseChange ℚ_[ℓ]
  let e := extendTateHomGal A.X A.X ℓ hℓ
  let F : ℚ_[ℓ] ⊗[ℤ_[ℓ]] tateModuleHomGal ℓ A.X A.X →ₗ[ℚ_[ℓ]] Module.End ℚ_[ℓ] V :=
    (rationalTateHomFrobenius A A ℓ).subtype.comp e.toLinearMap
  obtain ⟨z, rfl⟩ := e.surjective f
  have hint (t : tateModuleHomGal ℓ A.X A.X) (y : Λ) :
      (tateHomGalEquivLinearIntertwiners A.X A.X ℓ t).1
          ((intAct hℓu) (galoisToFundamentalGroup σ) y) =
        (intAct hℓu) (galoisToFundamentalGroup σ)
          ((tateHomGalEquivLinearIntertwiners A.X A.X ℓ t).1 y) := by
    apply (tateModuleEquiv A.X ℓ).injective
    simp only [tateHomGalEquivLinearIntertwiners_apply, LinearEquiv.apply_symm_apply]
    change t.1 (tateModuleEquiv A.X ℓ (abelianSchemeGaloisRepresentation A.X ℓ hℓ σ y)) =
      tateModuleEquiv A.X ℓ (abelianSchemeGaloisRepresentation A.X ℓ hℓ σ
        ((tateModuleEquiv A.X ℓ).symm (t.1 (tateModuleEquiv A.X ℓ y))))
    rw [tateModuleEquiv_galois, tateModuleEquiv_galois, LinearEquiv.apply_symm_apply]
    exact t.2 σ _
  change F z (r x) = r (F z x)
  induction z using TensorProduct.inductionOn with
  | tmul c t =>
      let a : Module.End ℤ_[ℓ] Λ := (tateHomGalEquivLinearIntertwiners A.X A.X ℓ t).1
      have hF : F (c ⊗ₜ[ℤ_[ℓ]] t) = c • a.baseChange ℚ_[ℓ] :=
        extendTateHomGal_tmul A.X A.X ℓ hℓ c t
      rw [hF]
      let b : Module.End ℚ_[ℓ] V := a.baseChange ℚ_[ℓ]
      change c • b (r x) = r (c • b x)
      rw [r.map_smul]
      have hc : a.comp tσ = tσ.comp a := LinearMap.ext (hint t)
      have hc' := congrArg (LinearMap.baseChange ℚ_[ℓ]) hc
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hc'
      exact congrArg (fun (l : Module.End ℚ_[ℓ] V) => c • l x) hc'
  | add z w hz hw => rw [F.map_add, LinearMap.add_apply, LinearMap.add_apply, r.map_add, hz, hw]

private theorem rationalTateFrobenius_stable_galois [Module.Finite ℚ (AbelianScheme.End0 A)]
    (hℓ : (ℓ : k) ≠ 0) (hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)))
    (U : Submodule ℚ_[ℓ] V) (hU : U ∈ (π).invtSubmodule)
    (σ : Gal(AlgebraicClosure k/k)) (x : Λ) :
    i ((intAct hℓu) (galoisToFundamentalGroup σ) x) ∈ U ↔ i x ∈ U := by
  obtain ⟨W, hW, hc⟩ := Module.End.isSemisimple_iff.mp
    (rationalTateFrobenius_isSemisimple A ℓ) U hU
  let f := U.projection W hc
  have hf : f ∈ rationalTateHomFrobenius A A ℓ := by
    apply mem_linearIntertwiners_iff.mpr
    intro y
    have hy : y ∈ U ⊔ W := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    have hv' := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem π).mp hU v hv
    have hw' := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem π).mp hW w hw
    simp only [f, _root_.map_add, Submodule.projection_apply_of_mem_left hc hv,
      Submodule.projection_apply_of_mem_left hc hv', Submodule.projection_apply_of_mem_right hc hw,
      Submodule.projection_apply_of_mem_right hc hw', add_zero]
  have hfix (y : V) : f y = y ↔ y ∈ U :=
    ⟨fun h => h ▸ U.projection_apply_mem hc y, U.projection_apply_of_mem_left hc⟩
  let r : V ≃ₗ[ℚ_[ℓ]] V := (ratAct hℓu) (galoisToFundamentalGroup σ)
  change r (i x) ∈ U ↔ i x ∈ U
  have hcomm := rationalTateIntertwiner_commutes_galois A ℓ hℓ hℓu ⟨f, hf⟩ σ (i x)
  change f (r (i x)) = r (f (i x)) at hcomm
  have hmid : f (r (i x)) = r (i x) ↔ f (i x) = i x := by
    rw [hcomm]
    exact r.injective.eq_iff
  exact (hfix _).symm.trans (hmid.trans (hfix _))

set_option maxHeartbeats 1500000 in
/-- Over a finite field, the scalar-extended endomorphisms give the full rational Tate
centralizer at every invertible prime splitting the Frobenius polynomial. -/
theorem extendRationalTateEndAction_range_eq_centralizer_of_finiteField
    [Module.Finite ℚ (AbelianScheme.End0 A)] (hℓ : (ℓ : k) ≠ 0)
    (hs : ((frobeniusMinimalPolynomial A).map (algebraMap ℚ ℚ_[ℓ])).Splits) :
    (extendRationalTateEndAction A ℓ).range =
      Subalgebra.centralizer ℚ_[ℓ] ({π} : Set (Module.End ℚ_[ℓ] V)) := by
  classical
  let : Fintype k := Fintype.ofFinite k
  have hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let P : Prerequisites.{u} :=
    ⟨pullbackTensorComparisonIsIso, mumfordBundlePicardZero, picardZeroUniversalBaseChange,
      picardZeroPullback, pullbackTensorComposition, pullbackTensorUnitCoherence,
      explicitPullbackTensorAssociativity, tensorMonoidalLeftUnitorComparison,
      pullbackTensorSymmetry, dualAbelianBaseChange, polarizationBaseChange⟩
  let W := DualWitness.ofQuasiSeparated A
  obtain ⟨L, hL⟩ := GroupScheme.fieldAmpleExistence k A.toGrp A.smooth A.proper
    A.geometricallyConnected
  obtain ⟨g, hg⟩ := Tate.exists_hasRelativeDimension A
  let lam := lineBundleMumford P A W L
  let B := tateRationalWeilForm P W relativeFiniteWeilTransition ℓ hℓ lam
  have hpol := lineBundleMumford_isPolarization_overField P W L hL
  obtain ⟨halt, hnd⟩ := tateRationalWeilForm_properties P W relativeFiniteWeilTransition ℓ hℓ lam hpol
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  obtain ⟨c, hc, hscale⟩ := tateRationalWeilForm_monodromy_similitude P W
    relativeFiniteWeilTransition ℓ hℓ lam (galoisToFundamentalGroup σ)
  have hsim : ∀ x y, B (π x) (π y) = c * B x y := by
    rw [rationalTateFrobenius_eq_monodromy A ℓ hℓ hℓu]
    exact hscale
  refine extendRationalTateEndAction_range_eq_centralizer_of_split A ℓ hg hℓ hs
    halt hnd hc hsim ?_
  intro U hU hiso hdim
  have hfin := tateFinitenessHypothesis_of_finiteField P A (fieldMumfordDegreeIndex A L) ℓ
    (fieldMumfordDegreeIndex_pos L hL)
  refine exists_tateRange_of_isotropic ℓ P W relativeFiniteWeilTransition hℓ hℓu g hg L hL
    hfin U hdim (fun x hx y hy => hiso hy x hx)
    (rationalTateFrobenius_stable_galois A ℓ hℓ hℓu U hU)
    (extendRationalTateEndAction A ℓ).range.toSubmodule ?_
  intro f
  refine ⟨1 ⊗ₜ[ℚ] endToEnd0 A (CategoryTheory.End.of f), ?_⟩
  change extendRationalTateEndAction A ℓ (1 ⊗ₜ[ℚ] endToEnd0 A (CategoryTheory.End.of f)) =
    rationalMap (Scheme.specAlgebraicClosure k) ℓ f
  rw [extendRationalTateEndAction_tmul, one_smul]
  exact rationalTateIntegralEndAction_apply ℓ (CategoryTheory.End.of f)

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.rationalTateFrobenius_eq_monodromy
#print axioms Langlands.AbelianVariety.rationalTateIntertwiner_commutes_galois
#print axioms Langlands.AbelianVariety.rationalTateFrobenius_stable_galois
#print axioms Langlands.AbelianVariety.extendRationalTateEndAction_range_eq_centralizer_of_finiteField
