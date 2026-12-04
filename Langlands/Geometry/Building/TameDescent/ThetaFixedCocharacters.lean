import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.Geometry.Building.TameDescent.ThetaFixedFacet
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.CocharacterCentralizers
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.SplitCentralEmbedding
import Langlands.GroupScheme.Rational.SplitComponentCocharacters
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.Representation.Plancherel.RenardActualLattice

/-! # Detecting fixed torus homomorphisms from short steps and characters -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable Langlands.BruhatTits

namespace Langlands.GroupScheme

variable {B : Scheme.{u}} {A T : CommGroupScheme B}

/-- Homomorphisms of commutative groups out of a split torus are determined
on all cocharacters. -/
theorem IsSplitTorus.hom_ext_of_cocharacters (hA : IsSplitTorus A.toGrp)
    {f g : A ⟶ T} (h : ∀ ν : cocharacterLattice A, ν ≫ f = ν ≫ g) : f = g := by
  obtain ⟨I, _, π, ν, hsum⟩ := hA.exists_sum_comp_eq_id
  calc
    f = (∑ j, π j ≫ ν j) ≫ f := by rw [hsum, Category.id_comp]
    _ = (∑ j, π j ≫ ν j) ≫ g := by
      simp only [Preadditive.sum_comp, Category.assoc, h]
    _ = g := by rw [hsum, Category.id_comp]

end Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v H)

set_option maxHeartbeats 1500000 in
/-- The reduced direction and the restrictions of ambient rational
characters jointly determine each actual cocharacter of a chart torus. -/
theorem cocharacter_eq_of_direction_eq_of_characters
    (ν ν' : cocharacterLattice B.S)
    (hdir : B.cocharacterDirection ν = B.cocharacterDirection ν')
    (hχ : ∀ χ : rationalCharacters H, CommGroupScheme.groupHom ν ≫ B.i ≫ χ.toMul =
      CommGroupScheme.groupHom ν' ≫ B.i ≫ χ.toMul) : ν = ν' := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : ConnectedSpace H.X.left := B.isConnectedReductive.connectedSpace
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hδ : ν - ν' ∈ centralCocharacters B.i := by
    apply rootAnnihilatorCentrality k H B.S hS B.i (ν - ν')
    intro α hα
    have h := congrArg (rootForm B.i ⟨α, hα⟩) hdir
    rw [B.rootForm_cocharacterDirection, B.rootForm_cocharacterDirection] at h
    rw [map_sub, sub_eq_zero]
    exact_mod_cast h
  obtain ⟨A, a, ha⟩ := (splitComponentStatement k H B.isConnectedReductive).1
  obtain ⟨f, hf, _, _⟩ := ha.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  rw [← ha.range_cocharacterMapInt_eq_centralCocharacters f hf] at hδ
  obtain ⟨w, hw⟩ := hδ
  obtain ⟨hinj, hindex⟩ := characterRestriction k H B.isConnectedReductive A a ha
  let : (characterRestrict a).range.FiniteIndex := hindex
  let E := Cartan.restrictionEvaluationEquiv ha.1.1.1 a hinj
  have he : E ((1 : ℝ) ⊗ₜ[ℤ] w) = 0 := by
    apply AddMonoidHom.ext
    intro χ
    have hχδ : (ν - ν') ≫ Cartan.characterRestriction B.i χ = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact congrArg Additive.ofMul (hχ χ)
    have hwχ : w ≫ Cartan.characterRestriction a χ = 0 := by
      have hcomp : Cartan.characterRestriction a χ = f ≫ Cartan.characterRestriction B.i χ := by
        change Additive.ofMul (a ≫ χ.toMul) =
          Additive.ofMul (CommGroupScheme.groupHom f ≫ B.i ≫ χ.toMul)
        rw [← Category.assoc, hf]
      rw [hcomp, ← Category.assoc]
      change (cocharacterMapInt f w) ≫ Cartan.characterRestriction B.i χ = 0
      rw [hw]
      exact hχδ
    change (Cartan.restrictionEvaluationEquiv ha.1.1.1 a hinj ((1 : ℝ) ⊗ₜ[ℤ] w)) χ = 0
    rw [Cartan.restrictionEvaluationEquiv_apply, Cartan.restrictionEvaluation_apply, eval_tmul,
      one_mul, latticePairing_apply, hwχ, AddEquiv.map_zero, Int.cast_zero]
  have hw0 : w = 0 := by
    apply Langlands.Plancherel.RenardCartan.cocharacter_tmul_injective ha.1.1.1
    apply E.injective
    change E ((1 : ℝ) ⊗ₜ[ℤ] w) = E ((1 : ℝ) ⊗ₜ[ℤ] (0 : cocharacterLattice A))
    rw [he, TensorProduct.tmul_zero, E.map_zero]
  apply sub_eq_zero.mp
  rw [← hw, hw0, map_zero]

end IntegerValuationBuildingData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : BuildingData F H} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm B.ReducedBuilding}

local notation "K" => inertiaFixedField F

variable {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}

set_option maxHeartbeats 1500000 in
/-- If the torus homomorphism and its image under the action both factor
through the same chart torus, their reduced directions agree whenever the
short steps of the former are fixed. Its ambient character values are
already invariant when it is conjugate to a pointwise-fixed homomorphism. -/
theorem IsThetaBuildingAction.torusHom_eq_of_fixed_steps
    (hρ : IsThetaBuildingAction F θ B ρ) (t : Θ) (g : rationalPoints H)
    (f f' : S ⟶ B.S) (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ H) (q : rationalPoints H) (hi : i ≫ (θ t).asIso.hom = i)
    (hf : i ≫ (H.innerIso q).hom = CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom)
    (hf' : CommGroupScheme.groupHom f' ≫ B.i ≫ (H.innerIso g).hom =
      (CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom) ≫ (θ t).asIso.hom)
    (a : B.Apartment) (ha : ρ t (g • B.apartmentMap a) = g • B.apartmentMap a)
    (hstep : ∀ ν : cocharacterLattice S, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ρ t (g • B.apartmentMap (ε • B.cocharacterDirection (ν ≫ f) +ᵥ a)) =
        g • B.apartmentMap (ε • B.cocharacterDirection (ν ≫ f) +ᵥ a)) :
    f' = f := by
  apply hS.hom_ext_of_cocharacters
  intro ν
  obtain ⟨π, hπ⟩ := exists_order_eq_one F
  let u := CocharacterUniformizer.cocharacterPoints K S (-ν) π
  have hpoint (m : S ⟶ B.S) :
      rationalPoints.map (CommGroupScheme.groupHom m ≫ B.i ≫ (H.innerIso g).hom) u •
        (g • B.apartmentMap a) = g • B.apartmentMap (B.cocharacterDirection (ν ≫ m) +ᵥ a) :=
    B.cocharacterPoint_smul_translatedApartmentMap_of_factor m π hπ g ν a
  let b := B.cocharacterDirection (ν ≫ f) +ᵥ a
  let b' := B.cocharacterDirection (ν ≫ f') +ᵥ a
  have hb : ρ t (g • B.apartmentMap b) = g • B.apartmentMap b' := by
    change ρ t (g • B.apartmentMap (B.cocharacterDirection (ν ≫ f) +ᵥ a)) =
      g • B.apartmentMap (B.cocharacterDirection (ν ≫ f') +ᵥ a)
    rw [← hpoint f, hρ.map_smul, ha, ← rationalPoints.map_comp_apply, ← hf', hpoint f']
  obtain ⟨ε, hε, hε', hfix⟩ := hstep ν
  have he := hρ.map_translatedApartmentMap_lineMap t g g a b a b' ha hb hε.le hε'
  simp only [b, b', AffineMap.lineMap_apply, vadd_vsub] at he
  have hcoords := B.translatedApartmentMap_injective B.apartmentMap_injective g (he.symm.trans hfix)
  have hv := congrArg (fun x : B.Apartment => x -ᵥ a) hcoords
  simp only [vadd_vsub] at hv
  apply B.cocharacter_eq_of_direction_eq_of_characters _ _
    (smul_right_injective (TranslationSpace B.i) hε.ne' hv)
  intro χ
  have hconj : (i ≫ (H.innerIso q).hom) ≫ (θ t).asIso.hom =
      i ≫ (H.innerIso (rationalPoints.map (θ t).asIso.hom q)).hom := by
    rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, hi]
    rfl
  have hχ : (CommGroupScheme.groupHom f' ≫ B.i ≫ (H.innerIso g).hom) ≫ χ.toMul =
      (CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom) ≫ χ.toMul := by
    rw [hf', ← hf, hconj]
    simp only [Category.assoc, DominantMultiple.innerIso_hom_comp_character]
  have hc : CommGroupScheme.groupHom f' ≫ B.i ≫ χ.toMul =
      CommGroupScheme.groupHom f ≫ B.i ≫ χ.toMul := by
    simpa only [Category.assoc, DominantMultiple.innerIso_hom_comp_character] using hχ
  change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f') ≫ B.i ≫ χ.toMul =
    (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f) ≫ B.i ≫ χ.toMul
  simpa only [Category.assoc] using congrArg (CommGroupScheme.groupHom ν ≫ ·) hc

end MaximalUnramified
end Langlands.Geometry.Building
