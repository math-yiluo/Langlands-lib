import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.Geometry.Building.Kottwitz.CharacterKernelProof
import Langlands.Geometry.Building.Kottwitz.TorusTargetFundamentalMap
import Langlands.Geometry.Building.Kottwitz.TorusCharacterKernelNormLawReduction
import Langlands.Geometry.Building.Kottwitz.ZExtensionRationalKernelReduction

/-! # Evaluating a rational character on a Kottwitz representative -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.ChartHeightImage

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.GaloisPointComparison
open Geometry.Building Geometry.Building.Kottwitz
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "U" => UnramifiedClosure F
local notation "L₀" => (⊥ : IntermediateField U K)

/-- The degree-one intermediate extension has the ground-field normalization. -/
private theorem valuation_bot (x : F) :
    normalizedIntermediateValuation F L₀ (algebraMap F L₀ x) =
      FML.normalizedMultiplicativeValuation F x := by
  let v := normalizedIntermediateValuation F L₀
  have hs : Function.Surjective (algebraMap U L₀) := by
    intro y
    exact ⟨(IntermediateField.botEquiv U K) y, (IntermediateField.botEquiv U K).symm_apply_apply y⟩
  have hv := normalizedIntermediateValuation_spec' F L₀
  have he : (v.comap (algebraMap U L₀)).IsEquiv (MaximalUnramified.valuation F) := by
    intro a b
    change v (algebraMap U L₀ a) ≤ v (algebraMap U L₀ b) ↔ _
    exact (hv.1 _ _).trans ((Valuation.HasExtension.val_map_le_iff
      (LocalGalois.Separable.fixedFieldValuation F) (intermediateValuation F L₀) a b).trans
      (MaximalUnramified.valuation_isEquiv F a b).symm)
  have eq := IntegerNormalization.eq_of_isEquiv_of_surjective _ _ he
    (hv.2.comp hs) (MaximalUnramified.valuation_surjective F)
  rw [IsScalarTower.algebraMap_apply F U L₀]
  exact (congrArg (fun w : Valuation U (WithZero (Multiplicative ℤ)) =>
    w (algebraMap F U x)) eq).trans (MaximalUnramified.valuation_base F x)

/-- For a split torus the norm law over the degree-one splitting field computes
all the character orders of a rational point on any cocharacter representative. -/
private theorem split_order (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsSplitTorus T.toGrp) (x : rationalPoints T.toGrp) (ν : geometricCocharacters F K T)
    (hx : (torusKottwitz F F T hT.isTorus
      (GaloisPoint.extend F U T.toGrp (rationalCoeffEquiv F T.toGrp x))).toAdd =
        inertiaProjection F U K (cocharacterLattice.galoisRepresentation F K T) ν)
    (χ : characterLattice T) :
    latticePairing _ (characterLattice.baseChange (baseMap F K) T χ) ν =
      (Plancherel.rationalCharacterValuation T.toGrp x).toAdd
        ((rationalCharacters.equivCharacterLattice T).symm χ) := by
  let _ : IsAffine T.X.left := torusIsAffine F T hT.isTorus
  have hL := hT.baseChange (baseMap F L₀)
  have hκ := (torusKottwitzExistence F F T hT.isTorus).2.1 L₀ hL
  have hn := normLaw_pow_card F T _ L₀ hL hκ x
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    IntermediateField.finrank_bot, pow_one] at hn
  let f := latticePairing _ (characterLattice.baseChange (baseMap F K) T χ)
  let ρ := cocharacterLattice.galoisRepresentation F K T
  have hf : ∀ i : relativeInertia F U K, f ∘ₗ (ρ.comp (relativeInertia F U K).subtype) i = f := by
    intro i
    apply LinearMap.ext
    intro y
    change latticePairing _ (characterLattice.baseChange (algebraBaseMap F K) T χ)
        (cocharacterLattice.galoisRepresentation F K T i.val y) =
      latticePairing _ (characterLattice.baseChange (algebraBaseMap F K) T χ) y
    rw [latticePairing_galoisRepresentation_right, characterLattice.galoisRepresentation_baseChange]
  have h := congrArg (Representation.Coinvariants.lift _ f hf)
    (hx.symm.trans (congrArg Multiplicative.toAdd hn))
  refine h.trans ?_
  change latticePairing _ (characterLattice.baseChange (baseMap F K) T χ)
      (extendGeometricCocharacters F L₀ K T _) = _
  rw [latticePairing_extendGeometricCocharacters, splitValuation_pairing,
    ← IntegerValuation.rationalCharacterValuation_normalized, IntegerValuation.rationalCharacterValuation_apply]
  let ψ := (rationalCharacters.equivCharacterLattice T).symm χ
  change (IntegerValuation.orderUnits _ (rationalCharacterEval
    (rationalCharacters.baseChange (baseMap F L₀) ψ) (rationalExtend F L₀ T.toGrp x))).toAdd = _
  rw [rationalCharacterEval_extend, IntegerValuation.orderUnits_toAdd,
    IntegerValuation.orderUnits_toAdd]
  exact congrArg (fun z => -WithZero.log z) (valuation_bot F (rationalCharacterEval ψ x : F))

section Reductive
variable {F} {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (a : Choice F G)

/-- The map from a maximal torus to the chosen presentation of the fundamental group. -/
def project : a.lattice K →ₗ[ℤ] fundamentalGroup F G K hG :=
  (a.comparison K (chosenChoice F G hG)).comp (a.projection K)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Compute the induced map to a torus on representatives in any presentation. -/
private theorem project_map (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (p : G ⟶ T.toGrp) (ν : a.lattice K) :
    torusFundamentalComparison F K T hT (fundamentalGroupMap F K G T.toGrp hG
        hT.isConnectedReductive_of_fieldSplitting p (project hG a ν)) =
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (Additive.ofMul (a.inclusion ≫ p) : a.torus ⟶ T) := by
  let b := chosenChoice F G hG
  let hD := hT.isConnectedReductive_of_fieldSplitting
  let c := chosenChoice F T.toGrp hD
  let BC := CommGroupScheme.baseChange (algebraBaseMap F K)
  have hm := (algebraicFundamentalGroupMap F K G T.toGrp hG hD a c p).2.2.2 b c
  rw [(algebraicFundamentalGroupComparison F K T.toGrp hD).2.1 c, LinearMap.id_comp] at hm
  have hp : b.mapTo K c p (project hG a ν) = a.mapTo K c p (a.projection K ν) :=
    DFunLike.congr_fun hm.symm (a.projection K ν)
  change torusFundamentalComparison F K T hT (b.mapTo K c p (project hG a ν)) = _
  rw [hp, Choice.mapTo_projection_of_isTorus K hT, torusFundamentalComparison_spec]
  change (ν ≫ BC.map (Choice.torusTargetHom hT a c p)) ≫ BC.map (Additive.ofMul c.inclusion) = _
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hd : Choice.torusTargetHom hT a c p ≫ (Additive.ofMul c.inclusion : c.torus ⟶ T) =
      Additive.ofMul (a.inclusion ≫ p) :=
    congrArg Additive.ofMul (Choice.torusTargetHom_comp_inclusion hT a c p)
  rw [hd]

/-- The rational Kottwitz pairing with a character is its positive order. -/
theorem character_order (g : rationalPoints G) (ν : a.lattice K)
    (hg : (reductiveInvariantInclusion F G hG (reductiveKottwitzRational F G hG g)).toAdd =
      fundamentalInertiaProjection F U K G hG (project hG a ν))
    (χ : rationalCharacters G) :
    latticePairing _ (characterLattice.baseChange (algebraBaseMap F K) a.torus
        (characterRestrict a.inclusion χ)) ν =
      (Plancherel.rationalCharacterValuation G g).toAdd χ := by
  let T := Gm (Spec (CommRingCat.of F))
  have ht : IsSplitTorus T.toGrp := isSplitTorus_gm
  let hD := ht.isTorus.isConnectedReductive_of_fieldSplitting
  let p : G ⟶ T.toGrp := χ.toMul
  let x := rationalPoints.map p g
  let f : a.torus ⟶ T := Additive.ofMul (a.inclusion ≫ p)
  have h := rationalKottwitz_map_of_inputs reductiveKottwitzFunctoriality
    reductiveKottwitzDescent_assembled F G T.toGrp hG hD p g
  rw [hg, ((fundamentalInertiaMapStatement F U K).1 G T.toGrp hG hD p).2.1,
    (reductiveKottwitzDescent_assembled.2 F T.toGrp hD).2.2] at h
  have hh := congrArg (torusInertiaComparison F U K T ht.isTorus) h
  rw [(reductiveKottwitzFunctoriality F F).2 T ht.isTorus,
    (torusInertiaComparison_proof F U K T ht.isTorus).2.1, project_map] at hh
  have e := split_order F T ht x _ hh (𝟙 T)
  rw [latticePairing_apply, Category.assoc, ← characterLattice.baseChange_precomp,
    Category.comp_id] at e
  have eval : rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm (𝟙 T)) x =
      rationalCharacterEval χ g := by
    unfold x
    rw [← rationalCharacterEval_characterRestrict]
    change rationalCharacterEval (Additive.ofMul (p ≫ 𝟙 T.toGrp)) g = _
    rw [Category.comp_id]
    rfl
  change gmEndEquiv K (ν ≫ characterLattice.baseChange (algebraBaseMap F K) a.torus f) =
    (Plancherel.fieldOrderUnits F (rationalCharacterEval
      ((rationalCharacters.equivCharacterLattice T).symm (𝟙 T)) x)).toAdd at e
  rw [eval] at e
  exact e

end Reductive
end Langlands.Endoscopy.Weighted.Facet.ChartHeightImage
