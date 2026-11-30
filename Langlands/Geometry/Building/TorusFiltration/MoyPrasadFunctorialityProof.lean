import Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements

/-! # Functoriality of the integer-shift torus Moy–Prasad homomorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

attribute [local irreducible] minimalCongruentModel IntegralModel.congruenceLieHom

set_option maxHeartbeats 1000000 in
/-- The torus Moy–Prasad homomorphism of KP Proposition B.10.16 is functorial in the torus. -/
theorem minimalCongruentMoyPrasadFunctoriality :
    MinimalCongruentMoyPrasadFunctorialStatement.{u} := by
  intro F _ _ _ _ T U _ _ hT hU f
  refine ⟨map_minimalCongruentLie_le F T hT hU f, ?_⟩
  intro h𝔩 hF r s hr hrs hs
  let : IsDiscreteValuationRing (fixedFieldIntegers F) := (fixedFieldIntegers_strictHenselian F).1
  let n := torusMoyPrasadLevel r hr
  have hn : n ≤ 2 * n := by
    rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  have hm : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
    rw [PNat.mul_coe, PNat.val_ofNat]
  let M := minimalCongruentModel F T hT (torusMoyPrasadBase r)
  let N := minimalCongruentModel F U hU (torusMoyPrasadBase r)
  obtain ⟨φ⟩ : Nonempty (M.val.Hom N.val (CommGroupScheme.groupHom f)) := by
    apply exists_hom_of_map_integralPoints_le IntegralModel.smoothHomExtension F M.property.1 rfl
    rw [M.property.2.2, N.property.2.2]
    exact minimalCongruentFunctoriality F T U hT hU f _
  let eT := MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr).symm
  let eU := MulEquiv.subgroupCongr (congruenceSubgroupAt_torusMoyPrasadLevel F U hU r hr).symm
  let cT := M.val.congruenceLieHom M.property.1 hn hm
  let cU := N.val.congruenceLieHom N.property.1 hn hm
  let lT := minimalCongruentMoyPrasadLieMap F T hT h𝔩 r s hr hs
  let lU := minimalCongruentMoyPrasadLieMap F U hU h𝔩 r s hr hs
  let fLie := minimalCongruentLieQuotientMap F hT hU f r s
  have pointComparison (g : minimalCongruentPoints F T hT r) :
      eU (minimalCongruentPointsMap F hT hU f r g) = φ.congruenceSubgroupMap n (eT g) :=
    Subtype.ext rfl
  have lieProjection (q : M.val.congruenceLieQuotient n (2 * n)) :
      lU (φ.congruenceLieQuotientMap n (2 * n) q) = fLie (lT q) := by
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  have modelSquare (g : M.val.congruenceSubgroupAt n) :
      Multiplicative.toAdd (cU (φ.congruenceSubgroupMap n g)) =
        φ.congruenceLieQuotientMap n (2 * n) (Multiplicative.toAdd (cT g)) :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun
      (hF (fixedFieldIntegers F) (inertiaFixedField F) T.toGrp U.toGrp M.val N.val
        M.property.1 N.property.1 (CommGroupScheme.groupHom f) φ n (2 * n) hn hm) g)
  apply MonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let gU := minimalCongruentPointsMap F hT hU f r g
  change minimalCongruentMoyPrasad F U hU h𝔩 hF r s hr hrs hs
      (QuotientGroup.mk gU) =
    fLie.toAddMonoidHom.toMultiplicative
      (minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs (QuotientGroup.mk g))
  have sourceValue :
      minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs (QuotientGroup.mk g) =
        Multiplicative.ofAdd (lT (Multiplicative.toAdd (cT (eT g)))) :=
    (minimalCongruentMoyPrasad_mk F T hT h𝔩 hF r s hr hrs hs g).trans
      (minimalCongruentMoyPrasadHom_apply F T hT h𝔩 r s hr hs g)
  have targetValue :
      minimalCongruentMoyPrasad F U hU h𝔩 hF r s hr hrs hs (QuotientGroup.mk gU) =
        Multiplicative.ofAdd (lU (Multiplicative.toAdd (cU (eU gU)))) :=
    (minimalCongruentMoyPrasad_mk F U hU h𝔩 hF r s hr hrs hs gU).trans
      (minimalCongruentMoyPrasadHom_apply F U hU h𝔩 r s hr hs gU)
  have quotientSquare : lU (Multiplicative.toAdd (cU (eU gU))) =
      fLie (lT (Multiplicative.toAdd (cT (eT g)))) := calc
    _ = lU (Multiplicative.toAdd (cU (φ.congruenceSubgroupMap n (eT g)))) :=
      congrArg (fun x => lU (Multiplicative.toAdd (cU x))) (pointComparison g)
    _ = lU (φ.congruenceLieQuotientMap n (2 * n) (Multiplicative.toAdd (cT (eT g)))) :=
      congrArg (fun x => lU x) (modelSquare (eT g))
    _ = _ := lieProjection _
  exact targetValue.trans ((congrArg Multiplicative.ofAdd quotientSquare).trans
    (congrArg (fun x => fLie.toAddMonoidHom.toMultiplicative x) sourceValue).symm)

end Langlands.Geometry.Building
