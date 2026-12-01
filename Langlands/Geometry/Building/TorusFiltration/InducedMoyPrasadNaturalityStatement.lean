import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadTransport

/-! # Naturality and presentation independence of the induced Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped NNReal

namespace Langlands.Geometry.Building

/-- The induced case of KP Proposition B.6.9 on minimal congruent quotients: for an induced
torus `T` over the maximal unramified extension `K` of a nonarchimedean local field `F` and
depths `0 < r ≤ s ≤ 2r` (equal depths included),
1. the comparison `T(K)_r / T(K)_s ≅ t(K)_r / t(K)_s` obtained from any embedded Weil
   presentation of `T` equals `minimalCongruentMoyPrasadOfInduced`, the comparison obtained
   from the chosen presentation;
2. for every homomorphism `f : T ⟶ U` to an induced torus `U` and every class `q` of
   `T(K)_r / T(K)_s`, the comparison of `U` at the image of `q` under `f` is the image under the
   differential of `f` of the comparison of `T` at `q`.

Both tori are affine because they are induced (`IsInducedTorus.isAffine`). -/
def InducedMoyPrasadNaturalityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    (hT : IsInducedTorus T) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r),
    letI : IsAffine T.X.left := hT.isAffine
    (∀ P : InducedWeilPresentation F T,
      minimalCongruentMoyPrasadOfWeilIso F T hT P.E P.iso r s hr hrs hs =
        minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs) ∧
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (hU : IsInducedTorus U) (f : T ⟶ U),
      letI : IsAffine U.X.left := hU.isAffine
      ∀ q : minimalCongruentQuotient F T hT.isTorus r s,
        minimalCongruentMoyPrasadOfInduced F U hU r s hr hrs hs
            (minimalCongruentQuotientMap F hT.isTorus hU.isTorus f r s q) =
          Multiplicative.ofAdd (minimalCongruentLieQuotientMap F hT.isTorus hU.isTorus f r s
            (Multiplicative.toAdd (minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs q)))

end Langlands.Geometry.Building
