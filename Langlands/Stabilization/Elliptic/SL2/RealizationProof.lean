import Langlands.Stabilization.Elliptic.SL2.Realization
import Langlands.Endoscopy.EllipticSL2.SchemeProof
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel

/-! # The elliptic torus of SL₂ as regular elliptic centralizer: proof

The split group `SL₂` over a number field is quasi-split by its split pinning and
simply connected; the identity maps form its simply connected derived cover. The
quadratic norm-one embedding `Endoscopy.EllipticSL2.schemeEmbed` with the sections
`Endoscopy.EllipticSL2.rationalSection` is a `TorusModel`. For an arbitrary model,
the preimage torus is the pullback along an identity, so its projection to the
maximal torus is an isomorphism.
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]

/-- The split pinning of `SL₂` supplies its negative geometric Borel. -/
theorem isQuasiSplit_group : IsQuasiSplit (group F) := by
  have := SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of F)
  obtain ⟨p, -⟩ := specialLinearSimplyConnectedPinning F 1
  exact p.isQuasiSplit

/-- Matrix coordinates of an affine point are the coordinates of the same point as a
relative test, transported along the identification of global sections. -/
theorem affinePointsEquiv_eq_map_pointsEquiv (R : CommAlgCat (CommRingCat.of F))
    (x : (algSpec (CommRingCat.of F)).obj (Opposite.op R) ⟶ (group F).X) :
    SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) R x =
      Matrix.SpecialLinearGroup.map
        (Corepresented.affineSectionsAlgEquiv R).toRingEquiv.toRingHom
        (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) _ x) :=
  (Corepresented.map_affineSectionsIso_pointsEquiv
    (SpecialLinear.functor (Fin 2) (CommRingCat.of F))
    (SpecialLinear.corepresentableBy (Fin 2) (CommRingCat.of F)) R x).symm

/-- Over the spectrum of an algebra, the transported coordinates of a rational
norm-one section are the scalar extension of its rational matrix. -/
theorem map_pointsEquiv_rationalSection (d : F) (z : Torus d)
    (R : CommAlgCat (CommRingCat.of F)) :
    Matrix.SpecialLinearGroup.map
        (Corepresented.affineSectionsAlgEquiv R).toRingEquiv.toRingHom
        (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) _
          (toUnit ((algSpec (CommRingCat.of F)).obj (Opposite.op R)) ≫ rationalSection d z)) =
      Matrix.SpecialLinearGroup.map (algebraMap F R) (embed d z) := by
  rw [pointsEquiv_rationalSection, embed_map]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact (Corepresented.affineSectionsAlgEquiv R).commutes _

/-- The matrix of a rational norm-one section over an `F`-algebra is the scalar
extension of the rational matrix. -/
theorem coordinates_extendSection_rationalSection (d : F) (z : Torus d)
    (A : Type) [CommRing A] [Algebra F A] :
    coordinates F A (extendSection F (group F) A (rationalSection d z)) =
      Matrix.SpecialLinearGroup.map (algebraMap F A) (embed d z) :=
  (affinePointsEquiv_eq_map_pointsEquiv (CommAlgCat.of F A) _).trans
    (map_pointsEquiv_rationalSection d z (CommAlgCat.of F A))

/-- The quadratic norm-one embedding with its rational sections is a model. -/
def torusModel [NumberField F] (d : F) [Fact (¬ IsSquare d)] : TorusModel d where
  inclusion := schemeEmbed d
  maximal := (scheme F d).2.2.1
  cover := SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) F
  point := rationalSection d
  matrix z A _ _ := coordinates_extendSection_rationalSection d z A
  centralizer z hz := ⟨mono_schemeEmbed d, range_schemeEmbed d z hz⟩

/-- For every model, the projection from the preimage torus is the projection from a
pullback along the identity of `SL₂`, hence an isomorphism. -/
theorem isIso_scToTorus [NumberField F] {d : F} [Fact (¬ IsSquare d)] (m : TorusModel d) :
    IsIso m.choice.scToTorus := by
  let f := subgroupIntersectionSnd (m.choice.covering ≫ m.choice.derivedInclusion)
    m.choice.inclusion
  have : IsIso (m.choice.covering ≫ m.choice.derivedInclusion) := by
    change IsIso (𝟙 (group F) ≫ 𝟙 (group F))
    infer_instance
  have : IsIso f := by
    change IsIso (pullback.snd (m.choice.covering ≫ m.choice.derivedInclusion)
      m.choice.inclusion)
    infer_instance
  exact ⟨Additive.ofMul (inv f), congrArg Additive.ofMul (IsIso.hom_inv_id f),
    congrArg Additive.ofMul (IsIso.inv_hom_id f)⟩

/-- `SL₂` over a number field is quasi-split and simply connected, every nonsquare
gives a model, and every model has an isomorphic preimage projection. -/
theorem realization : RealizationStatement := by
  intro F _ _
  refine ⟨isQuasiSplit_group, SpecialLinear.isSimplyConnected (Fin 2) F, ?_⟩
  intro d _
  exact ⟨⟨torusModel d⟩, isIso_scToTorus⟩

end Langlands.Stabilization.Elliptic.SL2
