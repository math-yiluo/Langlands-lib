import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximal
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget

/-! # Proof: a torus conjugate on separably closed points to the pinned torus is maximal

This module proves `ConjugatingIsoMaximalTorusStatement` (`conjugatingIsoMaximalTorus`).

* `IsConjugatingIso.groupHom_comp_baseChange_eq` upgrades the agreement on `K`-points of
  `IsConjugatingIso d i h e` to the equality `i_K ∘ e = Int(h) ∘ ῑ` of homomorphisms
  `T̄_K → G_K`, using that the split torus `T̄_K` is reduced with dense `K`-points.
* Hence `i_K = Int(h) ∘ ῑ ∘ e⁻¹` is a maximal torus of `G_K`, since the pinned torus `ῑ` is.
* Closed immersions descend along the fpqc morphism `Spec K → Spec F`, so `i` is a closed
  subgroup, and `IsMaximalTorus.of_baseChange` gives that `i` is a maximal torus of `G`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance conjugatingIsoBaseChangeAffine {F K : Type u} [Field F] [Field K]
    [Algebra F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- An isomorphism of commutative group schemes, as an isomorphism of the underlying group
schemes. -/
private def torusGroupIso {S : Scheme.{u}} {T T' : CommGroupScheme S} (e : T ≅ T') :
    T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {d : GaloisPinningData F K G} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {h : affinePoints G (CommAlgCat.of F K)}
  {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}

/-- If `e : T̄_K ≅ T_K` is conjugation by `h ∈ G(K)` on `K`-points (`IsConjugatingIso`), then
`i_K ∘ e = Int(h) ∘ ῑ` as homomorphisms `T̄_K → G_K`, where `ῑ` is the pinned maximal torus
and `Int(h)` the inner automorphism of `G_K` by the `K`-point corresponding to `h`: the split
torus `T̄_K` is smooth, hence reduced with dense `K`-points over the separably closed field `K`,
and `G_K` is separated. -/
theorem IsConjugatingIso.groupHom_comp_baseChange_eq (he : IsConjugatingIso d i h e) :
    CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i =
      d.toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm h)).hom := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Smooth d.toSplitPinning.torus.toGrp.X.hom := d.toSplitPinning.isSplitTorus.smooth
  have : IsReduced d.toSplitPinning.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      d.toSplitPinning.torus.toGrp.X.hom
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
      K d.toSplitPinning.torus.toGrp.X)
  intro t
  have hc : (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).constantPoint
      ((basePoints F K G).symm h) (Over.mk (𝟙 (Spec (CommRingCat.of K))))) =
      (basePoints F K G).symm h := by
    unfold GroupScheme.constantPoint
    convert Category.id_comp _
    exact Over.OverMorphism.ext rfl
  change t ≫ (CommGroupScheme.groupHom e.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom =
    t ≫ (d.toSplitPinning.inclusion.hom.hom ≫ (GroupScheme.innerIso _ _).hom.hom.hom)
  apply (basePoints F K G).injective
  rw [he t, ← Category.assoc t, GroupScheme.comp_innerIso_hom, hc, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply]

/-- Langlands–Shelstad (1987), §2.3: a homomorphism `i : T → G` whose base change to a
separable closure `K` is conjugate, through an isomorphism `e : T̄_K ≅ T_K`, to the pinned
maximal torus of `G_K` is a maximal torus of `G`. -/
theorem conjugatingIsoMaximalTorus : ConjugatingIsoMaximalTorusStatement.{u} := by
  intro F K _ _ _ _ G _ _ _ d T i h e he
  have hcomp := IsConjugatingIso.groupHom_comp_baseChange_eq he
  have hiK : (GroupScheme.baseChange (algebraBaseMap F K)).map i =
      (torusGroupIso e).symm.hom ≫ (d.toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm h)).hom) := by
    rw [← hcomp]
    change (GroupScheme.baseChange (algebraBaseMap F K)).map i =
      (torusGroupIso e).inv ≫ (torusGroupIso e).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i
    rw [Iso.inv_hom_id_assoc]
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) := by
    rw [hiK]
    exact (d.toSplitPinning.isMaximalTorus.comp_iso _).iso_comp _
  have : Flat (algebraBaseMap F K) := TorusExistence.flat_algebraBaseMap K
  have : Surjective (algebraBaseMap F K) := TorusExistence.surjective_algebraBaseMap K
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst G.X.hom (algebraBaseMap F K)) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hK : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    hmaxK.2.1
  have hclosed : IsClosedSubgroup i :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsClosedImmersion)
      (baseChange_map_isPullback (algebraBaseMap F K) i) hQ hK
  exact IsMaximalTorus.of_baseChange hclosed hmaxK

end Langlands.Endoscopy.TransferFactor
