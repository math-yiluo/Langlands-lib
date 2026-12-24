import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRoots
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeDensity
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.Integral
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.RootDatumUniquenessProof
import Langlands.GroupScheme.Reductive.LocalSplitNegSimple

/-! # Proof: transport of roots and coroots by conjugation of the pinned torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

namespace ConjugatingIsoRoots

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The underlying isomorphism of group schemes of an isomorphism of commutative group
schemes. -/
def groupIso {S : Scheme.{u}} {T T' : CommGroupScheme S} (t : T ≅ T') : T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom t.hom
  inv := CommGroupScheme.groupHom t.inv
  hom_inv_id := congrArg Additive.toMul t.hom_inv_id
  inv_hom_id := congrArg Additive.toMul t.inv_hom_id

/-- The constant point of a base point at the identity test object is the base point. -/
theorem constantPoint_self {S : Scheme.{u}} (H : GroupScheme S) (g : Over.mk (𝟙 S) ⟶ H.X) :
    H.constantPoint g (Over.mk (𝟙 S)) = g := by
  have h : (Over.homMk (Over.mk (𝟙 S)).hom (by simp) : Over.mk (𝟙 S) ⟶ Over.mk (𝟙 S)) =
      𝟙 _ := by
    apply Over.OverMorphism.ext
    rfl
  change Over.homMk _ _ ≫ g = g
  rw [h, Category.id_comp]

/-- Under `IsConjugatingIso d i h e`, the morphisms `ῑ ≫ Int(n)` and `e ≫ i_K` from the
pinned torus to `G_K` are equal, where `n` is the base point of `G_K` corresponding to `h`. -/
theorem square [IsSepClosure F K] (d : GaloisPinningData F K G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (h : affinePoints G (CommAlgCat.of F K))
    (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (he : IsConjugatingIso d i h e) :
    d.toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm h)).hom =
      CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i := by
  have : IsSepClosed K := ‹IsSepClosure F K›.sep_closed
  have : Infinite K := _root_.infinite_of_isSepClosed K
  have hsplit : IsSplitTorus d.toSplitPinning.torus.toGrp := d.toSplitPinning.isSplitTorus
  have : IsIntegral d.toSplitPinning.torus.toGrp.X.left := hsplit.isIntegral
  have hdense : HasDenseRationalPoints K d.toSplitPinning.torus.toGrp.X :=
    IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting
      hsplit.isTorus
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints hdense
  intro t
  have ht := he t
  set n := (basePoints F K G).symm h with hn
  have hh : h = basePoints F K G n := by rw [hn, MulEquiv.apply_symm_apply]
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  apply (basePoints F K G).injective
  rw [ht, map_mul, map_mul, map_inv, hh]

end ConjugatingIsoRoots

open ConjugatingIsoRoots in
/-- A torus isomorphism induced by conjugation on separably closed points carries the pinned
root datum to any actual root datum of the target maximal torus. -/
theorem conjugatingIsoRoots : ConjugatingIsoRootsStatement.{u} := by
  intro F K _ _ _ _ G _ _ _ d T i _ h e he J _ P hP
  set GK := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  set iK := (GroupScheme.baseChange (algebraBaseMap F K)).map i
  set n := (basePoints F K G).symm h
  have hsq := square d i h e he
  have hR := IsRootDatumOf.torusTransport e (GK.innerIso n) hsq d.toSplitPinning.isRootDatum
  have hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp :=
    IsSplitTorus.of_iso (groupIso e.symm) d.toSplitPinning.isSplitTorus
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) iK := by
    have h1 := (d.toSplitPinning.isMaximalTorus.comp_iso (GK.innerIso n)).iso_comp
      (groupIso e.symm)
    rw [hsq] at h1
    change IsMaximalTorus (CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ iK) at h1
    rw [Iso.inv_hom_id] at h1
    exact (Category.id_comp iK) ▸ h1
  obtain ⟨f, hf1, hf2⟩ := rootDatumUniqueness K GK d.isConnectedReductive
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) hsplit iK hmax
    d.rootIndex J (torusTransportRootDatum e d.toSplitPinning.rootDatum) P hR hP
  refine ⟨f, fun j => ⟨?_, ?_⟩⟩
  · exact (congrFun hf1 j).symm
  · exact (congrFun hf2 j).symm

end Langlands.Endoscopy.TransferFactor
