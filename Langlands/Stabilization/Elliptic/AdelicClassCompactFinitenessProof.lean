import Langlands.Stabilization.Elliptic.AdelicClassCompactFiniteness
import Langlands.Stabilization.Elliptic.RegularGeometricOrbitProof
import Langlands.Stabilization.Elliptic.GeometricConjugacyCover
import Langlands.Stabilization.Elliptic.AdelicConjugacyTopology
import Langlands.Stabilization.Elliptic.AdelicOrbitMembership
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry

/-! # Finitely many adelic classes meeting a compact set in one stable class -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Elliptic

open ConjugacyRelation

variable {F : Type} [Field F] [NumberField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}

private theorem image_on_tests (e : InnerIdentification J G) (z : StrongClass F J)
    {W : Over (Spec (CommRingCat.of F))}
    (u : W ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))) :
    u ≫ e.point z = e.ψ.toFun u (toUnit W ≫ z.rep.element) := by
  change u ≫ e.ψ.toFun (𝟙 _) (toUnit _ ≫ z.rep.element) = _
  rw [← e.ψ.naturality, Category.comp_id, comp_toUnit_assoc]

/-- The geometric class determines a closed subset containing the adelic locus.
The adelic conjugacy class varies locally constantly on this closed subset. -/
theorem InnerIdentification.exists_closed_isLocallyConstant
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (e : InnerIdentification J G) (hJ : IsConnectedReductive J) (hG : IsConnectedReductive G)
    (z : StrongClass F J) :
    ∃ D : Set (AdelicGroupPoints F G), IsClosed D ∧ adelicLocus F G (e.image z) ⊆ D ∧
      IsLocallyConstant (fun x : D => ConjClasses.mk x.val) := by
  obtain ⟨O, i, hi, hO, hpts⟩ := regularGeometricOrbit e hJ hG z
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨p, hs, hf, hq, hp⟩ := exists_geometric_projection (K := AlgebraicClosure F)
    i (e.point z) hpts
  have htor := z.rep.a.isMaximal.1.isRelativeTorus
  have : Smooth z.rep.a.torus.toGrp.X.hom := htor.smooth
  have : GeometricallyConnected z.rep.a.torus.toGrp.X.hom := htor.geometricallyConnected
  let U := Over.mk (algebraBaseMap F (AlgebraicClosure F))
  have hu : Surjective U.hom ∧ Flat U.hom ∧ QuasiCompact U.hom :=
    fieldExtension_fpqc F (AlgebraicClosure F)
  obtain ⟨hus, huf, huq⟩ := hu
  have hloc (W : Over (Spec (CommRingCat.of F))) (u : W ⟶ U) (a : W ⟶ O) :
      ∃ (Z : Over (Spec (CommRingCat.of F))) (f : Z ⟶ W) (k : Z ⟶ G.X),
        Surjective f.left ∧ Flat f.left ∧ QuasiCompact f.left ∧
        f ≫ a ≫ i = k * e.ψ.toFun (f ≫ u) (toUnit Z ≫ z.rep.element) * k⁻¹ := by
    obtain ⟨Z, f, k, hfs, hff, hfq, he⟩ := exists_local_conjugator i (e.point z) p hp W u a
    refine ⟨Z, f, k, hfs, hff, hfq, he.trans ?_⟩
    rw [← Category.assoc]
    exact congrArg (fun g => k * g * k⁻¹) (image_on_tests e z (f ≫ u))
  obtain ⟨hsm, hsur, hgc⟩ := projection (U := U) (x := z.rep.element)
    z.rep.centralizer e.ψ i hloc
  obtain ⟨hcl, hlc⟩ := closed_range i
  refine ⟨_, hcl, ?_, hlc⟩
  intro a ha
  exact adelicLocus_factors i (e.point z) (factors_of_conjugate i (e.point z) p hp) a ha

/-- The class map on the compact part of the closed orbit has finite range. -/
theorem adelicClassCompactFiniteness : AdelicClassCompactFinitenessStatement := by
  intro F _ _ J G _ _ e hJ hG z C hC
  obtain ⟨D, hD, hsub, hlc⟩ := e.exists_closed_isLocallyConstant hJ hG z
  let K : Set D := Subtype.val ⁻¹' C
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hD.isClosedEmbedding_subtypeVal.isCompact_preimage hC)
  have hfin : (Set.range (fun x : K => ConjClasses.mk x.val.val)).Finite :=
    (hlc.comp_continuous (continuous_subtype_val (p := fun d : D => d ∈ K))).range_finite
  refine (hfin.preimage (f := fun a : AdelicClasses F G (e.image z) => a.val)
    Subtype.val_injective.injOn).subset ?_
  rintro a ⟨x, hx, he⟩
  have hxD : x ∈ D := hsub (by
    change fromAdeles F G (ConjClasses.mk x) = _
    rw [he]
    exact a.property)
  exact ⟨⟨⟨x, hxD⟩, hx⟩, he⟩

end Langlands.Stabilization.Elliptic
