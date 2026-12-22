import Langlands.Stabilization.Geometric.CentralCharacterConvention
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Global.AdelicLocalDensity
import Langlands.Stabilization.Geometric.RationalTorusFibreProof
import Langlands.GroupScheme.AffinePointClosedImmersion

/-!
# Proof of the central character convention
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global Filter Topology
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalCentralTorus.Character

variable {Z : GlobalCentralTorus G} (ζ : Z.Character)

local instance : DecidableEq (Place F) := Classical.decEq _

/-- The character on a finite truncation of an adelic point is the product of the local
characters on its coordinates. -/
theorem character_truncate (s : Finset (Place F)) (a : AdelicGroupPoints F Z.Z.toGrp) :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    ζ.character (AdelicGroupPoints.truncate F Z.Z.toGrp s a) =
      ∏ v ∈ s, ζ.atPlace v (AdelicGroupPoints.atPlace F Z.Z.toGrp v a) := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    rw [AdelicGroupPoints.truncate_insert F Z.Z.toGrp s a v hv, map_mul, ih,
      Finset.prod_insert hv]
    rfl

/-- If `ζ` is trivial on an adelic point, and on the bounded local points outside `V`, and the
point is bounded outside `V`, then the product of the local characters over `V` on its
coordinates is one. -/
theorem prod_atPlace_eq_one {V : Finset (Place F)} (hζ : ζ.TrivialOnBoundedOutside V)
    (a : AdelicGroupPoints F Z.Z.toGrp) (ha : ζ.character a = 1)
    (hb : ∀ v ∉ V, ∃ K : Subgroup (PlaceGroupPoints F Z.Z.toGrp v),
      IsCompact (K : Set (PlaceGroupPoints F Z.Z.toGrp v)) ∧
        AdelicGroupPoints.atPlace F Z.Z.toGrp v a ∈ K) :
    ∏ v ∈ V, ζ.atPlace v (AdelicGroupPoints.atPlace F Z.Z.toGrp v a) = 1 := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  have hlim := ((map_continuous ζ.character).tendsto a).comp
    (AdelicGroupPoints.tendsto_truncate F Z.Z.toGrp a)
  rw [ha] at hlim
  have hev : (fun _ : Finset (Place F) =>
      ∏ v ∈ V, ζ.atPlace v (AdelicGroupPoints.atPlace F Z.Z.toGrp v a)) =ᶠ[atTop]
      (ζ.character ∘ fun s => AdelicGroupPoints.truncate F Z.Z.toGrp s a) := by
    filter_upwards [eventually_ge_atTop V] with s hs
    simp only [Function.comp_apply, character_truncate]
    refine Finset.prod_subset hs fun v _ hvV => ?_
    obtain ⟨K, hK, hmem⟩ := hb v hvV
    exact hζ v hvV _ ⟨K, hK, hmem⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim

end GlobalCentralTorus.Character

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G)

/-- The local model of a rational point of the common torus, read in the completion, is the
place coordinate of its diagonal adelic point. -/
theorem toPlacePoints_rationalAt (V : Finset (Place F)) (v : V) (z : rationalPoints Z.Z.toGrp) :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    Z.toPlacePoints v.val (Z.rationalAt V z v) =
      AdelicGroupPoints.atPlace F Z.Z.toGrp v.val
        (AdelicGroupPoints.rational F Z.Z.toGrp
          (GaloisPointComparison.rationalCoeffEquiv F Z.Z.toGrp z)) := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  have hinv : rationalPoints.map (Z.identify v.val).inv (Z.rationalAt V z v) =
      GaloisPointComparison.rationalExtend F (AtPlace F v.val) Z.Z.toGrp z := by
    change ((GaloisPointComparison.rationalExtend F (AtPlace F v.val) Z.Z.toGrp z) ≫
      (Z.identify v.val).hom.hom.hom) ≫ (Z.identify v.val).inv.hom.hom = _
    simp only [Category.assoc, ← Grp.comp_hom_hom, (Z.identify v.val).hom_inv_id,
      Grp.id_hom_hom, Category.comp_id]
  change affinePointMap Z.Z.toGrp (CommAlgCat.ofHom (AtPlace.equiv F v.val).toAlgHom)
      (GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v.val) Z.Z.toGrp
        (rationalPoints.map (Z.identify v.val).inv (Z.rationalAt V z v))) = _
  rw [hinv, GaloisPointComparison.baseChangeCoeffEquiv_rationalExtend]
  change affinePointMap Z.Z.toGrp (CommAlgCat.ofHom (AtPlace.equiv F v.val).toAlgHom)
      (affinePointMap Z.Z.toGrp (CommAlgCat.ofHom (Algebra.ofId F (AtPlace F v.val))) _) =
    affinePointMap Z.Z.toGrp (CommAlgCat.ofHom (adeleProjection F v.val))
      (affinePointMap Z.Z.toGrp (CommAlgCat.ofHom (Algebra.ofId F _)) _)
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← affinePointMap_comp,
    ← affinePointMap_comp]
  congr 2
  ext

end GlobalCentralTorus

/-- A homomorphism of group schemes carries the place coordinate of the diagonal adelic point
of a rational point to the place coordinate of the diagonal adelic point of its image. -/
theorem affinePointsTarget_atPlace_rational {H K : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ K) (v : Place F) (x : rationalPoints H) :
    H.affinePointsTarget f (placeCompletion F v)
        (AdelicGroupPoints.atPlace F H v (AdelicGroupPoints.rational F H
          (GaloisPointComparison.rationalCoeffEquiv F H x))) =
      AdelicGroupPoints.atPlace F K v (AdelicGroupPoints.rational F K
        (GaloisPointComparison.rationalCoeffEquiv F K (rationalPoints.map f x))) := by
  rw [GaloisPointComparison.rationalCoeffEquiv_map]
  change affinePointsTarget H f (placeCompletion F v)
      (affinePointMap H (CommAlgCat.ofHom (adeleProjection F v))
        (affinePointMap H (CommAlgCat.ofHom (Algebra.ofId F _)) _)) =
    affinePointMap K (CommAlgCat.ofHom (adeleProjection F v))
      (affinePointMap K (CommAlgCat.ofHom (Algebra.ofId F _))
        (affinePointsTarget H f (CommAlgCat.of F F) _))
  simp only [affinePointsTarget_apply, affinePointMap_apply, Category.assoc]

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G)

/-- If a rational point of the common torus maps in some global component to the image of an
element of `Z(G)_{V,o}`, then its diagonal adelic point lies in a compact subgroup at every place
outside `V`. -/
theorem atPlace_rational_mem_compact (Q : GlobalCentre G) {V : Finset (Place F)}
    {w : rationalPoints Q.Z.toGrp} (hw : w ∈ Q.boundedOutside V) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) (hz : rationalPoints.map (Z.embed i) z = Q.onPoints i w) :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    ∀ v ∉ V, ∃ K : Subgroup (PlaceGroupPoints F Z.Z.toGrp v),
      IsCompact (K : Set (PlaceGroupPoints F Z.Z.toGrp v)) ∧
        AdelicGroupPoints.atPlace F Z.Z.toGrp v (AdelicGroupPoints.rational F Z.Z.toGrp
          (GaloisPointComparison.rationalCoeffEquiv F Z.Z.toGrp z)) ∈ K := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  intro v hv
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
  have : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  obtain ⟨K, hK, hmem⟩ := Q.boundedOutside_onPoints hw i v hv
  let ψ := affinePointsTarget Z.Z.toGrp (Z.embed i) (placeCompletion F v)
  have hψ : Topology.IsClosedEmbedding ψ :=
    GroupScheme.isClosedEmbedding_affinePointsTarget _ _ _ (Z.embed i)
  refine ⟨(K.map ((G.localization v).component i).toPlacePoints).comap ψ, ?_, ?_⟩
  · exact hψ.isCompact_preimage
      (hK.image (ComponentLocalization.continuous_toPlacePoints _))
  · change ψ _ ∈ K.map ((G.localization v).component i).toPlacePoints
    rw [affinePointsTarget_atPlace_rational, hz, ← ComponentLocalization.toPlacePoints_onPoints]
    exact ⟨_, hmem, rfl⟩

end GlobalCentralTorus

/-- Arthur's convention (STF III, §2, p. 16): if `ζ_v` is trivial on the bounded elements of
`Z(F_v)` for every `v ∉ V`, then `ζ_V` is trivial on every `c ∈ Z_V` through which an element of
`Z(G)_{V,o}` acts on a component of `G_V`. -/
theorem centralCharacterConvention : CentralCharacterConventionStatement.{u} := by
  intro F _ _ G Q Z ζ V hζ w hw j c hjc
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  rcases V.eq_empty_or_nonempty with rfl | hV
  · change ∏ v : (∅ : Finset (Place F)), ζ.localCharacter v.val (c v) = 1
    exact Finset.prod_eq_one fun v _ => (Finset.notMem_empty v.val v.property).elim
  obtain ⟨i, hi⟩ := G.onto V j
  have hj : G.indices V i = j := hi
  subst hj
  rw [Q.atIndices_indices] at hjc
  obtain ⟨z, hz, he⟩ := Z.rationalAt_lift hV i _ c hjc.symm
  subst he
  change ∏ v : V, ζ.atPlace v.val (Z.toPlacePoints v.val (Z.rationalAt V z v)) = 1
  simp only [Z.toPlacePoints_rationalAt]
  rw [Finset.prod_coe_sort V (fun v => ζ.atPlace v (AdelicGroupPoints.atPlace F Z.Z.toGrp v
    (AdelicGroupPoints.rational F Z.Z.toGrp
      (GaloisPointComparison.rationalCoeffEquiv F Z.Z.toGrp z))))]
  exact ζ.prod_atPlace_eq_one hζ _ (ζ.principal _)
    (Z.atPlace_rational_mem_compact Q w.property i z hz)

end Langlands.Stabilization.Geometric
