import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.CentralIsogeny.CenterTangentQuotient
import Langlands.GroupScheme.Commutative.MultiplicativePartQuotient
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.KernelSquareTransport
import Langlands.GroupScheme.Lie.SchematicImage
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.SchematicImageBaseChange
import Langlands.GroupScheme.Torus.MultiplicativeTypeCharacterizationProof
import Langlands.GroupScheme.Torus.RelativeQuotient
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints

/-! # Geometric points and Lie vectors of a descended affine cokernel -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

namespace Langlands.GroupScheme

open GaloisPointComparison RelativeRoot

private theorem exactness_of_equivalent_maps
    {U V W U' V' : Type u} (eU : U ≃ U') (eV : V ≃ V')
    (f : U → V) (q : V → W) (f' : U' → V') (q' : V' → W) (z : W)
    (hf : ∀ u, eV (f u) = f' (eU u)) (hq : ∀ v, q' (eV v) = q v)
    (hs : Function.Surjective q) (he : ∀ v, q v = z ↔ v ∈ Set.range f) :
    Function.Surjective q' ∧ ∀ v', q' v' = z ↔ v' ∈ Set.range f' := by
  constructor
  · intro w
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨eV v, hq v⟩
  · intro v'
    obtain ⟨v, rfl⟩ := eV.surjective v'
    rw [hq, he]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨eU u, (hf u).symm⟩
    · rintro ⟨u', hu'⟩
      obtain ⟨u, rfl⟩ := eU.surjective u'
      exact ⟨u, eV.injective ((hf u).trans hu')⟩

private theorem rationalPoints_map_square {L : Type u} [Field L]
    {H G H' G' : GroupScheme (Spec (CommRingCat.of L))}
    (f : H ⟶ G) (f' : H' ⟶ G') (e : H ≅ H') (d : G ≅ G')
    (h : f ≫ d.hom = e.hom ≫ f') (x : rationalPoints H) :
    rationalPoints.mapEquiv d (rationalPoints.map f x) =
      rationalPoints.map f' (rationalPoints.mapEquiv e x) := by
  change (x ≫ f.hom.hom) ≫ d.hom.hom.hom = (x ≫ e.hom.hom.hom) ≫ f'.hom.hom
  simp only [Category.assoc, ← Grp.comp_hom_hom, h]

private def genericLieEquivOfIso {L : Type u} [Field L] (A : Type u) [CommRing A] [Algebra A L]
    {G H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (e : G ≅ H) : GenericLie A G ≃ₗ[L] GenericLie A H :=
  (GenericLie.equiv A G).trans ((lieKernelLinearEquiv e L).trans (GenericLie.equiv A H).symm)

private theorem genericLieMap_square {L : Type u} [Field L] (A : Type u) [CommRing A] [Algebra A L]
    {H G H' G' : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [IsAffineHom H'.X.hom] [IsAffineHom G'.X.hom]
    (f : H ⟶ G) (f' : H' ⟶ G') (e : H ≅ H') (d : G ≅ G')
    (h : f ≫ d.hom = e.hom ≫ f') (x : GenericLie A H) :
    genericLieEquivOfIso A d (GenericLie.map A f x) =
      GenericLie.map A f' (genericLieEquivOfIso A e x) := by
  change GenericLie.map A d.hom (GenericLie.map A f x) =
    GenericLie.map A f' (GenericLie.map A e.hom x)
  simp only [← GenericLie.map_comp, h]

section Exactness

variable {L : Type u} [Field L] [IsAlgClosed L]
    {H G Q : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]
    [Smooth H.X.hom] [ConnectedSpace H.X.left] [LocallyOfFiniteType G.X.hom]
    (f : H ⟶ G) (q : G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SchematicImage.inclusion f)) q)

include hq

omit [IsAffineHom Q.X.hom] in
private theorem affineCokernel_rationalPoints_ker :
    (rationalPoints.map q).ker = (rationalPoints.map f).range := by
  have hproj := rationalPoints.map_surjective_of_surjective (SchematicImage.projection f)
    (SchematicImage.isFppfQuotient_projection f).2.1
  have hcomp (y : rationalPoints H) :
      rationalPoints.map (SchematicImage.inclusion f)
        (rationalPoints.map (SchematicImage.projection f) y) = rationalPoints.map f y := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      SchematicImage.projection_inclusion]
  ext x
  change (x ≫ q.hom.hom = 1) ↔ ∃ y : rationalPoints H, rationalPoints.map f y = x
  rw [← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hproj z
    exact ⟨y, (hcomp y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rationalPoints.map (SchematicImage.projection f) y, hcomp y⟩

omit [IsAlgClosed L] in
private theorem affineCokernel_genericLie_exact (A : Type u) [CommRing A] [Algebra A L]
    (hker : Smooth (kernel f).X.hom) :
    Function.Surjective (GenericLie.map A q) ∧
      LinearMap.ker (GenericLie.map A q) = LinearMap.range (GenericLie.map A f) := by
  let i := SchematicImage.inclusion f
  let : IsAffineHom (SchematicImage.image f).X.hom := SchematicImage.instSchematicImage10 f
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  have hi : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have hs : Smooth (SchematicImage.image f).X.hom :=
    (SchematicImage.isFppfQuotient_projection f).smooth_target
  refine ⟨Lie.targetMapLinear_surjective_of_smooth q L (hq.smooth_of_smooth_kernel hi hs), ?_⟩
  have he : LinearMap.ker (Lie.targetMapLinear q L) =
      LinearMap.range (Lie.targetMapLinear f L) := by
    rw [← lie_range_kernelι_eq_ker_targetMapLinear, hq.2.2.2,
      SubgroupFunctor.lie_eq_range _ _ i hi]
    exact Lie.range_schematicImage_inclusion_of_smooth_kernel f hker L
  ext X
  change X ∈ LinearMap.ker (Lie.targetMapLinear q L) ↔
    X ∈ LinearMap.range (Lie.targetMapLinear f L)
  rw [he]

end Exactness

section FieldExtension

variable (k L A : Type u) [Field k] [Field L] [Algebra k L] [IsAlgClosed L]
    [CommRing A] [Algebra A L]
    {H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [Smooth H.X.hom] [Smooth G.X.hom]
    {H' G' : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom H'.X.hom] [IsAffineHom G'.X.hom] [IsCommMonObj G'.X]

local notation "b" => baseMap k L

private local instance affineCokernelGeometricBaseChangedAffine {P : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom P.X.hom] : IsAffineHom (baseChanged k L P).X.hom := by
  change IsAffineHom (pullback.snd P.X.hom b)
  infer_instance

private local instance affineCokernelGeometricBaseChangedSmooth {P : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth P.X.hom] : Smooth (baseChanged k L P).X.hom := by
  change Smooth (pullback.snd P.X.hom b)
  infer_instance

/-- Existence of a quotient over the original field whose scalar extension
computes the cokernel on geometric points and Lie algebras. -/
def AffineCokernelGeometricComparisonStatement
    (f : H ⟶ G) (f' : H' ⟶ G')
    (eH : baseChanged k L H ≅ H') (eG : baseChanged k L G ≅ G') : Prop :=
  have := ‹IsCommMonObj G'.X›;
  have := ‹Smooth G.X.hom›;
  have := ‹Smooth H.X.hom›;
  have := ‹IsAffineHom G.X.hom›;
  have := ‹IsAffineHom H.X.hom›;
  have := ‹IsAlgClosed L›;
  (GroupScheme.baseChange b).map f ≫ eG.hom = eH.hom ≫ f' →
  ConnectedSpace H'.X.left → ConnectedSpace G'.X.left → Smooth (kernel f').X.hom →
  ∃ (Q₀ : GroupScheme (Spec (CommRingCat.of k))) (q₀ : G ⟶ Q₀)
    (_ : IsAffineHom Q₀.X.hom),
    Smooth Q₀.X.hom ∧ IsCommMonObj Q₀.X ∧ ConnectedSpace Q₀.X.left ∧
      let q' := eG.inv ≫ (GroupScheme.baseChange b).map q₀
      Function.Surjective (rationalPoints.map q') ∧
      (rationalPoints.map q').ker = (rationalPoints.map f').range ∧
      Function.Surjective (GenericLie.map A q') ∧
      LinearMap.ker (GenericLie.map A q') = LinearMap.range (GenericLie.map A f')

/-- The quotient by the schematic image over the original field supplies
the geometric cokernel on points and Lie vectors after scalar extension. -/
theorem exists_affineCokernel_geometricComparison
    (f : H ⟶ G) (f' : H' ⟶ G')
    (eH : baseChanged k L H ≅ H') (eG : baseChanged k L G ≅ G') :
    AffineCokernelGeometricComparisonStatement k L A f f' eH eG := by
  intro hf hH' hG' hK
  let fL := (GroupScheme.baseChange b).map f
  have hb := fieldExtension_fpqc k L
  let : Surjective b := hb.1
  let : Flat b := hb.2.1
  let : QuasiCompact b := hb.2.2
  let : ConnectedSpace (baseChanged k L H).X.left := connectedSpace_left_of_iso eH hH'
  let : ConnectedSpace G.X.left := connectedSpace_of_baseChange b G
    (connectedSpace_left_of_iso eG hG')
  let : IsCommMonObj (baseChanged k L G).X :=
    MultiplicativeTypeCharacterization.isCommMonObj_of_iso eG
  let : IsCommMonObj G.X := isCommMonObj_of_baseChange b G inferInstance
  have hKL := smooth_hom_of_iso (kernelSquareIso fL f' eH eG hf.symm) hK
  let i := SchematicImage.inclusion f
  have hi : IsClosedSubgroup i := inferInstanceAs (IsClosedImmersion i.hom.hom.left)
  obtain ⟨Q₀, q₀, hQFinite, hQAffine, hq₀⟩ :=
    affineNormalSubgroupQuotient k G (SchematicImage.image f) i hi
      (MultiplicativePart.isNormal_of_isCommMonObj (SubgroupFunctor.range i))
  let : IsAffineHom Q₀.X.hom := hQAffine
  let : LocallyOfFiniteType Q₀.X.hom := hQFinite
  let : LocallyOfFiniteType ((GroupScheme.baseChange b).obj Q₀).X.hom := by
    change LocallyOfFiniteType (pullback.snd Q₀.X.hom b)
    infer_instance
  let : Flat q₀.hom.hom.left := hq₀.1
  let : Surjective q₀.hom.hom.left := hq₀.2.1
  let : LocallyOfFinitePresentation q₀.hom.hom.left := hq₀.2.2.1
  have hQComm := isCommMonObj_target_of_fppfHom q₀
  have hQConn := q₀.hom.hom.left.surjective.connectedSpace q₀.hom.hom.left.continuous
  let q := (GroupScheme.baseChange b).map q₀
  let q' := eG.inv ≫ q
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SchematicImage.inclusion fL)) q := by
    have h := hq₀.baseChange b
    change RelativeRoot.IsFppfQuotient
      ((SubgroupFunctor.range (SchematicImage.inclusion f)).baseChange b) q at h
    rwa [SchematicImage.baseChange_range_inclusion f b] at h
  have hkP := affineCokernel_rationalPoints_ker fL q hq
  obtain ⟨hqL, hkL⟩ := affineCokernel_genericLie_exact fL q hq A hKL
  have hq' : eG.hom ≫ q' = q := Iso.hom_inv_id_assoc eG q
  have hp := exactness_of_equivalent_maps
    (rationalPoints.mapEquiv eH).toEquiv (rationalPoints.mapEquiv eG).toEquiv
    (rationalPoints.map fL) (rationalPoints.map q)
    (rationalPoints.map f') (rationalPoints.map q') 1
    (rationalPoints_map_square fL f' eH eG hf) (fun v => by
      change (v ≫ eG.hom.hom.hom) ≫ q'.hom.hom = v ≫ q.hom.hom
      simp only [Category.assoc, ← Grp.comp_hom_hom, hq'])
    (rationalPoints.map_surjective_of_surjective q hq.2.1) (fun v => by
      change v ∈ (rationalPoints.map q).ker ↔ v ∈ (rationalPoints.map fL).range
      rw [hkP])
  have hl := exactness_of_equivalent_maps
    (genericLieEquivOfIso A eH).toEquiv (genericLieEquivOfIso A eG).toEquiv
    (GenericLie.map A fL) (GenericLie.map A q)
    (GenericLie.map A f') (GenericLie.map A q') 0
    (genericLieMap_square A fL f' eH eG hf) (fun v => by
      change GenericLie.map A q' (GenericLie.map A eG.hom v) = GenericLie.map A q v
      rw [← GenericLie.map_comp, hq'])
    hqL (fun v => by
      change v ∈ LinearMap.ker (GenericLie.map A q) ↔ v ∈ LinearMap.range (GenericLie.map A fL)
      rw [hkL])
  refine ⟨Q₀, q₀, hQAffine, hq₀.smooth_target, hQComm, hQConn, hp.1, ?_, hl.1, ?_⟩
  · ext v
    exact hp.2 v
  · ext v
    exact hl.2 v

end FieldExtension

end Langlands.GroupScheme
