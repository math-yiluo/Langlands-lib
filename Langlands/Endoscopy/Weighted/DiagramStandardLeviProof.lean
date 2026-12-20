import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.GroupScheme.Rational.CoweightSubgroupCoroots
import Langlands.GroupScheme.Rational.GaloisBorelFaceRoots
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof

/-! # A rational Levi with the full pinned torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Langlands.LinearAlgebra.RootDatumZeroFace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

namespace DiagramStandardLeviProof

variable {F K : Type} [Field F] [Field K] [Algebra F K] (p : DiagramPinned F K)

/-- Invariance for the based action gives a cocharacter over the ground field. -/
theorem descend [IsGalois F K] (ν : p.datum.Y) (hp : p.RationalChamber)
    (hν : ∀ σ : K ≃ₐ[F] K, (pinningStar p.pin σ).val.coweightEquiv ν = ν) :
    ∃ μ : cocharacterLattice p.pin.torus,
      cocharacterLattice.baseChange (algebraBaseMap F K) p.pin.torus μ = ν := by
  have hT : IsTorus p.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, p.pin.isSplitTorus⟩
  let : IsAffineHom p.pin.torus.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hfix (σ : K ≃ₐ[F] K) : cocharacterLattice.galoisRepresentation F K p.pin.torus σ ν = ν := by
    have h := hν σ⁻¹
    rw [← hp] at h
    change cocharacterLattice.galoisRepresentation F K p.pin.torus (σ⁻¹)⁻¹ ν = ν at h
    rwa [inv_inv] at h
  obtain ⟨μ, hμ⟩ := (galoisInvariantLattices F K p.pin.torus).2.surjective ⟨ν, hfix⟩
  exact ⟨μ, congrArg Subtype.val hμ⟩

/-- Compatibility on roots transfers preservation of the chamber. -/
theorem restrict_chamber (r : DiagramPinned F K) (hp : p.RationalChamber)
    (e : p.datum.X ≃ₗ[ℤ] r.datum.X) (ι : r.datum.I ↪ p.datum.I)
    (hs : ∀ i, i ∈ r.datum.simple ↔ ι i ∈ p.datum.simple)
    (hr : ∀ i, e (p.datum.datum.root (ι i)) = r.datum.datum.root i)
    (he : ∀ (σ : K ≃ₐ[F] K) χ, e ((p.pin.galoisAction σ).weightEquiv χ) =
      (r.pin.galoisAction σ).weightEquiv (e χ)) :
    r.RationalChamber ∧ ∀ (σ : K ≃ₐ[F] K) χ, e ((pinningStar p.pin σ).val.weightEquiv χ) =
      (pinningStar r.pin σ).val.weightEquiv (e χ) := by
  have hch : r.RationalChamber := by
    intro σ
    symm
    apply r.pin.starAction_eq_galoisAction
    intro i
    have hi : ι ((r.pin.galoisAction σ).indexEquiv i) =
        (p.pin.galoisAction σ).indexEquiv (ι i) := by
      apply p.datum.datum.root.injective
      apply e.injective
      rw [hr]
      calc
        _ = (r.pin.galoisAction σ).weightEquiv (r.datum.datum.root i) :=
          ((r.pin.galoisAction σ).root_weightMap_apply _ _ i).symm
        _ = e ((p.pin.galoisAction σ).weightEquiv (p.datum.datum.root (ι i))) := by
          rw [he, hr]
        _ = _ := congrArg e ((p.pin.galoisAction σ).root_weightMap_apply _ _ (ι i))
    have hbased : p.pin.galoisAction σ ∈ p.pin.toSplitPinning.basedRootDatumAut := by
      rw [hp]
      exact (p.pin.starAction σ).property
    change i ∈ r.datum.simple ↔ (r.pin.galoisAction σ).indexEquiv i ∈ r.datum.simple
    rw [hs, hs, hi]
    exact hbased (ι i)
  refine ⟨hch, fun σ χ => ?_⟩
  rw [← hp, ← hch]
  exact he σ χ

local notation "b" => algebraBaseMap F K
local notation "BG" => GroupScheme.baseChange b
local notation "TK" => Functor.obj (CommGroupScheme.baseChange b) p.pin.torus
local notation "tK" => CategoryTheory.Functor.map BG p.pin.inclusion

/-- The actual centralizer root datum on the same torus admits the inherited base. -/
theorem zero_base (ν : p.datum.Y)
    (hν : ∀ i ∈ p.datum.simple, 0 ≤ p.datum.datum.root' i ν)
    {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (j : M ⟶ (BG).obj p.group)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ tK)).IsRepresentedBy j)
    (t : (TK).toGrp ⟶ M) (ht : t ≫ j = tK)
    {I : Type} [Finite I] (Q : RootDatum I (characterLattice TK) (cocharacterLattice TK))
    (hQ : IsRootDatumOf (T := TK) t Q) :
    ∃ (B : Q.Base) (E : SameTorusRootDatumEmbedding p.pin.rootDatum Q),
      Set.range E.index = {i | p.pin.rootDatum.root' i ν = 0} ∧
        ∀ i, i ∈ B.support ↔ E.index i ∈ p.pin.base.support := by
  let := p.pin.isConnectedReductive.isAffineHom
  let := p.pin.isConnectedReductive.smooth
  have hroots := relativeRoots_centralizer_factor (T := TK) dynamicLie tK t j ht ν hj
  let E := p.pin.isRootDatum.coweightSubgroupRootEmbedding hQ j ht p.pin.isSplitTorus
    p.pin.isMaximalTorus.2.1 ν hroots
  have him : Set.range E.index = {i | p.pin.rootDatum.root' i ν = 0} :=
    E.range_index_eq _ (p.pin.isRootDatum.root_range_eq_coweight_zero hQ ν hroots)
  let face : FaceDatum p.pin.rootDatum p.pin.base ν Q :=
    { sign := GaloisBorelFaceDerived.isPos_iff_root'_pos_of_simple_nonneg (p := p.pin)
        (fun i => hν i.val i.property)
      weightMap := LinearMap.id
      coweightMap := LinearMap.id
      coweightMap_injective := Function.injective_id
      pairing_comm := fun x y => by rw [hQ.1, p.pin.isRootDatum.1]; rfl
      indexEquiv := (Equiv.ofInjective E.index E.index.injective).trans
        (Equiv.subtypeEquivRight (Set.ext_iff.mp him))
      root_eq := fun i => (E.root_eq i).symm
      coroot_eq := fun i => (E.coroot_eq i).symm }
  exact ⟨face.base, E, him, face.mem_base_support⟩

/-- Use the original torus in a closed representative of the rational centralizer. -/
theorem realize (ν : p.datum.Y) (hp : p.RationalChamber)
    (hν : ∀ i ∈ p.datum.simple, 0 ≤ p.datum.datum.root' i ν)
    (μ : cocharacterLattice p.pin.torus)
    (hμ : cocharacterLattice.baseChange b p.pin.torus μ = ν)
    {M : GroupScheme (Spec (CommRingCat.of F))} (j : M ⟶ p.group)
    (hc : IsClosedSubgroup j)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom μ ≫ p.pin.inclusion)).IsRepresentedBy j) :
    ∃ r : DiagramPinned F K, Nonempty (DiagramStandardFace p r ν) := by
  let : IsAffineHom M.X.hom := hc.isAffineHom
  let : LocallyOfFiniteType M.X.hom := hc.locallyOfFiniteType
  let t := hj.liftOfLE p.pin.inclusion (range_le_centralizer_groupHom_comp p.pin.inclusion μ)
  have ht : t ≫ j = p.pin.inclusion := hj.liftOfLE_comp _ _
  let M' := (BG).obj M
  let j' : M' ⟶ (BG).obj p.group := (BG).map j
  let t' : (TK).toGrp ⟶ M' := (BG).map t
  have ht' : t' ≫ j' = tK := by rw [show t' ≫ j' = (BG).map (t ≫ j) from
    (CategoryTheory.Functor.map_comp (BG) t j).symm, ht]
  have hc' : IsClosedSubgroup j' := hc.baseChange b
  have hj' : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ tK)).IsRepresentedBy j' := by
    rw [← hμ, cocharacterLattice.groupHom_baseChange_dynamic, ← Dynamic.baseChangeCocharacter_comp]
    exact Dynamic.isRepresentedBy_centralizer_baseChange b _ hj
  have hM := dynamicCentralizerReductive K _ p.pin.isConnectedReductive _ M' j' hc' hj'
  let : IsAffineHom M'.X.hom := hM.isAffineHom
  let : Smooth M'.X.hom := hM.smooth
  have hmax : IsMaximalTorus (T := TK) t' :=
    IsMaximalTorus.of_comp hc' (by rw [ht']; exact p.pin.isMaximalTorus)
  obtain ⟨I, hI, Q, hQ, hred⟩ := rootDatumExistence K M' hM TK p.pin.isSplitTorus t' hmax
  let : Finite I := hI
  obtain ⟨B, E, him, hs⟩ := zero_base p ν hν j' hj' t' ht' Q hQ
  let q : GaloisPinningData F K M :=
    { torus := p.pin.torus
      inclusion := t
      isConnectedReductive := hM
      isSplitTorus := p.pin.isSplitTorus
      isMaximalTorus := hmax
      rootIndex := I
      rootDatum := Q
      isRootDatum := hQ
      isReduced := hred
      base := B
      pinning := RootPinning.ofSplitMaximalTorus hM p.pin.isSplitTorus t' hmax Q hQ B }
  let r : DiagramPinned F K := { group := M, pin := q }
  let pull : p.datum.X ≃ₗ[ℤ] r.datum.X := LinearEquiv.refl ℤ _
  let push : r.datum.Y ≃ₗ[ℤ] p.datum.Y := LinearEquiv.refl ℤ _
  obtain ⟨hch, hstar⟩ := restrict_chamber p r hp pull E.index hs E.root_eq (fun _ _ => rfl)
  refine ⟨r, ⟨{
    cochar := μ
    lift := hμ
    incl := j
    centralizer := hj
    split := ?_
    chamber := hch
    push := push
    torus := ?_
    pull := pull
    pairing := ?_
    index := E.index
    image := him
    simple := hs
    roots := E.root_eq
    coroots := fun i => (E.coroot_eq i).symm
    star := hstar }⟩⟩
  · let χ := CommGroupScheme.groupHom μ ≫ p.pin.inclusion
    let a := isSplitTorus_gm.dominantFactorization χ
    refine ⟨a.image, a.inclusion, a.isSplitSubtorus, ?_⟩
    rw [← dynamicCentralizer_eq_torusCentralizer_image χ a]
    exact hj
  · intro y
    change CommGroupScheme.groupHom y ≫ t' ≫ j' = CommGroupScheme.groupHom y ≫ tK
    rw [ht']
  · intro χ y
    change Q.toLinearMap χ y = p.pin.rootDatum.toLinearMap χ y
    rw [hQ.1, p.pin.isRootDatum.1]

end DiagramStandardLeviProof

/-- The rational centralizer of a fixed dominant cocharacter realizes the
standard Levi on the full torus, with its inherited chamber and star action. -/
theorem diagramStandardLevi : DiagramStandardLeviStatement := by
  intro F K _ _ _ _ _ p ν hp hdom hfix
  let : IsGalois F K := IsAlgClosure.isGalois F K
  obtain ⟨μ, hμ⟩ := DiagramStandardLeviProof.descend p ν hp hfix
  let : IsAffine p.group.X.left := isAffine_of_isAffineHom p.group.X.hom
  let χ := CommGroupScheme.groupHom μ ≫ p.pin.inclusion
  exact DiagramStandardLeviProof.realize p ν hp hdom μ hμ (Dynamic.Affine.centralizerHom χ)
    (Dynamic.Affine.isClosedSubgroup_centralizerHom χ) (Dynamic.Affine.isRepresentedBy_centralizerHom χ)

end Langlands.Endoscopy.Weighted
