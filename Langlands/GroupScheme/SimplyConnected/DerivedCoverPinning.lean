import Langlands.GroupScheme.AlgebraicFundamentalGroup
import Langlands.GroupScheme.CentralIsogeny.SplitMaximalTorusLiftProof
import Langlands.GroupScheme.CentralIsogeny.SplitRootDatumProof
import Langlands.GroupScheme.Rational.EndpointReductions
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.LinearAlgebra.RootDatumHomBase

/-! # Based root and coroot comparisons for the simply connected derived cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SplitPinning

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (d : D ⟶ G) (π : C ⟶ D) (h : IsSimplyConnectedDerivedCover d π)

/-- Use the maximal torus of the ambient pinning and the actual derived cover. -/
def derivedCoverChoice : AlgebraicFundamentalGroup.Choice k G :=
  ⟨p.torus, p.inclusion, p.isMaximalTorus, D, C, d, π, h⟩

local notation "a" => p.derivedCoverChoice d π h

/-- A split pinning of the covering group on the full preimage torus, with
the based root and coroot maps to the ambient pinning. -/
structure DerivedCoverPinning [IsAffineHom C.X.hom] where
  pinning : SplitPinning C
  torusIso : pinning.torus ≅ (a).scTorus
  inclusion_eq : CommGroupScheme.groupHom torusIso.hom ≫ (a).scInclusion = pinning.inclusion
  indexEquiv : pinning.rootIndex ≃ p.rootIndex
  simple_iff : ∀ i, i ∈ pinning.base.support ↔ indexEquiv i ∈ p.base.support
  root_eq : ∀ i, (torusIso.hom ≫ (a).scToTorus) ≫ p.rootDatum.root (indexEquiv i) =
    pinning.rootDatum.root i
  coroot_eq : ∀ i, pinning.rootDatum.coroot i ≫ (torusIso.hom ≫ (a).scToTorus) =
    p.rootDatum.coroot (indexEquiv i)

variable {p d π h}

/-- The index comparison restricts to the simple roots of the two pinnings. -/
def DerivedCoverPinning.simpleEquiv [IsAffineHom C.X.hom]
    (q : p.DerivedCoverPinning d π h) :
    q.pinning.base.support ≃ p.base.support :=
  q.indexEquiv.subtypeEquiv q.simple_iff

variable (p d π h)

/-- The actual simply connected derived cover admits a split pinning on the
preimage of the pinned torus with the same based roots and coroots. -/
theorem nonempty_derivedCoverPinning :
    letI := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
    Nonempty (p.DerivedCoverPinning d π h) := by
  classical
  let hD := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  let hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : IsAffineHom C.X.hom := hC.isAffineHom
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : Smooth D.X.hom := hD.smooth
  have hrep : (Dynamic.centralizer
      (CommGroupScheme.groupHom (0 : cocharacterLattice p.torus) ≫ p.inclusion)).IsRepresentedBy
      (𝟙 G) := by
    rw [groupHom_zero_comp_eq_trivialCocharacter, Dynamic.centralizer_trivialCocharacter]
    exact ⟨inferInstance, SubgroupFunctor.range_id G⟩
  obtain ⟨⟨b, hbWeight, hbVertex⟩, -⟩ :=
    p.standardLeviDerivedPinning_with_face 0 (by intro i; simp) (𝟙 G) hrep d h.isDerivedSubgroup
  let q := b.pinning
  have hb : q.inclusion ≫ d = CommGroupScheme.groupHom b.torusMap ≫ p.inclusion := by
    simpa only [Category.comp_id] using b.square.symm
  obtain ⟨T, j, f, hT, hj, hjπ⟩ :=
    centralIsogenySplitMaximalTorusLift k C D hC hD π
      h.isSimplyConnectedCover.isCentralIsogeny q.torus q.inclusion q.isSplitTorus q.isMaximalTorus
  have ht : j ≫ (π ≫ d) = CommGroupScheme.groupHom (f ≫ b.torusMap) ≫ p.inclusion := by
    rw [← Category.assoc, hjπ, Category.assoc, hb, ← Category.assoc]
    rfl
  let l : T.toGrp ⟶ (a).scTorus.toGrp :=
    pullback.lift j (CommGroupScheme.groupHom (f ≫ b.torusMap)) ht
  have hl : l ≫ (a).scInclusion = j := pullback.lift_fst _ _ _
  have hl' : l ≫ CommGroupScheme.groupHom (a).scToTorus =
      CommGroupScheme.groupHom (f ≫ b.torusMap) := pullback.lift_snd _ _ _
  let : IsIso l := hj.2.2 _ (a).scInclusion l (a).scPreimage_isTorus
    (isClosedSubgroup_subgroupIntersectionFst _ p.isMaximalTorus.2.1) hl
  let e : T ≅ (a).scTorus := CommGroupScheme.isoOfGroupIso (asIso l)
  have he : e.hom ≫ (a).scToTorus = f ≫ b.torusMap := Additive.ofMul.injective hl'
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence k C hC T hT j hj
  let : Finite J := hJ
  obtain ⟨m, hmWeight, hmCoweight, hmWeightInj, hmCoweightInj, -⟩ :=
    centralIsogenyRootDatumHom k C D hC hD T q.torus hT q.isSplitTorus j q.inclusion
      hj q.isMaximalTorus π f h.isSimplyConnectedCover.isCentralIsogeny hjπ
      J q.rootIndex P q.rootDatum hP q.isRootDatum
  let baseC := Langlands.RootDatumHomBase.mapBase m hmWeightInj hmCoweightInj q.base
  let pinC : SplitPinning C :=
    { isConnectedReductive := hC
      torus := T
      inclusion := j
      isSplitTorus := hT
      isMaximalTorus := hj
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := baseC
      pinning := RootPinning.ofSplitMaximalTorus hC hT j hj P hP baseC }
  let allRoots : {i : p.rootIndex // p.rootDatum.root' i 0 = 0} ≃ p.rootIndex :=
    Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun i => ⟨⟨i, by simp⟩, rfl⟩⟩
  let iD : q.rootIndex ≃ p.rootIndex := b.face.indexEquiv.trans allRoots
  have hiD (i : q.base.support) : iD i = (b.vertices i).val.val := hbVertex i
  have hsimpleD (i : q.rootIndex) : i ∈ q.base.support ↔ iD i ∈ p.base.support := by
    constructor
    · intro hi
      rw [hiD ⟨i, hi⟩]
      exact (b.vertices ⟨i, hi⟩).val.property
    · intro hi
      let v : {i : p.base.support // p.rootDatum.root' i.val 0 = 0} := ⟨⟨iD i, hi⟩, by simp⟩
      let w := b.vertices.symm v
      have hw : w.val = i := iD.injective (by
        rw [hiD w, Equiv.apply_symm_apply])
      exact hw ▸ w.property
  have hbCoweight (ν : cocharacterLattice q.torus) :
      b.face.coweightMap ν = ν ≫ b.torusMap := by
    apply p.isSplitTorus.isPerfPair_latticePairing.bijective_right.injective
    apply LinearMap.ext
    intro χ
    calc
      latticePairing p.torus χ (b.face.coweightMap ν) =
          latticePairing q.torus (b.torusMap ≫ χ) ν := by
        rw [← p.isRootDatum.1, ← b.face.pairing_comm, hbWeight, q.isRootDatum.1,
          characterPrecompInt_apply]
      _ = latticePairing p.torus χ (ν ≫ b.torusMap) :=
        latticePairing_precomp b.torusMap χ ν
  let iC : J ≃ p.rootIndex := m.indexEquiv.symm.trans iD
  refine ⟨⟨pinC, e, hl, iC, ?_, ?_, ?_⟩⟩
  · intro i
    change i ∈ baseC.support ↔ iD (m.indexEquiv.symm i) ∈ p.base.support
    rw [← hsimpleD, Langlands.RootDatumHomBase.support_mapBase, Finset.mem_image]
    constructor
    · rintro ⟨j', hj', rfl⟩
      simpa only [Equiv.symm_apply_apply] using hj'
    · intro hi
      exact ⟨m.indexEquiv.symm i, hi, Equiv.apply_symm_apply _ _⟩
  · intro i
    change (e.hom ≫ (a).scToTorus) ≫ p.rootDatum.root (iD (m.indexEquiv.symm i)) = P.root i
    have hrootD : q.rootDatum.root (m.indexEquiv.symm i) =
        b.torusMap ≫ p.rootDatum.root (iD (m.indexEquiv.symm i)) := by
      change b.pinning.rootDatum.root (m.indexEquiv.symm i) =
        b.torusMap ≫ p.rootDatum.root (b.face.indexEquiv (m.indexEquiv.symm i)).val
      rw [b.face.root_eq, hbWeight, characterPrecompInt_apply]
    rw [he, Category.assoc, ← hrootD, ← hmWeight, m.root_weightMap_apply, Equiv.apply_symm_apply]
  · intro i
    change P.coroot i ≫ (e.hom ≫ (a).scToTorus) = p.rootDatum.coroot (iD (m.indexEquiv.symm i))
    rw [he, ← Category.assoc, ← hmCoweight, m.coroot_coweightMap_apply, ← hbCoweight]
    exact b.face.coroot_eq _

/-- Choose the split pinning and its based comparison on the preimage torus. -/
def derivedCoverPinning :
    letI := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
    p.DerivedCoverPinning d π h :=
  Classical.choice (p.nonempty_derivedCoverPinning d π h)

end Langlands.GroupScheme.SplitPinning
