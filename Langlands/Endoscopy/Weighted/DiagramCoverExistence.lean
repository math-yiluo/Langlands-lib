import Langlands.Endoscopy.Weighted.DiagramBasedCover
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit
import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning

/-! # Choosing a based derived cover on the preimage torus -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.DiagramDerivedCover
open GroupScheme AlgebraicFundamentalGroup

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

section Geometric
variable {K : Type} [Field K] {G D C : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {d : D ⟶ G} {π : C ⟶ D}

/-- Match the given torus of the cover with that of a compatible split
pinning, allowing the base on the former to change. -/
theorem choose_base (p : SplitPinning G) (r : SplitPinning C)
    (h : IsSimplyConnectedDerivedCover d π) (f : r.torus ⟶ p.torus)
    (hf : r.inclusion ≫ (π ≫ d) = CommGroupScheme.groupHom f ≫ p.inclusion) :
    ∃ (s : r.rootDatum.Base) (j : r.rootIndex ≃ p.rootIndex),
      (∀ i, i ∈ s.support ↔ j i ∈ p.base.support) ∧
      (∀ i, f ≫ p.rootDatum.root (j i) = r.rootDatum.root i) ∧
      (∀ i, r.rootDatum.coroot i ≫ f = p.rootDatum.coroot (j i)) := by
  classical
  let A := p.derivedCoverChoice d π h
  obtain ⟨q⟩ := p.nonempty_derivedCoverPinning d π h
  let l : r.torus.toGrp ⟶ A.scTorus.toGrp :=
    pullback.lift r.inclusion (CommGroupScheme.groupHom f) hf
  have hl : l ≫ A.scInclusion = r.inclusion := pullback.lift_fst _ _ _
  have hl' : l ≫ CommGroupScheme.groupHom A.scToTorus = CommGroupScheme.groupHom f :=
    pullback.lift_snd _ _ _
  let : IsIso l := r.isMaximalTorus.2.2 _ A.scInclusion l A.scPreimage_isTorus
    A.scInclusion_isMaximalTorus.2.1 hl
  let t := CommGroupScheme.isoOfGroupIso (asIso l)
  let z : r.torus ≅ q.pinning.torus := t ≪≫ q.torusIso.symm
  have hz : z.hom ≫ q.torusIso.hom = t.hom := by
    change (t.hom ≫ q.torusIso.inv) ≫ q.torusIso.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hz' : z.hom ≫ (q.torusIso.hom ≫ A.scToTorus) = f := by
    rw [← Category.assoc, hz]
    exact Additive.ofMul.injective hl'
  have hs : r.inclusion ≫ (Iso.refl C).hom =
      CommGroupScheme.groupHom z.hom ≫ q.pinning.inclusion := by
    rw [Iso.refl_hom, Category.comp_id, ← q.inclusion_eq, ← Category.assoc]
    change r.inclusion = CommGroupScheme.groupHom (z.hom ≫ q.torusIso.hom) ≫ A.scInclusion
    rw [hz]
    exact hl.symm
  obtain ⟨e, he, he'⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    r.isConnectedReductive q.pinning.isConnectedReductive r.isSplitTorus q.pinning.isSplitTorus
    r.isMaximalTorus q.pinning.isMaximalTorus (Iso.refl C) z hs r.isRootDatum q.pinning.isRootDatum
  refine ⟨q.pinning.base.map e, e.indexEquiv.symm.trans q.indexEquiv, ?_, ?_, ?_⟩
  · intro i
    change i ∈ (q.pinning.base.map e).support ↔ q.indexEquiv (e.indexEquiv.symm i) ∈ _
    rw [RootPairing.Base.support_map_eq, Finset.mem_image, ← q.simple_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rwa [Equiv.symm_apply_apply]
    · exact fun hi => ⟨_, hi, Equiv.apply_symm_apply _ _⟩
  · intro i
    obtain ⟨j, rfl⟩ := e.indexEquiv.surjective i
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, ← hz', Category.assoc, q.root_eq,
      ← he, RootPairing.Hom.root_weightMap_apply]
  · intro i
    obtain ⟨j, rfl⟩ := e.indexEquiv.surjective i
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, ← hz', ← Category.assoc,
      ← he', RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply, q.coroot_eq]

end Geometric

variable {F : Type} [Field F]
local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- A derived cover with a pinning compatible with the prescribed base. -/
structure Based (m : DiagramPinned F Ω) where
  source : DiagramPinned F Ω
  map : DiagramDerivedCover source m
  based : ∀ i, i ∈ source.datum.simple ↔ map.index i ∈ m.datum.simple

theorem nonempty_based (m : DiagramPinned F Ω) (hm : IsConnectedReductive m.group) :
    Nonempty (Based m) := by
  have : IsAffine m.group.X.left := isAffine_of_isAffineHom m.group.X.hom
  have ht : IsMaximalTorus m.pin.inclusion :=
    IsMaximalTorus.of_baseChange (K := Ω) m.pin.isClosedSubgroup_inclusion m.pin.isMaximalTorus
  obtain ⟨D, C, d, π, h⟩ := simplyConnectedDerivedCoverExistence F m.group hm
  let A : Choice F m.group := ⟨m.pin.torus, m.pin.inclusion, ht, D, C, d, π, h⟩
  have hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  let := hC.isAffineHom
  let := hC.smooth
  let r := GaloisPinningData.ofSplittingField hC A.scTorus A.scInclusion
    A.scInclusion_isMaximalTorus Ω
    (GaloisPinningData.isSplitTorus_separableClosure _ A.scPreimage_isTorus)
  have hf : r.toSplitPinning.inclusion ≫ (𝔹).map (π ≫ d) =
      CommGroupScheme.groupHom ((𝕋).map A.scToTorus) ≫ m.pin.toSplitPinning.inclusion := by
    have eq : A.scInclusion ≫ (π ≫ d) = CommGroupScheme.groupHom A.scToTorus ≫ m.pin.inclusion :=
      subgroupIntersection_condition _ _
    have e := congrArg (𝔹).map eq
    rw [Functor.map_comp, Functor.map_comp _ (CommGroupScheme.groupHom A.scToTorus)] at e
    exact e
  have hf' := hf
  rw [Functor.map_comp _ π d] at hf'
  obtain ⟨s, j, hb, hr, hc⟩ := choose_base m.pin.toSplitPinning r.toSplitPinning
    (h.fieldBaseChange Ω) ((𝕋).map A.scToTorus) hf'
  let a : DiagramPinned F Ω := { group := C, pin := DiagramOriginalDirection.rebase r s }
  exact ⟨a, ofTorus (a := a) (m := m) (π ≫ d) ⟨D, d, π, h, rfl⟩ A.scToTorus hf j hb hr hc,
    hb⟩

end Langlands.Endoscopy.Weighted.DiagramDerivedCover
