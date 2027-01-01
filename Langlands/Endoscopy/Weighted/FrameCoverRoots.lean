import Langlands.Endoscopy.Weighted.FrameCoverChamber
import Langlands.Endoscopy.Weighted.DiagramCoverExistence
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit

/-! # Root comparison for the preimage Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FrameLeviCover
variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} (B : FrameLeviCover i)

/-- Choose one direction upstairs whose projection defines the lower
Levi. It lies in every maximal torus of the covering Levi. -/
theorem common_direction {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    (z : Z.toGrp ⟶ B.P) (hz : IsMaximalTorus z) :
    ∃ ξ : cocharacterLattice Z,
      (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ z ≫ B.j)).IsRepresentedBy B.j ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ z ≫ B.f ≫ i)).IsRepresentedBy i := by
  have hG := B.cover.isConnectedReductive
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have hd := B.cover.isDerivedSubgroup
  have hπ := B.cover.isSimplyConnectedCover.isCentralIsogeny
  have : Mono B.d.hom.hom := hd.1.mono_overHom
  obtain ⟨ν, hν⟩ := B.split.1.exists_cocharacter_centralizer_eq B.a
  obtain ⟨ψ, hψ, -⟩ :=
    CoverPreimage.exists_cover_cocharacter_dynamic_of_isConnectedReductive hG hd B.π hπ
      (CommGroupScheme.groupHom ν ≫ B.a)
  have hl : (Dynamic.centralizer (ψ ≫ B.π ≫ B.d)).IsRepresentedBy i := by
    rw [hψ, hν]
    exact B.levi
  have hu : (torusCentralizer ψ).IsRepresentedBy B.j := by
    rw [← hπ.torusCentralizer_comap isSplitTorus_gm.isTorus ψ,
      torusCentralizer_gm_eq_dynamicCentralizer, Dynamic.centralizer_eq_comap_of_mono (ψ ≫ B.π) B.d,
      Category.assoc, ← hl.2, ← SubgroupFunctor.comap_comp]
    exact B.square.represents
  let a := hu.factorHom ψ (range_le_torusCentralizer ψ)
  have ha : a ≫ B.j = ψ := hu.factorHom_comp _ _
  have hC := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.smooth
  have := hC.isAffineHom
  have := hC.connectedSpace
  have hmax := hz.comp_torusCentralizer B.red ψ B.j hu B.closed_preimage
  obtain ⟨v, hv⟩ := exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer hC
    (z ≫ B.j) hmax B.j z rfl a (by rw [ha]; exact hu)
  rw [ha] at hv
  refine ⟨Additive.ofMul v, ?_, ?_⟩
  · change (Dynamic.centralizer (v ≫ z ≫ B.j)).IsRepresentedBy _
    rwa [hv, ← torusCentralizer_gm_eq_dynamicCentralizer]
  · change (Dynamic.centralizer (v ≫ z ≫ B.f ≫ i)).IsRepresentedBy _
    rwa [← B.square.commutes, ← Category.assoc z, ← Category.assoc v, hv]

end FrameLeviCover

namespace DiagramPinned
variable {F K : Type} [Field F] [Field K] [Algebra F K] (r : DiagramPinned F K)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (hG : IsConnectedReductive G) (j : r.group ⟶ G) (hm : IsMaximalTorus (r.pin.inclusion ≫ j))
local notation "b" => algebraBaseMap F K
local notation "𝔹" => GroupScheme.baseChange (b)

/-- An auxiliary pinning of the larger group on the very same torus. -/
def ambientPin := GaloisPinningData.ofSplittingField hG r.pin.torus
  (r.pin.inclusion ≫ j) hm K r.pin.isSplitTorus

theorem ambient_embedding (ξ : cocharacterLattice r.pin.torus)
    (hj : (Dynamic.centralizer
      (CommGroupScheme.groupHom ξ ≫ r.pin.inclusion ≫ j)).IsRepresentedBy j) :
    ∃ E : SameTorusRootDatumEmbedding (r.ambientPin hG j hm).rootDatum r.pin.rootDatum,
      Set.range E.index = {a | (r.ambientPin hG j hm).rootDatum.root' a
        (cocharacterLattice.baseChange (b) r.pin.torus ξ) = 0} := by
  let p := r.ambientPin hG j hm
  let τ := p.toSplitPinning.inclusion
  let t := r.pin.toSplitPinning.inclusion
  let ν := cocharacterLattice.baseChange (b) r.pin.torus ξ
  have := p.isConnectedReductive.isAffineHom
  have := p.isConnectedReductive.smooth
  have eq : t ≫ (𝔹).map j = τ := ((𝔹).map_comp r.pin.inclusion j).symm
  have hc : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ τ)).IsRepresentedBy ((𝔹).map j) := by
    change (Dynamic.centralizer (CommGroupScheme.groupHom
      (cocharacterLattice.baseChange (b) r.pin.torus ξ) ≫ (𝔹).map (r.pin.inclusion ≫ j))).IsRepresentedBy _
    rw [cocharacterLattice.groupHom_baseChange_dynamic, ← Dynamic.baseChangeCocharacter_comp]
    exact Dynamic.isRepresentedBy_centralizer_baseChange (b) _ hj
  have hroots := relativeRoots_centralizer_factor (T := r.pin.toSplitPinning.torus)
    dynamicLie τ t ((𝔹).map j) eq ν hc
  let E := p.isRootDatum.coweightSubgroupRootEmbedding r.pin.isRootDatum ((𝔹).map j) eq
    p.isSplitTorus p.isMaximalTorus.2.1 ν hroots
  exact ⟨E, E.range_index_eq _ (p.isRootDatum.root_range_eq_coweight_zero r.pin.isRootDatum ν hroots)⟩

end DiagramPinned

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] {p n : DiagramPinned F K}
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- The matching of all roots and coroots before aligning the two bases. -/
structure LeviCoverRoots (p n : DiagramPinned F K) (t : p.pin.torus ⟶ n.pin.torus) where
  index : p.datum.I ≃ n.datum.I
  root : ∀ i, (𝕋).map t ≫ n.pin.rootDatum.root (index i) = p.pin.rootDatum.root i
  coroot : ∀ i, p.pin.rootDatum.coroot i ≫ (𝕋).map t = n.pin.rootDatum.coroot (index i)

namespace LeviCoverRoots

private theorem restrict_index {I J U V : Type} (a : I ↪ U) (b : J ↪ V) (e : U ≃ V)
    (h : ∀ u, u ∈ Set.range a ↔ e u ∈ Set.range b) :
    ∃ j : I ≃ J, ∀ i, b (j i) = e (a i) := by
  let f := Equiv.ofInjective a a.injective
  let g := Equiv.ofInjective b b.injective
  let l : Set.range a ≃ Set.range b := e.subtypeEquiv h
  refine ⟨f.trans (l.trans g.symm), fun i => ?_⟩
  exact congrArg Subtype.val (g.apply_symm_apply (l (f i)))

theorem of_cover {f : p.group ⟶ n.group}
    (h : IsAmbientLeviCover (p := p) (n := n) f)
    (t : p.pin.torus ⟶ n.pin.torus)
    (ht : p.pin.inclusion ≫ f = CommGroupScheme.groupHom t ≫ n.pin.inclusion) :
    Nonempty (LeviCoverRoots p n t) := by
  obtain ⟨G, D, C, d, π, A, a, i, j, hcov, ha, hi, hj, hsq, hpre⟩ := h
  have hp := IsConnectedReductive.of_fieldExtension (K := K) p.pin.isConnectedReductive
  have hn := IsConnectedReductive.of_fieldExtension (K := K) n.pin.isConnectedReductive
  have hG := hcov.isConnectedReductive
  have hC := hcov.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hG.isAffineHom
  have := hG.smooth
  have := hC.isAffineHom
  have := hC.smooth
  let B : FrameLeviCover i :=
    ⟨A, a, ha, hi, D, C, d, π, hcov, p.group, hp, j, f, hi.1, ⟨hj.mono_overHom, hpre⟩, hsq⟩
  obtain ⟨ξ, hu, hl⟩ := B.common_direction p.pin.inclusion p.maximal_ground
  change (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ p.pin.inclusion ≫ j)).IsRepresentedBy j at hu
  change (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ p.pin.inclusion ≫ f ≫ i)).IsRepresentedBy i at hl
  rw [← Category.assoc p.pin.inclusion, ht, Category.assoc, ← Category.assoc] at hl
  have hm := p.maximal_ground.comp_torusCentralizer hp
    (CommGroupScheme.groupHom ξ ≫ p.pin.inclusion ≫ j) j
    (by rw [torusCentralizer_gm_eq_dynamicCentralizer]; exact hu) hj
  have hn' := n.maximal_ground.comp_torusCentralizer hn a i hi
    (ha.1.isClosedSubgroup_torusCentralizer a hi)
  let r := p.ambientPin hC j hm
  let s := n.ambientPin hG i hn'
  obtain ⟨E, hE⟩ := p.ambient_embedding hC j hm ξ hu
  obtain ⟨L, hL⟩ := n.ambient_embedding hG i hn' (ξ ≫ t) hl
  have he : r.inclusion ≫ (π ≫ d) = CommGroupScheme.groupHom t ≫ s.inclusion := by
    change (p.pin.inclusion ≫ j) ≫ π ≫ d = _ ≫ n.pin.inclusion ≫ i
    rw [Category.assoc, hsq, ← Category.assoc, ht, Category.assoc]
  have he' : r.toSplitPinning.inclusion ≫ (𝔹).map π ≫ (𝔹).map d =
      CommGroupScheme.groupHom ((𝕋).map t) ≫ s.toSplitPinning.inclusion := by
    have h := congrArg (𝔹).map he
    rw [Functor.map_comp, Functor.map_comp _ π, Functor.map_comp] at h
    exact h
  obtain ⟨-, e, -, heR, heC⟩ := DiagramDerivedCover.choose_base s.toSplitPinning
    r.toSplitPinning (hcov.fieldBaseChange K) ((𝕋).map t) he'
  have hz (u) : u ∈ Set.range E.index ↔ e u ∈ Set.range L.index := by
    rw [hE, hL]
    let y := cocharacterLattice.baseChange (algebraBaseMap F K) p.pin.torus ξ
    have hy : cocharacterLattice.baseChange (algebraBaseMap F K) n.pin.torus (ξ ≫ t) =
        y ≫ (𝕋).map t := by rw [cocharacterLattice.baseChange_comp]
    erw [hy]
    change r.rootDatum.toLinearMap (r.rootDatum.root u) y = 0 ↔
      s.rootDatum.toLinearMap (s.rootDatum.root (e u)) (y ≫ (𝕋).map t) = 0
    erw [r.isRootDatum.1, s.isRootDatum.1, ← heR]
    exact iff_of_eq (congrArg (fun z => gmEndEquiv K z = 0)
      (Category.assoc y ((𝕋).map t) (s.rootDatum.root (e u))).symm)
  obtain ⟨v, hv⟩ := restrict_index E.index L.index e hz
  refine ⟨v, fun k => ?_, fun k => ?_⟩
  · erw [← E.root_eq k, ← L.root_eq (v k), hv]
    exact heR (E.index k)
  · erw [← E.coroot_eq k, ← L.coroot_eq (v k), hv]
    exact heC (E.index k)

variable {t : p.pin.torus ⟶ n.pin.torus} (R : LeviCoverRoots p n t)

theorem eval (i : p.datum.I) (y : p.datum.Y) :
    n.datum.datum.root' (R.index i) (RealTorusSpace.cocharacterMapInt ((𝕋).map t) y) =
      p.datum.datum.root' i y := by
  change n.pin.rootDatum.toLinearMap (n.pin.rootDatum.root (R.index i)) (y ≫ (𝕋).map t) =
    p.pin.rootDatum.toLinearMap (p.pin.rootDatum.root i) y
  rw [n.pin.isRootDatum.1, p.pin.isRootDatum.1, ← R.root]
  exact congrArg (gmEndEquiv K) (Category.assoc y ((𝕋).map t) (n.pin.rootDatum.root (R.index i)))

theorem cartan (i k : p.datum.I) :
    n.datum.datum.root' (R.index i) (n.datum.datum.coroot (R.index k)) =
      p.datum.datum.root' i (p.datum.datum.coroot k) := by
  have h : n.datum.datum.coroot (R.index k) =
      RealTorusSpace.cocharacterMapInt ((𝕋).map t) (p.datum.datum.coroot k) :=
    (R.coroot k).symm
  rw [h, R.eval]

end LeviCoverRoots
end
end Langlands.Endoscopy.Weighted
