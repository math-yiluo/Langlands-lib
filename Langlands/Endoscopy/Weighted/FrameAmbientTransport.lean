import Langlands.Endoscopy.Weighted.FrameCoverShiftData
import Langlands.Endoscopy.Weighted.FrameShiftCenter

/-! # Comparing the barred and actual ambient tori before taking the Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie LocalDuality Nonstandard CentralProjection DiagramCentersProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

namespace DiagramPinned
variable (n : DiagramPinned F K) {j : n.group ⟶ G} (B : FrameLeviCover j)

include B in
theorem maximal_in_cover : IsMaximalTorus (n.pin.inclusion ≫ j) :=
  n.maximal_ground.comp_torusCentralizer
    (IsConnectedReductive.of_fieldExtension (K := K) n.pin.isConnectedReductive)
    B.a j B.levi (B.split.1.isClosedSubgroup_torusCentralizer B.a B.levi)

/-- Use the same torus and the actual inclusion of the lower Levi. -/
def ambientOfCover : DiagramPinned F K :=
  ⟨G, n.ambientPin B.cover.isConnectedReductive j (n.maximal_in_cover B)⟩

theorem ambient_torus : IsLeviTorusMap (p := n) (n := n.ambientOfCover B) j LinearMap.id := by
  intro y
  change CommGroupScheme.groupHom y ≫ (𝔹).map n.pin.inclusion ≫ (𝔹).map j =
    CommGroupScheme.groupHom y ≫ (𝔹).map (n.pin.inclusion ≫ j)
  rw [Functor.map_comp]

theorem ambient_index :
    Nonempty (SameTorusRootDatumEmbedding (n.ambientOfCover B).pin.rootDatum n.pin.rootDatum) := by
  have hG := B.cover.isConnectedReductive
  have := hG.smooth
  have := hG.connectedSpace
  let u := B.levi.factorHom B.a (range_le_torusCentralizer B.a)
  have hu : u ≫ j = B.a := B.levi.factorHom_comp _ _
  obtain ⟨b, hb⟩ := exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer hG
    (n.pin.inclusion ≫ j) (n.maximal_in_cover B) j n.pin.inclusion rfl u (by rw [hu]; exact B.levi)
  obtain ⟨ν, hν⟩ := B.split.1.exists_cocharacter_centralizer_eq B.a
  let y : cocharacterLattice n.pin.torus := Additive.ofMul (CommGroupScheme.groupHom ν ≫ b)
  have hy : (Dynamic.centralizer (CommGroupScheme.groupHom y ≫ n.pin.inclusion ≫ j)).IsRepresentedBy j := by
    change (Dynamic.centralizer ((CommGroupScheme.groupHom ν ≫ b) ≫ n.pin.inclusion ≫ j)).IsRepresentedBy j
    rw [Category.assoc, hb, hu, hν]
    exact B.levi
  obtain ⟨E, -⟩ := n.ambient_embedding hG j (n.maximal_in_cover B) y hy
  exact ⟨E⟩

theorem ambient_center {z : n.datum.Y} (hz : z ∈ centralLattice (n.ambientOfCover B).datum) :
    z ∈ centralLattice n.datum := by
  obtain ⟨E⟩ := n.ambient_index B
  apply mem_centralLattice.mpr
  intro k
  have h := mem_centralLattice.mp hz (E.index k)
  change (n.ambientOfCover B).pin.rootDatum.toLinearMap
    ((n.ambientOfCover B).pin.rootDatum.root (E.index k)) z = 0 at h
  change n.pin.rootDatum.toLinearMap (n.pin.rootDatum.root k) z = 0
  rw [(n.ambientOfCover B).pin.isRootDatum.1, E.root_eq] at h
  rw [n.pin.isRootDatum.1]
  exact h

end DiagramPinned

namespace DiagramInnerData
variable {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {j : n.group ⟶ G}

/-- An ambient comparison on the actual Levi torus. The change of
chamber in the Galois action is allowed to depend on the automorphism. -/
structure AmbientTransport (I : DiagramInnerData L p) (n : DiagramPinned F K)
    (t : p.pin.torus ⟶ n.pin.torus) {j : n.group ⟶ G} (B : FrameLeviCover j) where
  e : RootPairing.Equiv g.datum.datum (n.ambientOfCover B).datum.datum
  projects : ∀ y, e.coweightEquiv.symm (L.C.e y) =
    RealTorusSpace.cocharacterMapInt ((𝕋).map t) (I.inner y)
  action : ∀ σ : K ≃ₐ[F] K, ∃ w : (n.ambientOfCover B).datum.datum.weylGroup, ∀ y,
    w.val.coweightEquiv.symm (e.coweightEquiv.symm
      ((pinningStar g.pin σ).val.coweightEquiv.symm y)) =
        ((n.ambientOfCover B).pin.galoisAction σ).coweightEquiv.symm (e.coweightEquiv.symm y)

namespace AmbientTransport
variable {I : DiagramInnerData L p} {t : p.pin.torus ⟶ n.pin.torus} {B : FrameLeviCover j}
  (A : I.AmbientTransport n t B)

theorem central {z : g.datum.Y} (hz : z ∈ centralLattice g.datum) :
    A.e.coweightEquiv.symm z ∈ centralLattice (n.ambientOfCover B).datum := by
  apply mem_centralLattice.mpr
  intro k
  obtain ⟨l, rfl⟩ := A.e.indexEquiv.surjective k
  rw [A.e.root'_coweightEquiv]
  exact mem_centralLattice.mp hz l

def extension (hn : n.RationalChamber) : I.CenterExtension n t where
  inner := A.e.coweightEquiv.symm
  projects := A.projects
  central _ hz := n.ambient_center B (A.central hz)
  star σ z := by
    obtain ⟨w, hw⟩ := A.action σ
    have h := hw z.val
    have hz := (diagramCenterAction g.datum (pinningStar g.pin σ).val z).property
    rw [← hn σ]
    exact (DiagramActionsProof.weyl_central (Q := (n.ambientOfCover B).datum) w.property
      (A.central hz)).symm.trans h

theorem centralOver (hn : n.RationalChamber) (R : LeviCoverRoots p n t)
    {f : p.group ⟶ n.group} (hf : IsAmbientLeviCover (p := p) (n := n) f)
    (ht : p.pin.inclusion ≫ f = CommGroupScheme.groupHom t ≫ n.pin.inclusion) :
    ((A.extension hn).shift R hf ht).CentralOver j := by
  apply DiagramShiftData.centralOver_of_torus (s := n.ambientOfCover B) _ _ _ (n.ambient_torus B)
  exact fun z => A.central z.property

end AmbientTransport
end DiagramInnerData
end Langlands.Endoscopy.Weighted
