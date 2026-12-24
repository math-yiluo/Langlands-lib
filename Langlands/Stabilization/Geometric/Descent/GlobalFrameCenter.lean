import Langlands.Stabilization.Geometric.Descent.FrameCenter
import Langlands.Stabilization.Geometric.Descent.DescendantCenter
import Langlands.Stabilization.Geometric.GlobalMaps

/-! # Localization of transported central embeddings -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme Global

section FieldExtension

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C : Component F} {D : Component K}

namespace ComponentLocalization

variable (d : ComponentLocalization C D) {T : Over (Spec (CommRingCat.of K))}

theorem forget_injective : Function.Injective (d.forget (T := T)) := by
  intro x y h
  have hi : IsIso d.iso.inv.hom.hom := (Grp.forget _).map_isIso d.iso.inv
  exact (cancel_mono d.iso.inv.hom.hom).mp
    ((baseChangePointsEquiv (algebraBaseMap F K) C.G T).injective h)

theorem forget_comp {Z : GroupScheme (Spec (CommRingCat.of F))} (m : Z ⟶ C.G)
    (z : T ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj Z).X) :
    d.forget (z ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map m ≫ d.iso.hom).hom.hom) =
      baseChangePointsEquiv (algebraBaseMap F K) Z T z ≫ m.hom.hom := by
  unfold forget
  rw [← LocalGroupIso.comp_comp_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, baseChangePointsEquiv_comp]

end ComponentLocalization

variable {A : MultipleGroup F} {B : MultipleGroup K}
    (L : Localization A B) (Z : CentralTorus A)

/-- Agreement of two systems of embeddings at a single component propagates
along the two compatible frames. The localization index map can identify
several components. -/
theorem Localization.center_of_one (U : CentralTorus B)
    (e : (GroupScheme.baseChange (algebraBaseMap F K)).obj Z.Z.toGrp ≅ U.Z.toGrp)
    (k : A.Index) (hk : e.hom ≫ U.embed (L.index k) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (Z.embed k) ≫ (L.component k).iso.hom)
    (i : A.Index) : e.hom ≫ U.embed (L.index i) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (Z.embed i) ≫ (L.component i).iso.hom := by
  obtain ⟨f, hf, g, hg, hfg, _⟩ := L.compatible
  apply hom_ext_bar
  intro T a z
  apply (L.component i).forget_injective
  rw [LocalGroupIso.comp_comp_hom, ← U.compatible g hg (L.index i) (L.index k) a,
    hfg, ← LocalGroupIso.comp_comp_hom, hk, ComponentLocalization.forget_comp,
    Z.compatible f hf, ComponentLocalization.forget_comp]

namespace CentralTorus

variable {W : CommGroupScheme (Spec (CommRingCat.of K))} (hw : IsInducedTorus W)
    (e : (GroupScheme.baseChange (algebraBaseMap F K)).obj Z.Z.toGrp ≅ W.toGrp)
    (k : A.Index)

/-- Use the given local form of the torus and transport from the image of `k`. -/
def atLocalization : CentralTorus B :=
  ofComponent (A := B) hw (L.index k) (e.inv ≫
    (GroupScheme.baseChange (algebraBaseMap F K)).map (Z.embed k) ≫ (L.component k).iso.hom)
    (IsClosedSubgroup.iso_comp e.symm (((Z.closed k).baseChange _).comp_iso _))
    ((((Z.central k).baseChange _).comp_iso _).comp e.inv)

theorem localizes_atLocalization (i : A.Index) :
    e.hom ≫ (atLocalization L Z hw e k).embed (L.index i) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (Z.embed i) ≫ (L.component i).iso.hom := by
  apply L.center_of_one Z (atLocalization L Z hw e k) e k
  unfold atLocalization
  rw [ofComponent_embed, Iso.hom_inv_id_assoc]

end CentralTorus

end FieldExtension

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    (Z : GlobalCentralTorus G) (k : H.Index) (m : Z.Z.toGrp ⟶ (H.component k).G)
    (hc : IsClosedSubgroup m) (hz : IsCentral m)

namespace GlobalCentralTorus

/-- Give an existing global torus new compatible central embeddings in a
second global group, starting from one rational component. -/
def ofComponent : GlobalCentralTorus H where
  toCentralTorus := CentralTorus.ofComponent (A := H.toMultipleGroup) Z.induced k m hc hz
  localTorus v := CentralTorus.atLocalization (H.localization v)
    (CentralTorus.ofComponent (A := H.toMultipleGroup) Z.induced k m hc hz)
    (Z.localTorus v).induced (Z.identify v) k
  identify v := Z.identify v
  localizes v := CentralTorus.localizes_atLocalization (H.localization v)
    (CentralTorus.ofComponent (A := H.toMultipleGroup) Z.induced k m hc hz)
    (Z.localTorus v).induced (Z.identify v) k

@[simp] theorem ofComponent_embed : (Z.ofComponent k m hc hz).embed k = m :=
  CentralTorus.ofComponent_embed (A := H.toMultipleGroup) Z.induced k m hc hz

end GlobalCentralTorus

namespace Descent.GlobalDescendant

variable {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points} (E : GlobalDescendant q s H l)

/-- The original global kernel with the embeddings induced on the descendant. -/
def center : GlobalCentralTorus H :=
  q.globalKernel.ofComponent l E.centerEmbedding E.centerEmbedding_closed E.centerEmbedding_central

theorem center_embed : E.center.embed l = E.centerEmbedding :=
  q.globalKernel.ofComponent_embed l E.centerEmbedding E.centerEmbedding_closed
    E.centerEmbedding_central

theorem center_embed_comp : E.center.embed l ≫ E.inclusion = q.globalKernel.embed i := by
  rw [E.center_embed, E.centerEmbedding_comp]

end Descent.GlobalDescendant

end Langlands.Stabilization.Geometric
