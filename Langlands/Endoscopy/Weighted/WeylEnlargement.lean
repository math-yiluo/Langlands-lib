import Langlands.Endoscopy.Weighted.WeylSpecialization
import Langlands.Endoscopy.Weighted.TorusEnlargement

/-! # Enlargements admitting lifts of both points -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {G W U V R S A B : Type*} [Group G] [Group W] [CommGroup U] [CommGroup V]
  [CommGroup R] [CommGroup S] [CommGroup A] [CommGroup B]
  {C : TorusComplex G U V} {D : TorusComplex W R S}
  (E : TorusEnlargement C A) (H : TorusEnlargement D B)

namespace TorusEnlargement

/-- A point coordinate that lifts the given representative to the point
extension, with an admissible cochain after reducing by a boundary. -/
structure PointLift (x : (G → U) × V) where
  a : A
  fixed : ∀ g, E.act g a * E.right g x.2 = a
  regular : E.regular (E.reduce x a).1

namespace PointLift
variable {E H} {x : (G → U) × V} {z : (W → R) × S} (e : E.PointLift x) (d : H.PointLift z)

def representative := E.reduce x e.a

theorem cycle (hx : C.IsCycle x) : E.full.IsCycle e.representative :=
  E.reduce_cycle hx _ e.fixed e.regular

theorem cochain (g : G) : e.representative.1 g = (x.1 g / E.left g e.a, E.right g x.2) := by
  refine Prod.ext rfl ?_
  exact div_eq_iff_eq_mul'.mpr (e.fixed g).symm

theorem pair (Q : C.Pairing D) (P : E.point.Pairing H.cochain) (T : E.full.Pairing H.full)
    (hp : TorusComplex.Natural E.forgetPoint H.includeCochain P Q)
    (ht : TorusComplex.Natural E.includeFull H.dropPoint P T)
    (hx : C.IsCycle x) (hz : D.IsCycle z) :
    Q.pair x z = T.pair e.representative d.representative := by
  have hy := E.liftPoint_cycle hx _ e.fixed
  have hw := H.liftPoint_cycle hz _ d.fixed
  have hy' := E.includeFull.cycle hy
  have hw' := H.includeFull.cycle hw
  have hr := e.cycle hx
  have hs := d.cycle hz
  rw [representative, E.reduce_eq] at hr ⊢
  rw [representative, H.reduce_eq] at hs ⊢
  rw [T.change_left _ _ _ hy' hs hr, T.change_right _ _ _ hy' hw' hs, ← ht _ _ hy hw']
  exact (hp _ _ hy hz).symm

end PointLift
end TorusEnlargement

namespace WeylCup.Model.Specialization
variable {Γ : Type} [Group Γ] {R' S' B' : Type*} [CommGroup R'] [CommGroup S'] [CommGroup B']
  {D' : TorusComplex Γ R' S'} {M : Model Γ} {π : Γ →* G}
  {E} {H' : TorusEnlargement D' B'} (T : M.Specialization π E.full H'.full)
  {x : (G → U) × V} {z : (Γ → R') × S'}

theorem pair_lifts (Q : C.Pairing D') (P : E.point.Pairing H'.cochain)
    (hp : TorusComplex.Natural E.forgetPoint H'.includeCochain P Q)
    (ht : TorusComplex.Natural E.includeFull H'.dropPoint P T.pairing)
    (e : E.PointLift x) (d : H'.PointLift z) (h : T.Represents e.representative d.representative)
    (hx : C.IsCycle x) (hz : D'.IsCycle z) : Q.pair x z = M.reference :=
  (e.pair d Q P T.pairing hp ht hx hz).trans (T.pair_eq h (e.cycle hx) (d.cycle hz))

end WeylCup.Model.Specialization
end Langlands.Endoscopy.Weighted
