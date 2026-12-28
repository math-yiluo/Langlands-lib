import Langlands.Endoscopy.Weighted.DiagramPairExponential
import Langlands.Endoscopy.Weighted.SignedPeriodPairing

noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus.ScalarMap
open Nonstandard DiagramRootSymmetry DiagramAmbient Principal RootSigns
open scoped Classical
set_option maxHeartbeats 1500000

variable {I X Y F K L : Type} [AddCommGroup X] [AddCommGroup Y]
  [CommGroup F] [CommGroup K] [CommGroup L]
  {Λ A B M N U V R : Type*} [Group Λ] [CommGroup A] [CommGroup B]
  [CommGroup M] [CommGroup N] [CommGroup U] [CommGroup V] [CommGroup R]
  [MulDistribMulAction Λ R] {Z : TorusComplex Λ A B} {Z' : TorusComplex Λ M N}
  {G₀ : TorusComplex Λ U V} {Q : RootDatum I X Y}
  {P₀ : AbsoluteTorus Q.flip Z F} {P₁ : AbsoluteTorus Q.flip Z' K}
  {E : AbsoluteTorus Q G₀ L} {e : Z.Map Z'} {w : F →* K}
  (s : P₀.ScalarMap P₁ e w) {C₀ : TorusLogCup G₀ e R} {χ : w.ker →* L →* R}

def rootPeriod (i : I) (v : e.f₁.ker) : w.ker :=
  ⟨P₀.root i v.val, by rw [MonoidHom.mem_ker,← s.root,show e.f₁ v.val = 1 from v.property,map_one]⟩

def corootPeriod (i : I) (u : w.ker) : e.f₀.ker :=
  ⟨P₀.coroot i u.val, by rw [MonoidHom.mem_ker,s.coroot,show w u.val = 1 from u.property,map_one]⟩

/-- Period evaluation on absolute generators of the two lattices. -/
structure Periods (s : P₀.ScalarMap P₁ e w) (E : AbsoluteTorus Q G₀ L)
    (C₀ : TorusLogCup G₀ e R) (χ : w.ker →* L →* R) : Prop where
  left : ∀ i v u, C₀.left v (E.coroot i u) = χ (s.rootPeriod i v) u
  right : ∀ i u v, C₀.right (s.corootPeriod i u) v = χ u (E.root i v)

variable {O : Type} [Fintype O]

/-- A character in the second variable for every tuple. The first
variable is used only at periods in the two evaluation formulas. -/
def tupleCharacter (χ : w.ker →* L →* R) (t : O → F) : (O → L) →* R :=
  ∏ k, if h : t k ∈ w.ker then (χ ⟨t k,h⟩).comp (Pi.evalMonoidHom (fun _ => L) k) else 1

theorem tupleCharacter_apply (t : O → w.ker) (y : O → L) :
    tupleCharacter χ (fun k => (t k).val) y = ∏ k, χ (t k) (y k) := by
  rw [tupleCharacter,MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [dite_eq_left (t k).property]
  rfl

theorem tupleCharacter_one (χ : w.ker →* L →* R) : tupleCharacter (O := O) χ 1 = 1 := by
  apply MonoidHom.ext
  intro y
  change tupleCharacter χ (fun _ : O => 1) y = 1
  have h := tupleCharacter_apply (χ := χ) (fun _ : O => 1) y
  simpa only [Subgroup.coe_one,map_one,MonoidHom.one_apply,Finset.prod_const_one] using h

namespace Periods
variable {s} (D : s.Periods E C₀ χ)
include D

theorem left_tuple (l : O → I) (v : e.f₁.ker) (y : O → L) :
    C₀.left v (∏ k, E.coroot (l k) (y k)) =
      tupleCharacter χ (fun k => P₀.root (l k) v.val) y := by
  rw [map_prod]
  exact (Finset.prod_congr rfl (fun k _ => D.left (l k) v (y k))).trans
    (tupleCharacter_apply (fun k => s.rootPeriod (l k) v) y).symm

theorem right_tuple (l : O → I) (u : e.f₀.ker) (t : O → F) (ht : ∀ k, t k ∈ w.ker)
    (hu : u.val = ∏ k, P₀.coroot (l k) (t k)) (v : V) :
    C₀.right u v = tupleCharacter χ t (fun k => E.root (l k) v) := by
  let z : O → w.ker := fun k => ⟨t k,ht k⟩
  have h : u = ∏ k, s.corootPeriod (l k) (z k) := by
    apply Subtype.ext
    refine hu.trans ?_
    exact (map_prod e.f₀.ker.subtype (fun k => s.corootPeriod (l k) (z k)) Finset.univ).symm
  rw [h,map_prod,MonoidHom.finsetProd_apply]
  exact (Finset.prod_congr rfl (fun k _ => D.right (l k) (z k) v)).trans
    (tupleCharacter_apply z (fun k => E.root (l k) v)).symm

end Periods

namespace Periods
variable {D D' H A₀ B₀ G G' : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' H A₀ B₀}
  {P : DiagramRootTable T} {C : DiagramAmbient P G G'} [Fintype D.I]
  {r : Roots C} (b : C.WallPairs r) (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {Z₀ : AbsoluteTorus D.datum.flip Z F} {Z₁ : AbsoluteTorus D.datum.flip Z' K}
  {G₁ : AbsoluteTorus D.datum G₀ L} {m : Z₀.ScalarMap Z₁ e w}
  (p : Z₀.Cover) (q : G₁.Cover) (H₀ : m.Periods G₁ C₀ χ)
include H₀

theorem first (v : e.f₁.ker) (y : C.highestLifts r → L) :
    C₀.left v (((b.geometric hb).sc q).a y) =
    tupleCharacter χ (((b.dual hb).ad p).α v.val) y :=
  H₀.left_tuple (fun k => b.leg k false) v y

theorem second (v : e.f₁.ker) (y : C.highestLifts r → L) :
    C₀.left v (((b.geometric hb).sc q).b y) =
    tupleCharacter χ (((b.dual hb).ad p).β v.val) y :=
  H₀.left_tuple (fun k => b.leg k true) v y

theorem corner (lift : F →* (C.highestLifts r → F)) (diag : K →* (C.highestLifts r → K))
    (comm : ∀ u, Exponential.aux (C.highestLifts r) w (lift u) = diag (w u))
    (u : e.f₀.ker) (y : w.ker) (hu : u.val = ((b.dual hb).sc p).a (lift y.val)) (v : V) :
    C₀.right u v = tupleCharacter χ (lift y.val) (((b.geometric hb).ad q).α v) := by
  have he := comm y.val
  rw [show w y.val = 1 from y.property,map_one] at he
  exact H₀.right_tuple (fun k => b.leg k false) u (lift y.val) (fun k => congrFun he k) hu v

end Periods
end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus.ScalarMap
