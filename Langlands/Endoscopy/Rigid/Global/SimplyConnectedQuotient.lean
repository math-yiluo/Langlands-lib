import Langlands.Endoscopy.Rigid.Global.SchemeLocalization
import Langlands.Endoscopy.Rigid.Abelianized
import Langlands.Endoscopy.Rigid.AbelianizedBijectiveProof

/-! # The global quotient by twisted simply connected cocycles

Kaletha, *Global rigid inner forms*, §3.8. The quotient called `H¹_ab` at
the beginning of the section is denoted by `H¹_sc` in Theorem 3.8.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {Z G Gsc : GroupScheme (Spec (CommRingCat.of F))}
  (E : PExtension ιF) (z : Z ⟶ G) (p : Gsc ⟶ G)

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The difference of two cocycles comes from a Galois cocycle on the
simply connected cover with the action twisted by the first cocycle. -/
def ScRelation (c d : RigidCocycle E (G.affinePoints A) (pointSubgroup K z)) : Prop :=
  ∃ y : Γ → Gsc.affinePoints A, IsLocallyConstant y ∧
    (∀ e : E.carrier, d.val.val e * (c.val.val e)⁻¹ = Gsc.affinePointsTarget p A (y (E.proj e))) ∧
    ∀ (e : E.carrier) (τ : Γ), IsLiftedConjugate p (c.val.val e) (E.proj e • y τ)
      ((y (E.proj e))⁻¹ * y (E.proj e * τ))

/-- The quotient of global rigid cohomology by the identifications from `ScRelation`.
For a reductive pair `p` is the simply connected cover followed by the derived inclusion. -/
def H1sc : Type u :=
  Quot fun x x' : SchemeRigidH1 z E =>
    ∃ c d, RigidH1.mk E c = x ∧ RigidH1.mk E d = x' ∧ ScRelation E z p c d

/-- The natural projection from the original pointed set. -/
def H1sc.mk : SchemeRigidH1 z E → H1sc E z p := Quot.mk _

instance : One (H1sc E z p) := ⟨H1sc.mk E z p 1⟩

theorem H1sc.mk_surjective : Function.Surjective (H1sc.mk E z p) := by
  intro x
  exact Quot.inductionOn x fun y => ⟨y, rfl⟩

variable {E z p} {c d : RigidCocycle E (G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))
  (pointSubgroup (AlgebraicClosure F) z)}

theorem ScRelation.restrict_eq (h : ScRelation E z p c d) :
    restrictCocycle E c = restrictCocycle E d := by
  obtain ⟨y, _, he, _⟩ := h
  apply MonoidHom.ext
  intro x
  have h1 := he 1
  rw [map_one, cocycle_one, cocycle_one, inv_one, one_mul] at h1
  have hx := he (E.incl x)
  rw [E.proj_incl, ← h1] at hx
  exact (mul_inv_eq_one.mp hx).symm

/-- Restriction to the global band is defined on the quotient. -/
def H1sc.restriction (E : PExtension ιF) (hz : IsCentral z) (p : Gsc ⟶ G) :
    H1sc E z p → InvariantHom ιF (pointSubgroup K z) :=
  Quot.lift (schemeRestriction E hz) (by
    rintro _ _ ⟨c, d, rfl, rfl, h⟩
    exact Subtype.ext h.restrict_eq)

theorem H1sc.restriction_mk (hz : IsCentral z) (x : SchemeRigidH1 z E) :
    H1sc.restriction E hz p (H1sc.mk E z p x) = schemeRestriction E hz x := rfl

variable (ιF) (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)

open private AbelianizedH1.center_of_conj_one AbelianizedH1.conj_one_iff from
  Langlands.Endoscopy.Rigid.AbelianizedBijectiveProof

/-- Centrality of a geometric point persists after extending to the local closure. -/
theorem localizePoint_center (hG : IsConnectedReductive G) {x : G.affinePoints A}
    (hx : x ∈ Subgroup.center (G.affinePoints A)) : localizePoint ιF v G x ∈ Subgroup.center _ := by
  have h := AbelianizedH1.center_of_conj_one hG x ((AbelianizedH1.conj_one_iff x).mpr hx)
  apply Subgroup.mem_center_iff.mpr
  intro a
  let e := coefficientBaseChangeEquiv F L M G
  apply e.injective
  rw [map_mul, map_mul, show e (localizePoint ιF v G x) = _ from localizePoint_eq ιF v G x]
  rw [Lie.affineMap_apply]
  exact (h _ _ (e a)).symm

theorem localizePoint_conjugate (hG : IsConnectedReductive G) {x : G.affinePoints A}
    {y y' : Gsc.affinePoints A} (hy : IsLiftedConjugate p x y y') :
    IsLiftedConjugate (atCompletion v p) (localizePoint ιF v G x)
      (localizePoint ιF v Gsc y) (localizePoint ιF v Gsc y') := by
  obtain ⟨b, t, hb, rfl, rfl⟩ := hy
  exact ⟨localizePoint ιF v G b, localizePoint ιF v Gsc t, localizePoint_center ιF v hG hb,
    by rw [map_mul, localizePoint_target], by rw [map_mul, map_mul, map_inv]⟩

variable {ιF v} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  (l : LocalizingMap v E W)

theorem ScRelation.localize (h : ScRelation E z p c d) (hG : IsConnectedReductive G) :
    Rigid.AbRelation W (atCompletion v z) (atCompletion v p)
      (localizeCocycle l (schemeCoefficientMap ιF v z) c)
      (localizeCocycle l (schemeCoefficientMap ιF v z) d) := by
  obtain ⟨y, hy, he, ht⟩ := h
  refine ⟨fun σ => localizePoint ιF v Gsc (y (decomp ιF v σ)),
    (hy.comp_continuous (decomp ιF v).continuous).comp (localizePoint ιF v Gsc), ?_, ?_⟩
  · intro w
    change localizePoint ιF v G (d.val.val (l.map w)) *
      (localizePoint ιF v G (c.val.val (l.map w)))⁻¹ = _
    rw [← map_inv, ← map_mul, he, l.proj_map, localizePoint_target]
  · intro w τ
    have hh := localizePoint_conjugate ιF v hG (ht (l.map w) (decomp ιF v τ))
    rw [l.proj_map, localizePoint_smul, map_mul, map_inv, ← map_mul (decomp ιF v)] at hh
    exact hh

/-- Localization of the quotient for a connected reductive target. -/
def H1sc.localization (hG : IsConnectedReductive G) (z : Z ⟶ G) (p : Gsc ⟶ G)
    (l : LocalizingMap v E W) : H1sc E z p → Rigid.AbelianizedH1 W (atCompletion v z) (atCompletion v p) :=
  Quot.lift (fun x => Rigid.AbelianizedH1.mk W _ _ (schemeLocalization z l x)) (by
    rintro _ _ ⟨c, d, rfl, rfl, h⟩
    exact Quot.sound ⟨_, _, rfl, rfl, h.localize l hG⟩)

theorem H1sc.localization_mk (hG : IsConnectedReductive G) (x : SchemeRigidH1 z E) :
    H1sc.localization hG z p l (H1sc.mk E z p x) =
      Rigid.AbelianizedH1.mk W _ _ (schemeLocalization z l x) := rfl

end Langlands.Endoscopy.Rigid.Global
