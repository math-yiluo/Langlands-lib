import Langlands.Stabilization.Geometric.UnipotentComponentTests
import Langlands.Endoscopy.Global.LocalOrbital

/-! # Local stable representatives on a designated component -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

section Field

variable {k : Type} [Field k] [CharZero k] {M : MultipleGroup k} {i : M.Index}

private theorem bar_conj (p q : (M.component i).points) :
    M.GeometricallyConjugate (i := i) (j := i) p q ↔
    IsConj ((M.component i).G.constantPoint p (barSpec k))
      ((M.component i).G.constantPoint q (barSpec k)) := by
  have self (f : Frame M.component) (b : barSpec k ⟶ (M.component i).G.X) :
      (f.ψ i i).toFun (𝟙 _) b = b := by
    apply ((f.ψ i i).toFun (𝟙 _)).injective
    exact (f.comp i i i (𝟙 _) b).symm
  constructor
  · intro h
    obtain ⟨f,hf,_⟩ := M.isClass
    have hh := h f hf
    rw [self] at hh
    exact hh
  · intro h f _
    rw [self]
    exact h

theorem geometric_iff_local (p q : (M.component i).points) :
    M.GeometricallyConjugate (i := i) (j := i) p q ↔
    geometricConjugate (Iso.refl (M.component i).G) p q := by
  let J := (M.component i).G
  let b := toAlgebraicClosure k
  let e := baseChangeBasePointsEquiv b J
  have conj (x y : rationalPoints ((GroupScheme.baseChange b).obj J)) :
      (rationalTwist ((GroupScheme.baseChange b).mapIso (Iso.refl J))).conj x y =
        x⁻¹ * y * x := by
    rw [Functor.mapIso_refl]
    change x⁻¹ * y * (rationalPoints.mapEquiv (Iso.refl _) x) = _
    simp [rationalPoints.mapEquiv_apply,rationalPoints.map_apply]
  rw [bar_conj, isConj_iff]
  change _ ↔ ∃ x, (rationalTwist ((GroupScheme.baseChange b).mapIso (Iso.refl J))).conj x
    (e.symm (J.constantPoint p (barSpec k))) = e.symm (J.constantPoint q (barSpec k))
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨(e.symm g)⁻¹, ?_⟩
    rw [conj, inv_inv, ← map_inv, ← map_mul, ← map_mul, hg]
  · rintro ⟨g,hg⟩
    refine ⟨(e g)⁻¹, ?_⟩
    rw [conj] at hg
    apply e.symm.injective
    rw [inv_inv, map_mul, map_mul, map_inv, e.symm_apply_apply, hg]

end Field

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {ζ : W.Character} {V : Finset (Place F)}
    {δ : ζ.RegularStableClass V} {w : V} {i : (G.localGroup w.val).Index}
    {C : Component (AtPlace F w.val)}

/-- The local point in the multiple group, retaining its specified component. -/
def componentPoint (e : C = (G.localGroup w.val).component i) (p : C.points) :
    (G.localGroup w.val).toMultipleGroup.points :=
  ⟨i, e ▸ p⟩

theorem componentPoint_geometric (e : C = (G.localGroup w.val).component i) (p q : C.points) :
    GeometricAt (M := G) w (componentPoint e p) (componentPoint e q) ↔
      geometricConjugate (Iso.refl C.G) p q := by
  subst C
  exact geometric_iff_local (M := (G.localGroup w.val).toMultipleGroup) (i := i) p q

theorem componentPoint_rational (e : C = (G.localGroup w.val).component i) (p q : C.points) :
    RationalAt (M := G) w (componentPoint e p) (componentPoint e q) ↔
      ∃ x : C.points, x⁻¹ * p * x = q := by
  subst C
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g⁻¹, ?_⟩
    rw [inv_inv]
    exact (sigma_mk_injective hg).symm
  · rintro ⟨x,rfl⟩
    refine ⟨x⁻¹, ?_⟩
    simp only [componentPoint, MulAut.conj_apply, inv_inv]

theorem componentPoint_regular (e : C = (G.localGroup w.val).component i) {p q : C.points}
    (hp : RegularAt W w (componentPoint e p)) (hq : C.StronglyRegular q)
    (hg : geometricConjugate (Iso.refl C.G) p q) :
    RegularAt W w (componentPoint e q) := by
  subst C
  have h := (bar_conj (M := (G.localGroup w.val).toMultipleGroup) (i := i) p q).mp
    ((geometric_iff_local (M := (G.localGroup w.val).toMultipleGroup) (i := i) p q).mpr hg)
  refine ⟨hq, ?_⟩
  intro a t ht
  apply hp.2 t
  refine h.trans (ht.trans ?_)
  obtain ⟨x,hx⟩ := isConj_iff.mp h.symm
  have hz := (W.localTorus w.val).central i _ t
  apply isConj_iff.mpr
  refine ⟨x, ?_⟩
  dsimp only [componentPoint]
  rw [← mul_assoc, ← (commute_of_mem_center hz x).eq, mul_assoc, mul_assoc, ← mul_assoc x]
  exact congrArg (_ * ·) hx

theorem componentPoint_surj (e : C = (G.localGroup w.val).component i)
    (y : ((G.localGroup w.val).component i).points) :
    ∃ q : C.points, componentPoint e q = ⟨i,y⟩ := by
  subst C
  exact ⟨y,rfl⟩

variable {A : LocalTestData w.val} {j : A.I} {s : A.Reg j}

theorem sameComponent_of_representatives (e : A.C j = (G.localGroup w.val).component i)
    (R : A.Representatives j s) (hp : RegularAt W w (componentPoint e s.val)) :
    SameComponent W w (componentPoint e s.val)
      (fun r : ↥R.reps => componentPoint e r.val.val) where
  component _ := rfl
  regular r := componentPoint_regular e hp r.val.property (R.stable _ r.property)
  geometric r := (componentPoint_geometric e _ _).mpr (R.stable _ r.property)
  covers := by
    rintro ⟨l,y⟩ (hl : l = i) _ hg
    subst l
    obtain ⟨q,hq⟩ := componentPoint_surj e y
    rw [← hq] at hg ⊢
    obtain ⟨r,hr,h⟩ := R.covers q ((componentPoint_geometric e _ _).mp hg)
    exact ⟨⟨r,hr⟩,(componentPoint_rational e _ _).mpr h⟩
  unique := by
    intro r t h
    obtain ⟨x,hx⟩ := (componentPoint_rational e _ _).mp h
    exact Subtype.ext (R.unique _ r.property _ t.property x hx)

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (e : A.C j = (G.localGroup w.val).component i)
    (R : A.Representatives j s) (hp : Occurs δ w (componentPoint e s.val))

/-- The component of the global projection indexed by the local stable sum. -/
def representativeIndex : ↥R.reps ≃ ComponentFactors δ w i :=
  ((sameComponent_of_representatives e R hp.regular).index hV hp).choose

theorem representativeIndex_mem (r : ↥R.reps) :
    componentPoint e r.val.val ∈ (representativeIndex hV e R hp r).val.val :=
  ((sameComponent_of_representatives e R hp.regular).index hV hp).choose_spec r

include hV hp in
theorem finiteIndex (hw : w.val.isRight) :
    ∃ d : ↥R.reps ≃ ↥(factors δ w), ∀ r, componentPoint e r.val.val ∈ (d r).val := by
  have hi : Subsingleton (G.localGroup w.val).Index := by
    rcases w with ⟨v|v,hv⟩
    · simp at hw
    · exact G.finite_index_subsingleton v
  have all (a : ↥(factors δ w)) : OnComponent a i := by
    obtain ⟨q,hq,_⟩ := exists_geometric hV hp a
    exact ⟨q,hq,hi.elim _ _⟩
  let forget : ComponentFactors δ w i ≃ ↥(factors δ w) :=
    ⟨Subtype.val, fun a => ⟨a,all a⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨(representativeIndex hV e R hp).trans forget,representativeIndex_mem hV e R hp⟩

end Langlands.Stabilization.Geometric.RegularOrbit
