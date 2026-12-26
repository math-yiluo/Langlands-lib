import Langlands.Ngo.Hitchin.TameInertiaAverage
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Tactic.Ring

/-! # Translated weights on square-zero kernels of powers of units -/

noncomputable section
namespace Langlands.Ngo.Hitchin.TameInertia

variable {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)

abbrev unitKer := (Units.map f.toMonoidHom).ker

private theorem unitKer_iff (x : Bˣ) : x ∈ unitKer f ↔ f x.val = 1 :=
  ⟨fun h ↦ congrArg Units.val (show Units.map f.toMonoidHom x = 1 from h),
    fun h ↦ Units.ext h⟩

variable (sq : ∀ x y, f x = 0 → f y = 0 → x * y = 0)

private theorem ker_gap (x : unitKer f) : f (x.val.val - 1) = 0 := by
  rw [map_sub, (unitKer_iff f _).mp x.property, map_one, sub_self]

private def scale (b : B) : unitKer f →* unitKer f where
  toFun x :=
    let a := b * (x.val.val - 1)
    have h : f a = 0 := by unfold a; rw [map_mul, ker_gap, mul_zero]
    have hv : (1 + a) * (1 - a) = 1 := by
      rw [show (1 + a) * (1 - a) = 1 - a * a by ring, sq a a h h, sub_zero]
    ⟨⟨1 + a, 1 - a, hv, (mul_comm _ _).trans hv⟩, (unitKer_iff f _).mpr
      (by change f (1 + a) = 1; rw [map_add, map_one, h, add_zero])⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change 1 + b * ((1 : B) - 1) = 1
    simp
  map_mul' := by
    intro x y
    apply Subtype.ext
    apply Units.ext
    change 1 + b * (x.val.val * y.val.val - 1) =
      (1 + b * (x.val.val - 1)) * (1 + b * (y.val.val - 1))
    have h := sq _ _ (ker_gap f x) (ker_gap f y)
    calc
      _ = (1 + b * (x.val.val - 1)) * (1 + b * (y.val.val - 1)) +
          (b - b * b) * ((x.val.val - 1) * (y.val.val - 1)) := by ring
      _ = _ := by rw [h, mul_zero, add_zero]

private theorem scale_total {G : Type*} [Fintype G] (b : G → B) (hb : ∑ g, b g = 1)
    (x : unitKer f) : ∏ g, scale f sq (b g) x = x := by
  classical
  have h : ∀ s : Finset G, ∏ g ∈ s, scale f sq (b g) x = scale f sq (∑ g ∈ s, b g) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.prod_empty]
      apply Subtype.ext
      apply Units.ext
      change (1 : B) = 1 + 0 * (x.val.val - 1)
      simp
    | @insert g s hg ih =>
      rw [Finset.sum_insert hg, Finset.prod_insert hg, ih]
      apply Subtype.ext
      apply Units.ext
      let c := ∑ i ∈ s, b i
      let a := x.val.val - 1
      change (1 + b g * a) * (1 + c * a) = 1 + (b g + c) * a
      calc
        _ = 1 + (b g + c) * a + b g * c * (a * a) := by ring
        _ = _ := by rw [sq a a (ker_gap f x) (ker_gap f x), mul_zero, add_zero]
  rw [h, hb]
  apply Subtype.ext
  apply Units.ext
  change 1 + 1 * (x.val.val - 1) = x.val.val
  ring

variable {G I M N : Type*} [Group G] [Fintype G] [MulSemiringAction G B]
  [Fintype I] [CommGroup M] [CommGroup N] (q : M →* N) (r : G → M →* M)
  (e : M ≃* (I → Bˣ)) (he : ∀ x, q x = 1 ↔ ∀ j, f (e x j).val = 1)

private def coordinates : q.ker ≃* (I → unitKer f) where
  toFun x j := ⟨e x.val j, (unitKer_iff f _).mpr ((he x.val).mp x.property j)⟩
  invFun y := ⟨e.symm (fun j ↦ (y j).val), (he _).mpr (fun j ↦ by
    rw [e.apply_symm_apply]
    exact (unitKer_iff f _).mp (y j).property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := by
    funext j
    apply Subtype.ext
    exact congrFun (e.apply_symm_apply (fun i ↦ (y i).val)) j
  map_mul' x y := by
    funext j
    apply Subtype.ext
    exact congrFun (e.map_mul x.val y.val) j

private def twist (b : B) : q.ker →* q.ker :=
  let c := coordinates f q e he
  c.symm.toMonoidHom.comp (MonoidHom.pi (fun j ↦
    (scale f sq b).comp ((Pi.evalMonoidHom _ j).comp c.toMonoidHom)))

omit [Fintype I] in
private theorem twist_apply (b : B) (x : q.ker) (j : I) :
    coordinates f q e he (twist f sq q e he b x) j =
      scale f sq b (coordinates f q e he x j) := by
  let c := coordinates f q e he
  exact congrFun (c.apply_symm_apply (fun i ↦ scale f sq b (c x i))) j

private def deck (hd : ∀ g : G, ∀ z : B, f z = 1 → f (g • z) = 1) (g : G) :
    unitKer f →* unitKer f where
  toFun x := ⟨Units.map (MulSemiringAction.toRingHom G B g).toMonoidHom x.val,
    (unitKer_iff f _).mpr (hd g _ ((unitKer_iff f _).mp x.property))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

omit [Fintype G] in
private theorem deck_scale (hd : ∀ g : G, ∀ z : B, f z = 1 → f (g • z) = 1)
    (g : G) (b : B) (x : unitKer f) :
    deck f hd g (scale f sq b x) = scale f sq (g • b) (deck f hd g x) := by
  apply Subtype.ext
  apply Units.ext
  change g • (1 + b * (x.val.val - 1)) = 1 + (g • b) * (g • x.val.val - 1)
  simp only [smul_add, smul_mul', smul_sub, smul_one]

/-- The linear action on coordinates may have arbitrary integral matrix
coefficients, provided the underlying action on points is a group action. -/
def unitAveraging
    (hone : ∀ x, r 1 x = x) (hmul : ∀ g h x, r (g * h) x = r g (r h x))
    (hstable : ∀ g x, q x = 1 → q (r g x) = 1)
    (hd : ∀ g : G, ∀ z : B, f z = 1 → f (g • z) = 1)
    (m : G → I → I → ℤ)
    (hr : ∀ g x j, e (r g x) j =
      ∏ i, (Units.map (MulSemiringAction.toRingHom G B g).toMonoidHom (e x i)) ^ m g i j)
    (w : B) (hw : ∑ g : G, g • w = 1) :
    Averaging q r where
  one := hone
  mul := hmul
  stable := hstable
  weight g := twist f sq q e he (g • w)
  total x := by
    apply (coordinates f q e he).injective
    rw [map_prod]
    funext j
    rw [Finset.prod_apply]
    simp only [twist_apply]
    exact scale_total f sq _ hw _
  translate i g x y hxy := by
    let c := coordinates f q e he
    have hcoord (z z' : q.ker) (hz : r i z = (z' : M)) (j : I) :
        c z' j = ∏ k, deck f hd i (c z k) ^ m i k j := by
      apply Subtype.ext
      change e z'.val j = (unitKer f).subtype (∏ k, deck f hd i (c z k) ^ m i k j)
      rw [← hz, hr, map_prod]
      simp only [map_zpow]
      rfl
    let t := twist f sq q e he (g • w) x
    let z : q.ker := ⟨r i t, hstable i _ t.property⟩
    suffices z = twist f sq q e he ((i * g) • w) y from congrArg Subtype.val this
    apply c.injective
    funext j
    rw [hcoord t z rfl, mul_smul]
    unfold t c
    simp only [twist_apply]
    rw [hcoord x y hxy, map_prod]
    simp only [map_zpow, deck_scale, c]

end Langlands.Ngo.Hitchin.TameInertia
