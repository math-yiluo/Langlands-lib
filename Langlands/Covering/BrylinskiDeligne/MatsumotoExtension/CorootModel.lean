import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.TorusExt

/-!
# Twisted products in simple-coroot coordinates

When the simple coroots span the cocharacter lattice, the characters of `X` with values in
`Kˣ` (the rational points of the split torus) are the products `∏_d h_d(t_d)` of the simple
coroot elements, with uniquely determined coordinates `t : Δ → Kˣ` (`projV`). A central
extension of the torus by `A` can therefore be written as a twisted product `A ×_f (Δ → Kˣ)`
for a normalized two-cocycle `f` of the coordinate group (`TwistProd`). This file sets up these
twisted products and assembles a `TorusExt` from lifts of the simple coroots in such a product
(`corootExt`).
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v

/-- A normalized two-cocycle of a commutative group with values in a commutative group, for the
trivial action. -/
structure TwistCocycle (V : Type u) (A : Type v) [CommGroup V] [CommGroup A] where
  /-- The values of the cocycle. -/
  toFun : V → V → A
  cocycle : ∀ s t r, toFun s t * toFun (s * t) r = toFun s (t * r) * toFun t r
  one_one : toFun 1 1 = 1

namespace TwistCocycle

variable {V : Type u} {A : Type v} [CommGroup V] [CommGroup A] (f : TwistCocycle V A)

@[simp] theorem one_left (t : V) : f.toFun 1 t = 1 := by
  have h := f.cocycle 1 1 t
  rw [one_mul, one_mul, f.one_one, one_mul] at h
  exact (mul_eq_left.mp h.symm)

@[simp] theorem one_right (t : V) : f.toFun t 1 = 1 := by
  have h := f.cocycle t 1 1
  rw [mul_one, mul_one, f.one_one, mul_one] at h
  exact mul_eq_left.mp h

/-- A bimultiplicative function is a two-cocycle. -/
def ofBimul (g : V → V → A) (hl : ∀ s s' t, g (s * s') t = g s t * g s' t)
    (hr : ∀ s t t', g s (t * t') = g s t * g s t') : TwistCocycle V A where
  toFun := g
  cocycle s t r := by rw [hl, hr]; ac_rfl
  one_one := by
    have h := hl 1 1 1
    rw [one_mul] at h
    exact (mul_eq_left.mp h.symm)

end TwistCocycle

/-- The twisted product `A ×_f V`: pairs `(a, t)` with `(a, t)(a', t') = (a a' f(t, t'), t t')`. -/
@[ext]
structure TwistProd {V : Type u} {A : Type v} [CommGroup V] [CommGroup A]
    (f : TwistCocycle V A) where
  /-- The coefficient coordinate. -/
  fst : A
  /-- The coordinate in the base group. -/
  snd : V

namespace TwistProd

variable {V : Type u} {A : Type v} [CommGroup V] [CommGroup A] {f : TwistCocycle V A}

instance : Mul (TwistProd f) := ⟨fun x y => ⟨x.fst * y.fst * f.toFun x.snd y.snd, x.snd * y.snd⟩⟩

instance : One (TwistProd f) := ⟨⟨1, 1⟩⟩

instance : Inv (TwistProd f) := ⟨fun x => ⟨(x.fst * f.toFun x.snd⁻¹ x.snd)⁻¹, x.snd⁻¹⟩⟩

@[simp] theorem mul_fst (x y : TwistProd f) :
    (x * y).fst = x.fst * y.fst * f.toFun x.snd y.snd := rfl

@[simp] theorem mul_snd (x y : TwistProd f) : (x * y).snd = x.snd * y.snd := rfl

@[simp] theorem one_fst : (1 : TwistProd f).fst = 1 := rfl

@[simp] theorem one_snd : (1 : TwistProd f).snd = 1 := rfl

@[simp] theorem inv_snd (x : TwistProd f) : x⁻¹.snd = x.snd⁻¹ := rfl

instance : Group (TwistProd f) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · simp only [mul_fst, mul_snd]
        calc x.fst * y.fst * f.toFun x.snd y.snd * z.fst * f.toFun (x.snd * y.snd) z.snd
            = x.fst * y.fst * z.fst * (f.toFun x.snd y.snd * f.toFun (x.snd * y.snd) z.snd) := by
              ac_rfl
          _ = x.fst * y.fst * z.fst * (f.toFun x.snd (y.snd * z.snd) * f.toFun y.snd z.snd) := by
              rw [f.cocycle]
          _ = _ := by ac_rfl
      · exact mul_assoc _ _ _)
    (fun x => by ext <;> simp)
    (fun x => by
      ext
      · change (x.fst * f.toFun x.snd⁻¹ x.snd)⁻¹ * x.fst * f.toFun x.snd⁻¹ x.snd = 1
        rw [mul_assoc, inv_mul_cancel]
      · exact inv_mul_cancel x.snd)

/-- The inclusion `a ↦ (a, 1)` of the coefficients. -/
def incl : A →* TwistProd f where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- The projection `(a, t) ↦ t`. -/
def sndHom : TwistProd f →* V where
  toFun x := x.snd
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem incl_fst (a : A) : (incl a : TwistProd f).fst = a := rfl

@[simp] theorem incl_snd (a : A) : (incl a : TwistProd f).snd = 1 := rfl

@[simp] theorem sndHom_apply (x : TwistProd f) : sndHom x = x.snd := rfl

theorem incl_mul (a : A) (x : TwistProd f) : incl a * x = ⟨a * x.fst, x.snd⟩ := by
  ext <;> simp

theorem incl_injective : Function.Injective (incl : A →* TwistProd f) :=
  fun _ _ h => congrArg TwistProd.fst h

theorem incl_comm (a : A) (x : TwistProd f) : incl a * x = x * incl a := by
  ext
  · simp only [mul_fst, incl_fst, incl_snd, f.one_left, f.one_right, mul_one]
    exact mul_comm _ _
  · simp

theorem eq_incl_of_snd_eq_one {x : TwistProd f} (h : x.snd = 1) : x = incl x.fst := by
  ext
  · rfl
  · exact h

/-- In the twisted product of a commutative group, conjugation multiplies by the commutator
`f(s, t) f(t, s)⁻¹` of the cocycle. -/
theorem mul_mul_inv (x y : TwistProd f) :
    x * y * x⁻¹ = incl (f.toFun x.snd y.snd / f.toFun y.snd x.snd) * y := by
  rw [mul_inv_eq_iff_eq_mul]
  ext
  · simp only [mul_fst, mul_snd, incl_fst, incl_snd, f.one_left, mul_one, one_mul]
    rw [div_eq_mul_inv]
    calc x.fst * y.fst * f.toFun x.snd y.snd
        = f.toFun x.snd y.snd * ((f.toFun y.snd x.snd)⁻¹ * f.toFun y.snd x.snd) * y.fst *
            x.fst := by rw [inv_mul_cancel, mul_one]; ac_rfl
      _ = _ := by ac_rfl
  · simp only [mul_snd, incl_snd, one_mul]
    exact mul_comm _ _

end TwistProd

theorem prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (n : ι → ℤ) (a : G) :
    ∏ i ∈ s, a ^ n i = a ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-! ### Simple-coroot coordinates on the torus -/

section Coordinates

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {K : Type u} [Field K]

theorem corootChar_one (i : J) :
    ChevalleyData.corootChar (P := P) i (1 : Kˣ) = 1 := by
  apply MonoidHom.ext
  intro x
  simp [ChevalleyData.corootChar]

theorem corootChar_mul (i : J) (u u' : Kˣ) :
    ChevalleyData.corootChar (P := P) i (u * u') =
      ChevalleyData.corootChar (P := P) i u * ChevalleyData.corootChar (P := P) i u' := by
  apply MonoidHom.ext
  intro x
  simp [ChevalleyData.corootChar, mul_zpow]

variable (P b K) in
/-- The point `∏_d h_d(t_d)` of the torus with simple-coroot coordinates `t`. -/
def projV : (b.support → Kˣ) →* (Multiplicative X →* Kˣ) where
  toFun t := ∏ d : b.support, ChevalleyData.corootChar (P := P) (d : J) (t d)
  map_one' := by
    simp only [Pi.one_apply, corootChar_one, Finset.prod_const_one]
  map_mul' t t' := by
    simp only [Pi.mul_apply, corootChar_mul, Finset.prod_mul_distrib]

theorem projV_apply (t : b.support → Kˣ) :
    projV P b K t = ∏ d : b.support, ChevalleyData.corootChar (P := P) (d : J) (t d) := rfl

theorem rootValue_projV (i : J) (t : b.support → Kˣ) :
    rootValue P i (projV P b K t) = ∏ d : b.support, t d ^ P.pairing i d :=
  rootValue_prod_corootChar i t

theorem projV_mulSingle [DecidableEq b.support] (i : b.support) (u : Kˣ) :
    projV P b K (Pi.mulSingle i u) = ChevalleyData.corootChar (P := P) (i : J) u := by
  rw [projV_apply, Fintype.prod_eq_single i (fun d hd => by
    rw [Pi.mulSingle_eq_of_ne hd, corootChar_one]), Pi.mulSingle_eq_same]

variable (hspan : P.corootSpan ℤ = ⊤)
include hspan

theorem projV_weight (t : b.support → Kˣ) (e : b.support) :
    projV P b K t (Multiplicative.ofAdd (Langlands.RootDatum.fundamentalWeightBasis P b hspan e)) =
      t e := by
  classical
  rw [projV_apply, MonoidHom.finsetProd_apply, Fintype.prod_eq_single e]
  · change t e ^ P.toLinearMap (Langlands.RootDatum.fundamentalWeightBasis P b hspan e)
      (P.coroot e) = t e
    simp [Langlands.RootDatum.fundamentalWeightBasis_pairing]
  · intro d hd
    change t d ^ P.toLinearMap (Langlands.RootDatum.fundamentalWeightBasis P b hspan e)
      (P.coroot d) = 1
    simp [Langlands.RootDatum.fundamentalWeightBasis_pairing, hd]

theorem projV_injective : Function.Injective (projV P b K) := by
  intro t t' h
  funext e
  rw [← projV_weight hspan t e, ← projV_weight hspan t' e, h]

theorem projV_surjective [Finite J] : Function.Surjective (projV P b K) := by
  intro χ
  exact ⟨_, (char_eq_prod_corootChar K hspan χ).symm⟩

end Coordinates

/-! ### Extensions in coroot coordinates -/

section Model

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {K : Type u} [Field K] {A : Type v} [CommGroup A]

/-- The projection of a twisted product in coroot coordinates to the torus. -/
def projT (f : TwistCocycle (b.support → Kˣ) A) :
    TwistProd f →* (Multiplicative X →* Kˣ) :=
  (projV P b K).comp TwistProd.sndHom

theorem projT_apply (f : TwistCocycle (b.support → Kˣ) A) (x : TwistProd f) :
    projT (P := P) f x = projV P b K x.snd := rfl

/-- The element `(a, (u^{y_d})_d)` of a twisted product: the coefficient `a` times the point
`y(u)` of the cocharacter `y = ∑ y_d α_d^∨`. -/
def pureElt (f : TwistCocycle (b.support → Kˣ) A) (a : A) (y : b.support → ℤ) (u : Kˣ) :
    TwistProd f :=
  ⟨a, fun d => u ^ y d⟩

theorem rootValue_projT_pureElt (f : TwistCocycle (b.support → Kˣ) A) (i : J) (a : A)
    (y : b.support → ℤ) (u : Kˣ) :
    rootValue P i (projT (P := P) f (pureElt f a y u)) =
      u ^ (∑ d : b.support, P.pairing i d * y d) := by
  rw [projT_apply, rootValue_projV, ← prod_zpow_eq_zpow_sum]
  refine Finset.prod_congr rfl fun d _ => ?_
  change (u ^ y d) ^ P.pairing i d = u ^ (P.pairing i d * y d)
  rw [← zpow_mul, mul_comm]

/-- A `TorusExt` from lifts of the simple coroots in a twisted product in coroot coordinates. -/
abbrev corootExt [Finite J] [DecidableEq J] (hspan : P.corootSpan ℤ = ⊤) (f : TwistCocycle (b.support → Kˣ) A)
    (lift : b.support → Kˣ → TwistProd f) (hlift : ∀ i u, (lift i u).snd = Pi.mulSingle i u)
    (cocycle : b.support → SteinbergCocycle K A)
    (lift_mul : ∀ i u v, lift i u * lift i v = TwistProd.incl (cocycle i u v) * lift i (u * v))
    (lift_comm : ∀ i z v, z * lift i v * z⁻¹ =
      (lift i (rootValue P (i : J) (projT (P := P) f z))⁻¹)⁻¹ *
        lift i (v * (rootValue P (i : J) (projT (P := P) f z))⁻¹)) :
    TorusExt.{u, v, max u v} b K A where
  H := TwistProd f
  incl := TwistProd.incl
  incl_injective := TwistProd.incl_injective
  incl_comm := TwistProd.incl_comm
  proj := projT (P := P) f
  proj_surjective := by
    intro χ
    obtain ⟨t, ht⟩ := projV_surjective (K := K) hspan χ
    exact ⟨⟨1, t⟩, ht⟩
  proj_eq_one_iff z := by
    constructor
    · intro h
      have h' : z.snd = 1 := projV_injective hspan (by rw [map_one]; exact h)
      exact ⟨z.fst, (TwistProd.eq_incl_of_snd_eq_one h').symm⟩
    · rintro ⟨a, rfl⟩
      rw [projT_apply, TwistProd.incl_snd, map_one]
  lift := lift
  proj_lift i u := by
    rw [projT_apply, hlift, projV_mulSingle]
  cocycle := cocycle
  lift_mul := lift_mul
  lift_comm := lift_comm

end Model

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
