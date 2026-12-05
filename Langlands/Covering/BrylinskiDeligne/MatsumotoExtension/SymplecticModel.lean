import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.BilinearModel

/-!
# The torus cover of a Steinberg cocycle in symplectic type

Let the Cartan matrix of the simple roots be the matrix `C_n` under a numbering
`e : Δ ≃ Fin n`, so that the simple roots `0, …, n-2` are short and `n-1` is long. With the
fundamental weights `ω_i` (the simple coroots span the cocharacter lattice), the weights
`e_i = ω_i - ω_{i-1}` satisfy `α_i = e_i - e_{i+1}` for short `i` and `α_{n-1} = 2 e_{n-1}`
(`root_eq_short`, `root_eq_long`). Evaluating a torus point at the `e_i` gives its
`ε`-coordinates (`epsHom`).

For a Steinberg cocycle `c`, the function `f(t, t') = ∏_i c(ε_i(t), ε_i(t'))`, the product of
the pullbacks of `c` along the `ε`-coordinates, is a two-cocycle of the torus (`epsCocycle`).
The extension used here is the twisted product `A ×_f T` (`epsExt`, via `corootExt`), with a
single coefficient in `A`. (It is the pushout, along the multiplication map `Aⁿ → A`, of the
fibred product over the torus of the `n` pulled-back rank-one extensions of `c`, whose kernel
is `Aⁿ`.) Matsumoto's construction for the symplectic group (§6, printed pp. 37–38) is instead
an ordered product over the simple roots in simple-coroot coordinates; the `ε`-coordinate
formula is the one used here. The lifts `h̃_i(u) = (c(u⁻¹, u)⁻¹, h_i(u))` of the short coroots
and `h̃_{n-1}(u) = (1, h_{n-1}(u))` of the long coroot have the Steinberg cocycles
`(u, v) ↦ c(u, v²)` and `c`. The operators `θ_j` (`TorusExt.reflAut`) leave the coefficient
unchanged and act on the second coordinate by the reflection `t ↦ h_j(α_j(t)⁻¹) t`
(`epsExt_reflAut`); in `ε`-coordinates these are signed permutations. The braid relations
(`epsExt_braid`) and the torus part of Matsumoto's Lemma 7.2(b) (printed p. 45),
`θ_σ(h̃_β(u)) = h̃_α(u)` when `σ β = α` for simple roots `α, β` (`epsExt_braidSection_lift`),
follow, and give the torus cover `epsCover`.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing Langlands.KTheory

universe u v

/-- An identity in a commutative group, checked additively. -/
macro "comm_group_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_div,
    ofMul_one]; abel))

theorem cartanC_apply {n : ℕ} (i j : Fin n) : CartanMatrix.C n i j =
    if i = j then 2 else if i.val + 1 = j.val then -1 else
      if j.val + 1 = i.val then (if i.val = n - 1 then -2 else -1) else 0 := rfl

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {K : Type u} [Field K] {A : Type v} [CommGroup A] [DecidableEq J]

section Weights

variable (hspan : P.corootSpan ℤ = ⊤) {n : ℕ} (e : b.support ≃ Fin n)

/-- The fundamental weight of the simple root numbered `i`. -/
def epsFund (i : Fin n) : X := Langlands.RootDatum.fundamentalWeightBasis P b hspan (e.symm i)

/-- The weight `e_i = ω_i - ω_{i-1}` of the symplectic numbering. -/
def epsWt (i : Fin n) : X :=
  epsFund hspan e i - if h : 0 < i.val then epsFund hspan e ⟨i.val - 1, by omega⟩ else 0

theorem epsWt_pairing (i : Fin n) (d : b.support) :
    P.toLinearMap (epsWt hspan e i) (P.coroot d) =
      (if (e d).val = i.val then 1 else 0) -
        (if 0 < i.val ∧ (e d).val + 1 = i.val then 1 else 0) := by
  unfold epsWt epsFund
  have k1 : d = e.symm i ↔ (e d).val = i.val := by rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases h0 : 0 < i.val
  · have k2 : d = e.symm ⟨i.val - 1, by omega⟩ ↔ (e d).val + 1 = i.val := by
      rw [Equiv.eq_symm_apply, Fin.ext_iff]
      constructor <;> intro h <;> simp only at h ⊢ <;> omega
    simp only [h0, ↓reduceDIte]
    rw [map_sub, LinearMap.sub_apply, Langlands.RootDatum.fundamentalWeightBasis_pairing,
      Langlands.RootDatum.fundamentalWeightBasis_pairing]
    by_cases h1 : (e d).val = i.val <;> by_cases h2 : (e d).val + 1 = i.val <;>
      simp only [k1, k2, h1, h2, true_and, ite_true, ite_false]
  · simp only [h0, ↓reduceDIte, sub_zero, false_and, ite_false]
    rw [Langlands.RootDatum.fundamentalWeightBasis_pairing]
    by_cases h1 : (e d).val = i.val <;> simp only [k1, h1, ite_true, ite_false]

variable (hC : ∀ i j : b.support, P.pairing (i : J) j = CartanMatrix.C n (e i) (e j))
include hC

theorem root_eq_short (j : b.support) (hk : (e j).val + 1 < n) :
    P.root j = epsWt hspan e (e j) - epsWt hspan e ⟨(e j).val + 1, hk⟩ := by
  apply (Langlands.RootDatum.fundamentalWeightBasis P b hspan).ext_elem
  intro d
  rw [Langlands.RootDatum.fundamentalWeightBasis_repr,
    Langlands.RootDatum.fundamentalWeightBasis_repr, root_coroot_eq_pairing, hC, map_sub,
    LinearMap.sub_apply, epsWt_pairing, epsWt_pairing, cartanC_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

theorem root_eq_long (j : b.support) (hk : (e j).val + 1 = n) :
    P.root j = (2 : ℤ) • epsWt hspan e (e j) := by
  apply (Langlands.RootDatum.fundamentalWeightBasis P b hspan).ext_elem
  intro d
  rw [Langlands.RootDatum.fundamentalWeightBasis_repr,
    Langlands.RootDatum.fundamentalWeightBasis_repr, root_coroot_eq_pairing, hC, map_zsmul,
    LinearMap.smul_apply, epsWt_pairing, cartanC_apply]
  simp only [Fin.ext_iff, smul_eq_mul]
  split_ifs <;> omega

end Weights

section Coordinates

variable (hspan : P.corootSpan ℤ = ⊤) {n : ℕ} (e : b.support ≃ Fin n)

/-- The `ε`-coordinates `ε_i(t) = t(e_i)` of a torus point in simple-coroot coordinates. -/
def epsHom : (b.support → Kˣ) →* (Fin n → Kˣ) where
  toFun t i := projV P b K t (Multiplicative.ofAdd (epsWt hspan e i))
  map_one' := by funext i; simp
  map_mul' t t' := by funext i; simp

omit [DecidableEq J] in
theorem epsHom_apply (t : b.support → Kˣ) (i : Fin n) :
    epsHom hspan e t i = projV P b K t (Multiplicative.ofAdd (epsWt hspan e i)) := rfl

theorem epsHom_mulSingle_apply (j : b.support) (w : Kˣ) (i : Fin n) :
    epsHom hspan e (Pi.mulSingle j w) i =
      w ^ ((if (e j).val = i.val then 1 else 0) -
        (if 0 < i.val ∧ (e j).val + 1 = i.val then 1 else 0) : ℤ) := by
  rw [epsHom_apply, projV_mulSingle]
  change w ^ P.toLinearMap (epsWt hspan e i) (P.coroot j) = _
  rw [epsWt_pairing]

theorem epsHom_mulSingle_short (j : b.support) (hk : (e j).val + 1 < n) (w : Kˣ) :
    epsHom hspan e (Pi.mulSingle j w) =
      Pi.mulSingle (e j) w * Pi.mulSingle (⟨(e j).val + 1, hk⟩ : Fin n) w⁻¹ := by
  funext i
  rw [epsHom_mulSingle_apply, Pi.mul_apply, Pi.mulSingle_apply, Pi.mulSingle_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem epsHom_mulSingle_long (j : b.support) (hk : (e j).val + 1 = n) (w : Kˣ) :
    epsHom hspan e (Pi.mulSingle j w) = Pi.mulSingle (e j) w := by
  funext i
  rw [epsHom_mulSingle_apply, Pi.mulSingle_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

variable (hC : ∀ i j : b.support, P.pairing (i : J) j = CartanMatrix.C n (e i) (e j))
include hC

theorem rootValue_projV_short (j : b.support) (hk : (e j).val + 1 < n) (t : b.support → Kˣ) :
    rootValue P (j : J) (projV P b K t) =
      epsHom hspan e t (e j) / epsHom hspan e t ⟨(e j).val + 1, hk⟩ := by
  rw [rootValue, root_eq_short hspan e hC j hk, ofAdd_sub, map_div]
  rfl

theorem rootValue_projV_long (j : b.support) (hk : (e j).val + 1 = n) (t : b.support → Kˣ) :
    rootValue P (j : J) (projV P b K t) = epsHom hspan e t (e j) ^ 2 := by
  rw [rootValue, root_eq_long hspan e hC j hk, ofAdd_zsmul, map_zpow, zpow_two, pow_two]
  rfl

end Coordinates

section Cocycle

variable (hspan : P.corootSpan ℤ = ⊤) {n : ℕ} (e : b.support ≃ Fin n)
  (c : SteinbergCocycle K A)

/-- The cocycle `f(t, t') = ∏_i c(ε_i(t), ε_i(t'))`. -/
def epsVal (t t' : b.support → Kˣ) : A :=
  ∏ i : Fin n, c (epsHom hspan e t i) (epsHom hspan e t' i)

/-- The cocycle of the `ε`-coordinate model. -/
def epsCocycle : TwistCocycle (b.support → Kˣ) A where
  toFun := epsVal hspan e c
  cocycle s t r := by
    simp only [epsVal, map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => c.cocycle _ _ _
  one_one := by simp [epsVal, c.one_one]

omit [DecidableEq J] in
theorem epsCocycle_apply (t t' : b.support → Kˣ) :
    (epsCocycle hspan e c).toFun t t' = epsVal hspan e c t t' := rfl

theorem epsVal_short_short (j : b.support) (hk : (e j).val + 1 < n) (w w' : Kˣ) :
    epsVal hspan e c (Pi.mulSingle j w) (Pi.mulSingle j w') = c w w' * c w⁻¹ w'⁻¹ := by
  have hne : (e j) ≠ ⟨(e j).val + 1, hk⟩ := fun h => by simp [Fin.ext_iff] at h
  rw [epsVal, epsHom_mulSingle_short hspan e j hk, epsHom_mulSingle_short hspan e j hk,
    Fintype.prod_eq_mul (e j) ⟨(e j).val + 1, hk⟩ hne (fun i hi => by
      simp [Pi.mulSingle_eq_of_ne hi.1, Pi.mulSingle_eq_of_ne hi.2, c.one_one])]
  simp [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hne.symm]

theorem epsVal_long_long (j : b.support) (hk : (e j).val + 1 = n) (w w' : Kˣ) :
    epsVal hspan e c (Pi.mulSingle j w) (Pi.mulSingle j w') = c w w' := by
  rw [epsVal, epsHom_mulSingle_long hspan e j hk, epsHom_mulSingle_long hspan e j hk,
    Fintype.prod_eq_single (e j) (fun i hi => by
      simp [Pi.mulSingle_eq_of_ne hi, c.one_one])]
  simp

theorem epsVal_short_left (j : b.support) (hk : (e j).val + 1 < n) (w : Kˣ)
    (t : b.support → Kˣ) :
    epsVal hspan e c (Pi.mulSingle j w) t =
      c w (epsHom hspan e t (e j)) * c w⁻¹ (epsHom hspan e t ⟨(e j).val + 1, hk⟩) := by
  have hne : (e j) ≠ ⟨(e j).val + 1, hk⟩ := fun h => by simp [Fin.ext_iff] at h
  rw [epsVal, epsHom_mulSingle_short hspan e j hk,
    Fintype.prod_eq_mul (e j) ⟨(e j).val + 1, hk⟩ hne (fun i hi => by
      simp [Pi.mulSingle_eq_of_ne hi.1, Pi.mulSingle_eq_of_ne hi.2])]
  simp [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hne.symm]

theorem epsVal_short_right (j : b.support) (hk : (e j).val + 1 < n) (w : Kˣ)
    (t : b.support → Kˣ) :
    epsVal hspan e c t (Pi.mulSingle j w) =
      c (epsHom hspan e t (e j)) w * c (epsHom hspan e t ⟨(e j).val + 1, hk⟩) w⁻¹ := by
  have hne : (e j) ≠ ⟨(e j).val + 1, hk⟩ := fun h => by simp [Fin.ext_iff] at h
  rw [epsVal, epsHom_mulSingle_short hspan e j hk,
    Fintype.prod_eq_mul (e j) ⟨(e j).val + 1, hk⟩ hne (fun i hi => by
      simp [Pi.mulSingle_eq_of_ne hi.1, Pi.mulSingle_eq_of_ne hi.2])]
  simp [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hne.symm]

theorem epsVal_long_left (j : b.support) (hk : (e j).val + 1 = n) (w : Kˣ)
    (t : b.support → Kˣ) :
    epsVal hspan e c (Pi.mulSingle j w) t = c w (epsHom hspan e t (e j)) := by
  rw [epsVal, epsHom_mulSingle_long hspan e j hk,
    Fintype.prod_eq_single (e j) (fun i hi => by simp [Pi.mulSingle_eq_of_ne hi])]
  simp

theorem epsVal_long_right (j : b.support) (hk : (e j).val + 1 = n) (w : Kˣ)
    (t : b.support → Kˣ) :
    epsVal hspan e c t (Pi.mulSingle j w) = c (epsHom hspan e t (e j)) w := by
  rw [epsVal, epsHom_mulSingle_long hspan e j hk,
    Fintype.prod_eq_single (e j) (fun i hi => by simp [Pi.mulSingle_eq_of_ne hi])]
  simp

end Cocycle

/-! ### Identities of Steinberg cocycles -/

section Identities

variable (c : SteinbergCocycle K A)

/-- `c(u⁻¹, v⁻¹) c((uv)⁻¹, uv) c(v, u) = c(u⁻¹, u) c(v⁻¹, v)`, from two instances of the
cocycle identity. -/
theorem cocycle_inv_inv_mul (u v : Kˣ) :
    c u⁻¹ v⁻¹ * c (u * v)⁻¹ (u * v) * c v u = c u⁻¹ u * c v⁻¹ v := by
  have h1 := c.cocycle u⁻¹ v⁻¹ (u * v)
  have h2 := c.cocycle v⁻¹ v u
  rw [← mul_inv, show v⁻¹ * (u * v) = u by rw [mul_comm u v, inv_mul_cancel_left]] at h1
  rw [inv_mul_cancel, c.one_left, mul_one, mul_comm v u] at h2
  rw [h1, mul_assoc, ← h2]

end Identities

/-! ### Weyl permutations preserve the pairings -/

section Parity

omit [DecidableEq J] in
theorem pairing_weylPerm {σ : Equiv.Perm J} (hσ : σ ∈ weylPerms b) (i j : J) :
    P.pairing (σ i) (σ j) = P.pairing i j := by
  induction hσ using Subgroup.closure_induction generalizing i j with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simp only [simplePerm]
    rw [← pairing_reflectionPerm, reflectionPerm_self]
  | one => rfl
  | mul x y _ _ hx hy => rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    rw [← hx]
    simp

omit [DecidableEq J] in
/-- If a root has even pairings with the simple coroots, it has even pairings with all
coroots. -/
theorem even_pairing_of_simple (hspan : P.corootSpan ℤ = ⊤) {β : J}
    (h : ∀ d : b.support, Even (P.pairing β d)) (γ : J) : Even (P.pairing β γ) := by
  rw [← root_coroot_eq_pairing,
    ← (Langlands.RootDatum.simpleCorootBasis P b hspan).sum_repr (P.coroot γ), map_sum]
  refine Finset.even_sum _ fun d _ => ?_
  rw [map_zsmul, Langlands.RootDatum.simpleCorootBasis_apply, root_coroot_eq_pairing, smul_eq_mul]
  exact (h d).mul_left _

end Parity

/-! ### The model -/

section Model

variable [Finite J] (hspan : P.corootSpan ℤ = ⊤) {n : ℕ} (e : b.support ≃ Fin n)
  (hC : ∀ i j : b.support, P.pairing (i : J) j = CartanMatrix.C n (e i) (e j))
  (c : SteinbergCocycle K A)

/-- The coefficient of the lift of a simple coroot: `c(u⁻¹, u)⁻¹` for the short roots and `1`
for the long root. -/
def epsGauge (j : b.support) (u : Kˣ) : A := if (e j).val + 1 < n then (c u⁻¹ u)⁻¹ else 1

/-- The lift `h̃_j(u)` of a simple coroot element. -/
def epsLift (j : b.support) (u : Kˣ) : TwistProd (epsCocycle hspan e c) :=
  ⟨epsGauge e c j u, Pi.mulSingle j u⟩

/-- The Steinberg cocycle of the lifts of `h_j`: `c(u, v²)` for short roots, `c` for the long
root. -/
def epsLiftCocycle (j : b.support) : SteinbergCocycle K A :=
  if (e j).val + 1 < n then symbolPowCocycle c.squareSymbol 1 else c

omit [Finite J] in
theorem div_swap_eq_squareSymbol (a a' : Kˣ) : c a a' / c a' a = c.squareSymbol a a' := by
  rw [SteinbergCocycle.squareSymbol_apply, c.square_right_eq_div]

omit [Finite J] in
theorem epsLift_mul (j : b.support) (u v : Kˣ) :
    epsLift hspan e c j u * epsLift hspan e c j v =
      TwistProd.incl (epsLiftCocycle e c j u v) * epsLift hspan e c j (u * v) := by
  rw [TwistProd.incl_mul]
  refine TwistProd.ext ?_ ?_
  · simp only [epsLift, TwistProd.mul_fst, epsCocycle_apply, epsGauge, epsLiftCocycle]
    by_cases hk : (e j).val + 1 < n
    · simp only [hk, ite_true, symbolPowCocycle_apply, zpow_one]
      rw [epsVal_short_short hspan e c j hk, ← div_swap_eq_squareSymbol]
      have h := cocycle_inv_inv_mul c u v
      have hx : c u⁻¹ v⁻¹ = c u⁻¹ u * c v⁻¹ v * (c (u * v)⁻¹ (u * v) * c v u)⁻¹ := by
        rw [← h]; comm_group_eq
      rw [hx]
      comm_group_eq
    · simp only [hk, ite_false, mul_one, one_mul]
      rw [epsVal_long_long hspan e c j (by omega)]
  · simp [epsLift, Pi.mulSingle_mul]

include hC in
omit [Finite J] in
theorem epsLift_comm (j : b.support) (z : TwistProd (epsCocycle hspan e c)) (v : Kˣ) :
    z * epsLift hspan e c j v * z⁻¹ =
      (epsLift hspan e c j (rootValue P (j : J) (projT (P := P) _ z))⁻¹)⁻¹ *
        epsLift hspan e c j (v * (rootValue P (j : J) (projT (P := P) _ z))⁻¹) := by
  rw [inv_lift_mul_lift (epsLiftCocycle e c j) TwistProd.incl TwistProd.incl_comm
    (epsLift hspan e c j) (epsLift_mul hspan e c j), TwistProd.mul_mul_inv, ← map_inv]
  congr 2
  rw [projT_apply]
  simp only [epsLift, epsCocycle_apply, epsLiftCocycle]
  by_cases hk : (e j).val + 1 < n
  · rw [epsVal_short_right hspan e c j hk, epsVal_short_left hspan e c j hk,
      rootValue_projV_short hspan e hC j hk]
    simp only [hk, ite_true, symbolPowCocycle_apply, zpow_one]
    set x := epsHom hspan e z.snd (e j)
    set x' := epsHom hspan e z.snd ⟨(e j).val + 1, hk⟩
    rw [show c x v * c x' v⁻¹ / (c v x * c v⁻¹ x') = (c x v / c v x) * (c x' v⁻¹ / c v⁻¹ x') by
        comm_group_eq, div_swap_eq_squareSymbol, div_swap_eq_squareSymbol, symbol_inv_left,
      inv_inv, div_eq_mul_inv, c.squareSymbol.map_mul_left, symbol_inv_left, symbol_inv_right]
  · have hk' : (e j).val + 1 = n := by omega
    rw [epsVal_long_right hspan e c j hk', epsVal_long_left hspan e c j hk',
      rootValue_projV_long hspan e hC j hk']
    simp only [hk, ite_false]
    set x := epsHom hspan e z.snd (e j)
    rw [c.inv_inv (x ^ 2)⁻¹ v, inv_inv, c.square_left_eq_square_right,
      ← SteinbergCocycle.squareSymbol_apply, symbol_inv_right, inv_inv, div_swap_eq_squareSymbol]

/-- The `ε`-coordinate torus extension of a Steinberg cocycle in type `C`. -/
abbrev epsExt : TorusExt.{u, v, max u v} b K A :=
  corootExt hspan (epsCocycle hspan e c) (epsLift hspan e c) (fun _ _ => rfl)
    (epsLiftCocycle e c) (epsLift_mul hspan e c) (epsLift_comm hspan e hC c)

theorem epsExt_cocycle (j : b.support) :
    (epsExt hspan e hC c).cocycle j = epsLiftCocycle e c j := rfl

/-- The operators `θ_j` act on the second coordinate only. -/
theorem epsExt_reflAut (j : b.support) (a : A) (t : b.support → Kˣ) :
    (epsExt hspan e hC c).reflAut j (⟨a, t⟩ : TwistProd (epsCocycle hspan e c)) =
      ⟨a, Pi.mulSingle j (rootValue P (j : J) (projV P b K t))⁻¹ * t⟩ := by
  change epsLift hspan e c j (rootValue P (j : J) (projV P b K t))⁻¹ * ⟨a, t⟩ = _
  refine TwistProd.ext ?_ rfl
  simp only [TwistProd.mul_fst, epsLift, epsGauge, epsCocycle_apply]
  by_cases hk : (e j).val + 1 < n
  · simp only [hk, ite_true]
    rw [epsVal_short_left hspan e c j hk, rootValue_projV_short hspan e hC j hk]
    set x := epsHom hspan e t (e j)
    set x' := epsHom hspan e t ⟨(e j).val + 1, hk⟩
    have h := c.cocycle (x / x')⁻¹⁻¹ (x / x')⁻¹ x
    rw [inv_mul_cancel, c.one_left, mul_one,
      show (x / x')⁻¹ * x = x' by rw [inv_div, div_mul_cancel]] at h
    rw [h]
    comm_group_eq
  · have hk' : (e j).val + 1 = n := by omega
    simp only [hk, ite_false, one_mul]
    rw [epsVal_long_left hspan e c j hk', rootValue_projV_long hspan e hC j hk',
      cocycle_inv_sq_self c, mul_one]

theorem epsExt_reflAut_fst (j : b.support) (z : TwistProd (epsCocycle hspan e c)) :
    ((epsExt hspan e hC c).reflAut j z).fst = z.fst := by
  obtain ⟨a, t⟩ := z
  rw [epsExt_reflAut]

theorem epsExt_wordAut_fst (l : List b.support) (z : TwistProd (epsCocycle hspan e c)) :
    ((epsExt hspan e hC c).wordAut l z).fst = z.fst := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [TorusExt.wordAut_cons, epsExt_reflAut_fst, ih]

/-- The operators `θ_j` on the elements `(a, y(u))`. -/
theorem epsExt_reflAut_elt (j : b.support) (a : A) (y : b.support → ℤ) (u : Kˣ) :
    (epsExt hspan e hC c).reflAut j (pureElt (epsCocycle hspan e c) a y u) =
      pureElt (epsCocycle hspan e c) a
        (y - (∑ d : b.support, P.pairing (j : J) d * y d) • Pi.single j 1) u := by
  have hm : rootValue P (j : J) (projV P b K fun d => u ^ y d) =
      u ^ (∑ d : b.support, P.pairing (j : J) d * y d) :=
    rootValue_projT_pureElt (epsCocycle hspan e c) j a y u
  change (epsExt hspan e hC c).reflAut j (⟨a, fun d => u ^ y d⟩ : TwistProd _) = _
  rw [epsExt_reflAut, hm]
  exact TwistProd.ext rfl (mulSingle_zpow_mul j u _ y)

/-! ### The braid relations and the torus part of Lemma 7.2(b) -/

theorem eps_step_fst (a' c' : b.support) (g : A) (y0 : b.support → ℤ) (x z : ℤ) (u : Kˣ) :
    (epsExt hspan e hC c).reflAut a'
        (pureElt (epsCocycle hspan e c) g (y0 + x • Pi.single a' 1 + z • Pi.single c' 1) u) =
      pureElt (epsCocycle hspan e c) g (y0 + (x - (∑ d : b.support, P.pairing (a' : J) d * y0 d +
          x * 2 + z * P.pairing (a' : J) c')) • Pi.single a' 1 + z • Pi.single c' 1) u := by
  rw [epsExt_reflAut_elt]
  simp only [sum_mul_comb, pairing_same]
  rw [vec_sub_fst]

theorem eps_step_snd (a' c' : b.support) (g : A) (y0 : b.support → ℤ) (x z : ℤ) (u : Kˣ) :
    (epsExt hspan e hC c).reflAut c'
        (pureElt (epsCocycle hspan e c) g (y0 + x • Pi.single a' 1 + z • Pi.single c' 1) u) =
      pureElt (epsCocycle hspan e c) g (y0 + x • Pi.single a' 1 + (z - (∑ d : b.support,
          P.pairing (c' : J) d * y0 d + x * P.pairing (c' : J) a' + z * 2)) • Pi.single c' 1) u := by
  rw [epsExt_reflAut_elt]
  simp only [sum_mul_comb, pairing_same]
  rw [vec_sub_snd]

omit [Finite J] in
theorem pureElt_congr {f : TwistCocycle (b.support → Kˣ) A} (g : A) (y0 : b.support → ℤ)
    (a' c' : b.support) (u : Kˣ) {x x' z z' : ℤ} (hx : x = x') (hz : z = z') :
    pureElt f g (y0 + x • Pi.single a' 1 + z • Pi.single c' 1) u =
      pureElt f g (y0 + x' • Pi.single a' 1 + z' • Pi.single c' 1) u := by
  rw [hx, hz]

theorem epsExt_lift_eq (a' c' γ : b.support) (u : Kˣ) :
    (epsExt hspan e hC c).lift γ u = pureElt (epsCocycle hspan e c) (epsGauge e c γ u)
      (Pi.single γ 1 + (0 : ℤ) • Pi.single a' 1 + (0 : ℤ) • Pi.single c' 1) u := by
  refine TwistProd.ext rfl ?_
  funext d
  change (Pi.mulSingle γ u : b.support → Kˣ) d = u ^ ((Pi.single γ 1 + (0 : ℤ) • Pi.single a' 1 +
    (0 : ℤ) • Pi.single c' 1 : b.support → ℤ) d)
  by_cases h : d = γ
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h]

/-- **The braid relations** for the operators `θ_j` on the `ε`-coordinate extension. -/
theorem epsExt_braid [P.IsReduced] :
    SatisfiesBraidRelations (wsimple b) (epsExt hspan e hC c).reflAut := by
  have := ChevalleyData.isTorsionFree_weight P
  apply TorusExt.satisfiesBraidRelations_of_lift _ hspan
  intro a' c' hac γ u
  rw [epsExt_lift_eq hspan e hC c a' c' γ u]
  rcases simple_pairing_cases b hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show braidLen b a' c' = 2 by simp [braidLen, hac, h1, h2], alternatingWord_two,
      alternatingWord_two]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [eps_step_fst hspan e hC c] | rw [eps_step_snd hspan e hC c])
    apply pureElt_congr <;> simp only [h1, h2] <;> ring
  · rw [show braidLen b a' c' = 3 by simp [braidLen, hac, h1, h2], alternatingWord_three,
      alternatingWord_three]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [eps_step_fst hspan e hC c] | rw [eps_step_snd hspan e hC c])
    apply pureElt_congr <;> simp only [h1, h2] <;> ring
  · rw [show braidLen b a' c' = 4 by simp [braidLen, hac, h1, h2], alternatingWord_four,
      alternatingWord_four]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [eps_step_fst hspan e hC c] | rw [eps_step_snd hspan e hC c])
    apply pureElt_congr <;> simp only [h1, h2] <;> ring
  · rw [show braidLen b a' c' = 4 by simp [braidLen, hac, h1, h2], alternatingWord_four,
      alternatingWord_four]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [eps_step_fst hspan e hC c] | rw [eps_step_snd hspan e hC c])
    apply pureElt_congr <;> simp only [h1, h2] <;> ring
  · rw [show braidLen b a' c' = 6 by simp [braidLen, hac, h1, h2], alternatingWord_six,
      alternatingWord_six]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [eps_step_fst hspan e hC c] | rw [eps_step_snd hspan e hC c])
    apply pureElt_congr <;> simp only [h1, h2] <;> ring
  · rw [show braidLen b a' c' = 6 by simp [braidLen, hac, h1, h2], alternatingWord_six,
      alternatingWord_six]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [eps_step_fst hspan e hC c] | rw [eps_step_snd hspan e hC c])
    apply pureElt_congr <;> simp only [h1, h2] <;> ring

include hC in
omit [Finite J] [DecidableEq J] in
theorem cartanC_short_odd (j : b.support) (hk : (e j).val + 1 < n) :
    ∃ d : b.support, Odd (P.pairing (j : J) d) := by
  refine ⟨e.symm ⟨(e j).val + 1, hk⟩, ?_⟩
  rw [hC, Equiv.apply_symm_apply, cartanC_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | decide

include hC in
omit [Finite J] [DecidableEq J] in
theorem cartanC_long_even (j : b.support) (hk : (e j).val + 1 = n) (d : b.support) :
    Even (P.pairing (j : J) d) := by
  rw [hC, cartanC_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | decide

include hspan hC in
omit [Finite J] [DecidableEq J] in
/-- In type `C`, a Weyl element carrying the long simple root to a simple root fixes it. -/
theorem eq_of_weylPerm_long [P.IsReduced] (σ : weylPerms b) {i j : b.support}
    (h : (σ : Equiv.Perm J) (j : J) = i) (hk : (e j).val + 1 = n) : i = j := by
  have hev : ∀ δ : J, Even (P.pairing (i : J) δ) := by
    intro δ
    have h1 := pairing_weylPerm σ.2 (j : J) (((σ : Equiv.Perm J))⁻¹ δ)
    rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    rw [h1]
    exact even_pairing_of_simple hspan (cartanC_long_even e hC j hk) _
  by_cases hi : (e i).val + 1 < n
  · obtain ⟨d, hd⟩ := cartanC_short_odd e hC i hi
    exact absurd (hev d) (Int.not_even_iff_odd.mpr hd)
  · apply e.injective
    apply Fin.ext
    omega

/-- **The torus part of Matsumoto's Lemma 7.2(b)** on the `ε`-coordinate extension:
`θ_σ(h̃_j(u)) = h̃_i(u)` whenever `σ j = i`. -/
theorem epsExt_braidSection_lift [P.IsReduced] (σ : weylPerms b) (i j : b.support)
    (h : (σ : Equiv.Perm J) (j : J) = i) (u : Kˣ) :
    braidSection b (epsExt hspan e hC c).reflAut σ ((epsExt hspan e hC c).lift j u) =
      (epsExt hspan e hC c).lift i u := by
  by_cases hk : (e j).val + 1 < n
  · exact TorusExt.braidSection_lift_of_odd _ (epsExt_braid hspan e hC c) σ h
      (cartanC_short_odd e hC j hk) u
  · have hk' : (e j).val + 1 = n := by omega
    obtain rfl := eq_of_weylPerm_long hspan e hC σ h hk'
    rw [TorusExt.braidSection_eq_wordAut]
    refine TwistProd.ext ?_ ?_
    · exact epsExt_wordAut_fst hspan e hC c _ _
    · apply projV_injective (K := K) hspan
      have hp := TorusExt.proj_wordAut_lift (epsExt hspan e hC c) (reducedWord b σ) i u
      rw [wordPerm_reducedWord, h] at hp
      exact hp.trans ((epsExt hspan e hC c).proj_lift i u).symm

/-- The `ε`-coordinate torus cover of a Steinberg cocycle in type `C`. -/
def epsCover [P.IsReduced] : TorusCover.{u, v, max u v} b K A :=
  TorusExt.toTorusCover (epsExt hspan e hC c) (epsExt_braid hspan e hC c)
    (epsExt_braidSection_lift hspan e hC c)

theorem epsCover_cocycle_long [P.IsReduced] (j : b.support) (hk : (e j).val + 1 = n) :
    (epsCover hspan e hC c).cocycle j = c := by
  change epsLiftCocycle e c j = c
  simp only [epsLiftCocycle, show ¬ (e j).val + 1 < n by omega, ite_false]

end Model

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
