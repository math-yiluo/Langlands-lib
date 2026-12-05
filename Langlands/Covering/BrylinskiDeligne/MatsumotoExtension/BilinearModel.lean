import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CorootModel
import Langlands.KTheory.MilnorK2Laws

/-!
# The bilinear torus cover of a Steinberg symbol

Let `s` be a Steinberg symbol with values in `A`, let `Q` be a symmetrizer of the Cartan
matrix (`Q_a ⟨α_a, α_d^∨⟩ = Q_d ⟨α_d, α_a^∨⟩`) and let `D` be an integral matrix with
`D_{da} + D_{ad} = Q_a ⟨α_a, α_d^∨⟩`, a bisector of the Weyl-invariant form with values
`2 Q_a` on the simple coroots. On the torus, in simple-coroot coordinates, the function

  `f(t, t') = ∏_{d,e} s(t_d, t'_e)^{D_{de}}`

is bimultiplicative, hence a two-cocycle; the twisted product `A ×_f (Δ → Kˣ)` is a central
extension of the torus. The lifts `h̃_a(u) = (s(u, -1)^{Q_a}, h_a(u))` satisfy
`h̃_a(u) h̃_a(v) = s(u, v)^{Q_a} h̃_a(uv)`, so that the twisted product is a `TorusExt` whose
Steinberg cocycles are `s^{Q_a}` (`bilinExt`). Conjugation by `z` multiplies `h̃_a(v)` by
`s(α_a(z̄), v)^{Q_a}` (`bilinLift_comm`); on a single coroot line, where `α_a(h_a(u)) = u²`,
the commutator of `h̃_a(u)` and `h̃_a(v)` is therefore `s(u, v)^{2 Q_a}`.

This is the construction of Matsumoto, §6 (printed pp. 37–38), with a total order on the simple
roots, extended by the symmetrizer `Q` to root systems with two root lengths. The braid
relations of the operators `θ_a` (`TorusExt.reflAut`) are checked on the lifts: each operator
`θ_a` sends `(s(u,-1)^ε, y(u))` to `(s(u,-1)^{ε - m(Q_a + ∑_e D_{ae} y_e)}, (y - m α_a^∨)(u))`
with `m = ⟨α_a, y⟩`, so that the two alternating words of a pair of simple roots act through
integer polynomial maps, which agree in each of the six ordered pairs of Cartan entries
`(⟨α_a, α_c^∨⟩, ⟨α_c, α_a^∨⟩)` of two distinct simple roots (`bilinExt_braid`). Given these
braid relations, the torus part of Matsumoto's Lemma 7.2(b) (printed p. 45),
`θ_σ(h̃_β(u)) = h̃_α(u)` when `σ β = α` for simple roots `α, β`, follows when every simple root
has an odd pairing with some simple coroot (`bilinCover`, by
`TorusExt.braidSection_lift_of_odd`).
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing Langlands.KTheory

universe u v

section Symbol

variable {K : Type u} [Field K] {A : Type v} [CommGroup A] (s : SteinbergSymbol K A)

/-- The symbol as a homomorphism in its first argument. -/
def symbolLeft (v : Kˣ) : Kˣ →* A := MonoidHom.mk' (fun u => s u v) fun u u' => s.map_mul_left u u' v

/-- The symbol as a homomorphism in its second argument. -/
def symbolRight (u : Kˣ) : Kˣ →* A := MonoidHom.mk' (fun v => s u v) fun v v' => s.map_mul_right u v v'

theorem symbol_one_left (v : Kˣ) : s 1 v = 1 := (symbolLeft s v).map_one

theorem symbol_one_right (u : Kˣ) : s u 1 = 1 := (symbolRight s u).map_one

theorem symbol_zpow_left (u v : Kˣ) (n : ℤ) : s (u ^ n) v = s u v ^ n :=
  map_zpow (symbolLeft s v) u n

theorem symbol_zpow_right (u v : Kˣ) (n : ℤ) : s u (v ^ n) = s u v ^ n :=
  map_zpow (symbolRight s u) v n

theorem symbol_inv_left (u v : Kˣ) : s u⁻¹ v = (s u v)⁻¹ := map_inv (symbolLeft s v) u

theorem symbol_inv_right (u v : Kˣ) : s u v⁻¹ = (s u v)⁻¹ := map_inv (symbolRight s u) v

theorem symbol_self (u : Kˣ) : s u u = s u (-1) := by
  have h := s.map_mul_right u (-1) (-u)
  rw [neg_one_mul, neg_neg, SteinbergSymbol.neg_self, mul_one] at h
  exact h

theorem symbol_neg_one_zpow_two (u : Kˣ) (n : ℤ) : s u (-1) ^ (2 * n) = 1 := by
  rw [zpow_mul, zpow_two, ← s.map_mul_right, neg_one_mul, neg_neg, symbol_one_right, one_zpow]

theorem symbol_pow_pow (u : Kˣ) (p q : ℤ) : s (u ^ p) (u ^ q) = s u (-1) ^ (p * q) := by
  rw [symbol_zpow_left, symbol_zpow_right, symbol_self, ← zpow_mul, mul_comm q p]

/-- The Steinberg cocycle `s^n` of a power of a Steinberg symbol. -/
def symbolPowCocycle (n : ℤ) : SteinbergCocycle K A where
  toFun u v := s u v ^ n
  cocycle a c d := by
    show s a c ^ n * s (a * c) d ^ n = s a (c * d) ^ n * s c d ^ n
    rw [s.map_mul_left, s.map_mul_right, mul_zpow, mul_zpow]
    exact (mul_assoc _ _ _).symm
  one_one := by rw [symbol_one_left, one_zpow]
  inv_inv a c := by rw [symbol_inv_left, symbol_inv_right, inv_inv]
  one_sub_mul a c ha := by
    show s a c ^ n = s a (oneSubUnit a ha * c) ^ n
    rw [s.map_mul_right, s.steinberg a (oneSubUnit a ha) (by rw [coe_oneSubUnit]; ring), one_mul]

@[simp] theorem symbolPowCocycle_apply (n : ℤ) (u v : Kˣ) :
    symbolPowCocycle s n u v = s u v ^ n := rfl

end Symbol

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {K : Type u} [Field K] {A : Type v} [CommGroup A]

section Cocycle

variable (s : SteinbergSymbol K A) (D : b.support → b.support → ℤ)

/-- The bimultiplicative function `f(t, t') = ∏_{d,e} s(t_d, t'_e)^{D_{de}}`. -/
def bilinVal (t t' : b.support → Kˣ) : A :=
  ∏ d : b.support, ∏ e : b.support, s (t d) (t' e) ^ D d e

theorem bilinVal_mul_left (t t' r : b.support → Kˣ) :
    bilinVal s D (t * t') r = bilinVal s D t r * bilinVal s D t' r := by
  simp only [bilinVal, ← Finset.prod_mul_distrib, Pi.mul_apply, s.map_mul_left, mul_zpow]

theorem bilinVal_mul_right (t r r' : b.support → Kˣ) :
    bilinVal s D t (r * r') = bilinVal s D t r * bilinVal s D t r' := by
  simp only [bilinVal, ← Finset.prod_mul_distrib, Pi.mul_apply, s.map_mul_right, mul_zpow]

/-- The bilinear cocycle on the torus in simple-coroot coordinates. -/
def bilinCocycle : TwistCocycle (b.support → Kˣ) A :=
  TwistCocycle.ofBimul (bilinVal s D) (bilinVal_mul_left s D) (bilinVal_mul_right s D)

theorem bilinCocycle_apply (t t' : b.support → Kˣ) :
    (bilinCocycle s D).toFun t t' = bilinVal s D t t' := rfl

variable [DecidableEq J]

theorem bilinVal_mulSingle_left (a : b.support) (w : Kˣ) (t : b.support → Kˣ) :
    bilinVal s D (Pi.mulSingle a w) t = ∏ e : b.support, s w (t e) ^ D a e := by
  rw [bilinVal, Fintype.prod_eq_single a (fun d hd => by
    simp only [Pi.mulSingle_eq_of_ne hd, symbol_one_left, one_zpow, Finset.prod_const_one]),
    Pi.mulSingle_eq_same]

theorem bilinVal_mulSingle_right (a : b.support) (w : Kˣ) (t : b.support → Kˣ) :
    bilinVal s D t (Pi.mulSingle a w) = ∏ d : b.support, s (t d) w ^ D d a := by
  rw [bilinVal]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Fintype.prod_eq_single a (fun e he => by
    rw [Pi.mulSingle_eq_of_ne he, symbol_one_right, one_zpow]), Pi.mulSingle_eq_same]

end Cocycle

section Ext

variable [Finite J] [DecidableEq J] (hspan : P.corootSpan ℤ = ⊤) (s : SteinbergSymbol K A)
  (Q : b.support → ℤ) (D : b.support → b.support → ℤ)
  (hD : ∀ a d : b.support, D d a + D a d = Q a * P.pairing a d)

/-- The lift `h̃_a(u) = (s(u, -1)^{Q_a}, h_a(u))`. -/
def bilinLift (a : b.support) (u : Kˣ) : TwistProd (bilinCocycle (P := P) s D) :=
  ⟨s u (-1) ^ Q a, Pi.mulSingle a u⟩

omit [Finite J] [DecidableEq J] in
include hD in
theorem diag_eq (a : b.support) : D a a = Q a := by
  have h := hD a a
  rw [pairing_same] at h
  linarith

omit [Finite J] in
include hD in
theorem bilinLift_mul (a : b.support) (u v : Kˣ) :
    bilinLift (P := P) s Q D a u * bilinLift s Q D a v =
      TwistProd.incl (symbolPowCocycle s (Q a) u v) * bilinLift s Q D a (u * v) := by
  rw [TwistProd.incl_mul]
  ext
  · simp only [bilinLift, TwistProd.mul_fst, bilinCocycle_apply, bilinVal_mulSingle_left,
      symbolPowCocycle_apply]
    rw [Fintype.prod_eq_single a (fun e he => by
      rw [Pi.mulSingle_eq_of_ne he, symbol_one_right, one_zpow]), Pi.mulSingle_eq_same,
      diag_eq Q D hD, s.map_mul_left, mul_zpow]
    simp only [mul_comm]
  · simp [bilinLift, Pi.mulSingle_mul]

/-- In any group with a central inclusion and lifts with a cocycle,
`h̃(w)⁻¹ h̃(v w) = c(w, v)⁻¹ h̃(v)`. -/
theorem inv_lift_mul_lift {H : Type*} [Group H] (c : SteinbergCocycle K A) (incl : A →* H)
    (hcomm : ∀ a z, incl a * z = z * incl a) (L : Kˣ → H)
    (hL : ∀ u v, L u * L v = incl (c u v) * L (u * v)) (w v : Kˣ) :
    (L w)⁻¹ * L (v * w) = (incl (c w v))⁻¹ * L v := by
  have h' : L (w * v) = (incl (c w v))⁻¹ * (L w * L v) := by rw [hL, inv_mul_cancel_left]
  rw [mul_comm v w, h', ← map_inv, ← mul_assoc, ← hcomm, mul_assoc, inv_mul_cancel_left]

omit [Finite J] in
include hD in
theorem bilinLift_comm (a : b.support) (z : TwistProd (bilinCocycle (P := P) s D)) (v : Kˣ) :
    z * bilinLift s Q D a v * z⁻¹ =
      (bilinLift s Q D a (rootValue P (a : J) (projT (P := P) _ z))⁻¹)⁻¹ *
        bilinLift s Q D a (v * (rootValue P (a : J) (projT (P := P) _ z))⁻¹) := by
  set m := rootValue P (a : J) (projT (P := P) (bilinCocycle (P := P) s D) z) with hm_def
  have hm : m = ∏ d : b.support, z.snd d ^ P.pairing (a : J) d := rootValue_projV _ _
  have hsm : s m v = ∏ d : b.support, s (z.snd d) v ^ P.pairing (a : J) d := by
    rw [hm]
    change symbolLeft s v (∏ d : b.support, _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun d _ => symbol_zpow_left s _ _ _
  rw [inv_lift_mul_lift (symbolPowCocycle s (Q a)) TwistProd.incl TwistProd.incl_comm
    (bilinLift s Q D a) (bilinLift_mul s Q D hD a), TwistProd.mul_mul_inv, ← map_inv]
  congr 2
  simp only [bilinCocycle_apply, bilinLift, bilinVal_mulSingle_right, bilinVal_mulSingle_left,
    symbolPowCocycle_apply]
  rw [symbol_inv_left, inv_zpow, inv_inv, hsm, ← Finset.prod_zpow, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [SteinbergSymbol.swap s (z.snd d) v, inv_zpow, inv_inv, ← zpow_add, ← zpow_mul, hD,
    mul_comm (Q a)]

/-- The bilinear torus extension of a Steinberg symbol. -/
abbrev bilinExt : TorusExt.{u, v, max u v} b K A :=
  corootExt hspan (bilinCocycle (P := P) s D) (bilinLift s Q D) (fun _ _ => rfl)
    (fun a => symbolPowCocycle s (Q a)) (bilinLift_mul s Q D hD) (bilinLift_comm s Q D hD)

theorem bilinExt_cocycle (a : b.support) :
    (bilinExt hspan s Q D hD).cocycle a = symbolPowCocycle s (Q a) := rfl

/-- The element `(s(u,-1)^ε, y(u))`. -/
def bilinElt (ε : ℤ) (y : b.support → ℤ) (u : Kˣ) : TwistProd (bilinCocycle (P := P) s D) :=
  pureElt (bilinCocycle (P := P) s D) (s u (-1) ^ ε) y u

omit [Finite J] in
theorem mulSingle_zpow_mul (a : b.support) (u : Kˣ) (M : ℤ) (y : b.support → ℤ) :
    (Pi.mulSingle a (u ^ M)⁻¹ * fun d => u ^ y d) =
      fun d => u ^ (y - M • (Pi.single a 1 : b.support → ℤ)) d := by
  funext d
  by_cases h : d = a
  · subst h
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, ← zpow_neg, ← zpow_add]
    congr 1
    ring
  · simp [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h]

/-- The operator `θ_a` (`TorusExt.reflAut`) on the elements `(s(u,-1)^ε, y(u))`. -/
theorem bilinExt_reflAut_elt (a : b.support) (ε : ℤ) (y : b.support → ℤ) (u : Kˣ) :
    (bilinExt hspan s Q D hD).reflAut a (bilinElt s D ε y u) =
      bilinElt s D (ε - (∑ d : b.support, P.pairing (a : J) d * y d) *
          (Q a + ∑ e : b.support, D a e * y e))
        (y - (∑ d : b.support, P.pairing (a : J) d * y d) • Pi.single a 1) u := by
  change bilinLift s Q D a (rootValue P (a : J) (projT (P := P) _ (pureElt _ _ y u)))⁻¹ *
    bilinElt s D ε y u = _
  rw [rootValue_projT_pureElt]
  set M := ∑ d : b.support, P.pairing (a : J) d * y d
  refine TwistProd.ext ?_ (mulSingle_zpow_mul a u M y)
  rw [TwistProd.mul_fst]
  change s (u ^ M)⁻¹ (-1) ^ Q a * s u (-1) ^ ε *
      bilinVal s D (Pi.mulSingle a (u ^ M)⁻¹) (fun d => u ^ y d) =
    s u (-1) ^ (ε - M * (Q a + ∑ e : b.support, D a e * y e))
  rw [bilinVal_mulSingle_left]
  have h2 : ∀ e : b.support,
      s (u ^ M)⁻¹ (u ^ y e) ^ D a e = s u (-1) ^ (-(M * y e) * D a e) := by
    intro e
    rw [symbol_inv_left, symbol_pow_pow, ← zpow_neg, ← zpow_mul]
  have hsum : ∑ e : b.support, -(M * y e) * D a e = -(M * ∑ e : b.support, D a e * y e) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [Finset.prod_congr rfl fun e _ => h2 e, prod_zpow_eq_zpow_sum, hsum, symbol_inv_left,
    symbol_zpow_left, ← zpow_neg, ← zpow_mul, ← zpow_add, ← zpow_add]
  congr 1
  ring

/-! ### The braid relations -/

omit [Finite J] in
theorem sum_mul_comb (w y0 : b.support → ℤ) (a c : b.support) (x z : ℤ) :
    ∑ d : b.support, w d * (y0 + x • Pi.single a 1 + z • Pi.single c 1 : b.support → ℤ) d =
      ∑ d : b.support, w d * y0 d + x * w a + z * w c := by
  have ha : ∑ d : b.support, w d * (x * (Pi.single a (1 : ℤ) : b.support → ℤ) d) = x * w a := by
    rw [Fintype.sum_eq_single a (fun d hd => by rw [Pi.single_eq_of_ne hd]; ring),
      Pi.single_eq_same]
    ring
  have hc : ∑ d : b.support, w d * (z * (Pi.single c (1 : ℤ) : b.support → ℤ) d) = z * w c := by
    rw [Fintype.sum_eq_single c (fun d hd => by rw [Pi.single_eq_of_ne hd]; ring),
      Pi.single_eq_same]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ha, hc]

omit [Finite J] [DecidableEq J] in
theorem vec_sub_fst (y0 ea ec : b.support → ℤ) (x z M : ℤ) :
    y0 + x • ea + z • ec - M • ea = y0 + (x - M) • ea + z • ec := by
  funext d
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Finite J] [DecidableEq J] in
theorem vec_sub_snd (y0 ea ec : b.support → ℤ) (x z M : ℤ) :
    y0 + x • ea + z • ec - M • ec = y0 + x • ea + (z - M) • ec := by
  funext d
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem bilin_step_fst (a c : b.support) (y0 : b.support → ℤ) (ε x z : ℤ) (u : Kˣ) :
    (bilinExt hspan s Q D hD).reflAut a
        (bilinElt s D ε (y0 + x • Pi.single a 1 + z • Pi.single c 1) u) =
      bilinElt s D (ε - (∑ d : b.support, P.pairing (a : J) d * y0 d + x * 2 +
          z * P.pairing (a : J) c) * (Q a + (∑ e : b.support, D a e * y0 e + x * Q a + z * D a c)))
        (y0 + (x - (∑ d : b.support, P.pairing (a : J) d * y0 d + x * 2 +
          z * P.pairing (a : J) c)) • Pi.single a 1 + z • Pi.single c 1) u := by
  rw [bilinExt_reflAut_elt]
  simp only [sum_mul_comb, pairing_same, diag_eq Q D hD]
  rw [vec_sub_fst]

theorem bilin_step_snd (a c : b.support) (y0 : b.support → ℤ) (ε x z : ℤ) (u : Kˣ) :
    (bilinExt hspan s Q D hD).reflAut c
        (bilinElt s D ε (y0 + x • Pi.single a 1 + z • Pi.single c 1) u) =
      bilinElt s D (ε - (∑ d : b.support, P.pairing (c : J) d * y0 d + x * P.pairing (c : J) a +
          z * 2) * (Q c + (∑ e : b.support, D c e * y0 e + x * D c a + z * Q c)))
        (y0 + x • Pi.single a 1 + (z - (∑ d : b.support, P.pairing (c : J) d * y0 d +
          x * P.pairing (c : J) a + z * 2)) • Pi.single c 1) u := by
  rw [bilinExt_reflAut_elt]
  simp only [sum_mul_comb, pairing_same, diag_eq Q D hD]
  rw [vec_sub_snd]

omit [Finite J] in
theorem bilinElt_congr {ε ε' x x' z z' : ℤ} (y0 : b.support → ℤ) (a c : b.support) (u : Kˣ)
    (hε : ε = ε') (hx : x = x') (hz : z = z') :
    bilinElt (P := P) s D ε (y0 + x • Pi.single a 1 + z • Pi.single c 1) u =
      bilinElt s D ε' (y0 + x' • Pi.single a 1 + z' • Pi.single c 1) u := by
  rw [hε, hx, hz]

theorem bilinExt_lift_eq (a c γ : b.support) (u : Kˣ) :
    (bilinExt hspan s Q D hD).lift γ u = bilinElt s D (Q γ)
      (Pi.single γ 1 + (0 : ℤ) • Pi.single a 1 + (0 : ℤ) • Pi.single c 1) u := by
  refine TwistProd.ext rfl ?_
  funext d
  change (Pi.mulSingle γ u : b.support → Kˣ) d = u ^ ((Pi.single γ 1 + (0 : ℤ) • Pi.single a 1 +
    (0 : ℤ) • Pi.single c 1 : b.support → ℤ) d)
  by_cases h : d = γ
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h]

omit [Finite J] [DecidableEq J] in
theorem alternatingWord_two (a c : b.support) :
    CoxeterSystem.alternatingWord a c 2 = [a, c] := rfl

omit [Finite J] [DecidableEq J] in
theorem alternatingWord_three (a c : b.support) :
    CoxeterSystem.alternatingWord a c 3 = [c, a, c] := rfl

omit [Finite J] [DecidableEq J] in
theorem alternatingWord_four (a c : b.support) :
    CoxeterSystem.alternatingWord a c 4 = [a, c, a, c] := rfl

omit [Finite J] [DecidableEq J] in
theorem alternatingWord_six (a c : b.support) :
    CoxeterSystem.alternatingWord a c 6 = [a, c, a, c, a, c] := rfl

/-- **The braid relations** for the operators `θ_a` on the bilinear torus extension. -/
theorem bilinExt_braid [P.IsReduced]
    (hD0 : ∀ a c : b.support, P.pairing (a : J) c = 0 → D a c = 0) :
    SatisfiesBraidRelations (wsimple b) (bilinExt hspan s Q D hD).reflAut := by
  have := ChevalleyData.isTorsionFree_weight P
  apply TorusExt.satisfiesBraidRelations_of_lift _ hspan
  intro a c hac γ u
  rw [bilinExt_lift_eq hspan s Q D hD a c γ u]
  have hDca : D c a = Q a * P.pairing (a : J) c - D a c := by linarith [hD a c]
  have hQ : Q a * P.pairing (a : J) c = Q c * P.pairing (c : J) a := by
    linarith [hD a c, hD c a]
  rcases simple_pairing_cases b hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hl : braidLen b a c = 2 := by simp [braidLen, hac, h1, h2]
    have hac0 := hD0 a c h1
    rw [hl, alternatingWord_two, alternatingWord_two]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [bilin_step_fst hspan s Q D hD] | rw [bilin_step_snd hspan s Q D hD])
    apply bilinElt_congr <;> simp only [hDca, h1, h2, hac0] <;> ring
  · have hl : braidLen b a c = 3 := by simp [braidLen, hac, h1, h2]
    have hq : Q a = Q c := by rw [h1, h2] at hQ; linarith
    rw [hl, alternatingWord_three, alternatingWord_three]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [bilin_step_fst hspan s Q D hD] | rw [bilin_step_snd hspan s Q D hD])
    apply bilinElt_congr <;> simp only [hDca, h1, h2, hq] <;> ring
  · have hl : braidLen b a c = 4 := by simp [braidLen, hac, h1, h2]
    have hq : Q a = 2 * Q c := by rw [h1, h2] at hQ; linarith
    rw [hl, alternatingWord_four, alternatingWord_four]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [bilin_step_fst hspan s Q D hD] | rw [bilin_step_snd hspan s Q D hD])
    apply bilinElt_congr <;> simp only [hDca, h1, h2, hq] <;> ring
  · have hl : braidLen b a c = 4 := by simp [braidLen, hac, h1, h2]
    have hq : Q c = 2 * Q a := by rw [h1, h2] at hQ; linarith
    rw [hl, alternatingWord_four, alternatingWord_four]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [bilin_step_fst hspan s Q D hD] | rw [bilin_step_snd hspan s Q D hD])
    apply bilinElt_congr <;> simp only [hDca, h1, h2, hq] <;> ring
  · have hl : braidLen b a c = 6 := by simp [braidLen, hac, h1, h2]
    have hq : Q a = 3 * Q c := by rw [h1, h2] at hQ; linarith
    rw [hl, alternatingWord_six, alternatingWord_six]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [bilin_step_fst hspan s Q D hD] | rw [bilin_step_snd hspan s Q D hD])
    apply bilinElt_congr <;> simp only [hDca, h1, h2, hq] <;> ring
  · have hl : braidLen b a c = 6 := by simp [braidLen, hac, h1, h2]
    have hq : Q c = 3 * Q a := by rw [h1, h2] at hQ; linarith
    rw [hl, alternatingWord_six, alternatingWord_six]
    repeat rw [TorusExt.wordAut_cons]
    rw [TorusExt.wordAut_nil, MulAut.one_apply]
    repeat (first | rw [bilin_step_fst hspan s Q D hD] | rw [bilin_step_snd hspan s Q D hD])
    apply bilinElt_congr <;> simp only [hDca, h1, h2, hq] <;> ring

/-- The bilinear torus cover of a Steinberg symbol, when every simple root has an odd pairing
with some simple coroot. -/
def bilinCover [P.IsReduced] (hD0 : ∀ a c : b.support, P.pairing (a : J) c = 0 → D a c = 0)
    (hodd : ∀ j : b.support, ∃ d : b.support, Odd (P.pairing (j : J) d)) :
    TorusCover.{u, v, max u v} b K A :=
  TorusExt.toTorusCover (bilinExt hspan s Q D hD) (bilinExt_braid hspan s Q D hD hD0)
    (fun σ _ j h u => TorusExt.braidSection_lift_of_odd _ (bilinExt_braid hspan s Q D hD hD0)
      σ h (hodd j) u)

theorem bilinCover_cocycle [P.IsReduced]
    (hD0 : ∀ a c : b.support, P.pairing (a : J) c = 0 → D a c = 0)
    (hodd : ∀ j : b.support, ∃ d : b.support, Odd (P.pairing (j : J) d)) (a : b.support) :
    (bilinCover hspan s Q D hD hD0 hodd).cocycle a = symbolPowCocycle s (Q a) := rfl

end Ext

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
