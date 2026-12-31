import Langlands.Stabilization.Global.HeckeInductionProof
import Langlands.Stabilization.Global.HeckeDualBlocks
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.Endoscopy.Parameter.GlobalGLLocalization

/-! # Finite-place transfer for the proper products and the proper Levi terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.BaseChange.AuxiliaryTransfer

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe u

namespace HeckeBlockTransfer
open HeckeDualBlocks

def scale (z : ℂˣ) : Polynomial ℂ →* Polynomial ℂ where
  toFun p := p.scaleRoots (z : ℂ)
  map_one' := Polynomial.one_scaleRoots _
  map_mul' p q := Polynomial.mul_scaleRoots_of_noZeroDivisors p q _

theorem scale_shift {m : ℕ} {M N : Matrix (Fin m) (Fin m) ℂ} (z : ℂˣ)
    (h : N.charpoly = scale z M.charpoly) {q : ℕ} (hq : 0 < q) (e : ℚ) :
    shifted q N e = scale z (shifted q M e) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hz : (Real.rpow q (-(e : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq' _).ne'
  unfold shifted
  rw [charpoly_smul_eq_scaleRoots hz, charpoly_smul_eq_scaleRoots hz, h]
  change (M.charpoly.scaleRoots (z : ℂ)).scaleRoots _ = (_ : Polynomial ℂ).scaleRoots (z : ℂ)
  rw [← Polynomial.scaleRoots_mul, ← Polynomial.scaleRoots_mul, mul_comm]

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
  {R : HeckeRanks F K A} (P : HeckeParameter Z K A N)

abbrev Polys (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :=
  ∀ v : FinitePlace F, FinitePlacesAbove K v → Polynomial ℂ

/-- The standard polynomials of a representative of the ambient class. -/
def Represents (c : Z.U.CA Z.D) (p : Polys F K) : Prop :=
  ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
    ∀ᶠ v in cofinite, ∀ hv : v ∉ V, ∀ w : FinitePlacesAbove K v,
      ∀ x : FrobeniusLift (Z.U.L v).toMatrixLGroup, Quotient.mk _ x = a.val.value v hv →
      (standard P (fun h => hv (a.val.good h)) w x).charpoly = p v w

/-- A polynomial family expressed by unramified GL blocks of arbitrary total degree. -/
def Describes (s : FormalSum A.Class) (p : Polys F K) : Prop :=
  ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v,
    (∀ b ∈ s, b.label ∈ P.unramified w.val b.m) ∧ P.poly s w.val = p v w

theorem zero : Describes P 0 1 := by
  exact Eventually.of_forall fun _ _ => by simp [HeckeParameter.poly]

variable {P} {p q : Polys F K} {s r : FormalSum A.Class} {c : Z.U.CA Z.D}

theorem Describes.add (hs : Describes P s p) (hr : Describes P r q) :
    Describes P (s + r) (p * q) := by
  filter_upwards [hs, hr] with v h k w
  refine ⟨fun b hb => (Multiset.mem_add.mp hb).elim ((h w).1 b) ((k w).1 b), ?_⟩
  change P.poly (s + r) w.val = p v w * q v w
  rw [← (h w).2, ← (k w).2]
  simp [HeckeParameter.poly]

theorem Represents.fits (h : Represents P c p) :
    ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
      ∀ s, degree s = N → Describes P s p → P.Fits a s := by
  obtain ⟨V, a, ha, h⟩ := h
  refine ⟨V, a, ha, fun s hd hs => ⟨hd, ?_⟩⟩
  filter_upwards [h, hs] with v hv k hh w
  exact ⟨(k w).1, fun x hx => (hv hh w x hx).trans (k w).2.symm⟩

theorem Represents.parameter (h : Represents P c p) {ψ : LinearParameters A N}
    (hc : P.c ψ = c) : Describes P ψ.val.val p := by
  obtain ⟨V, a, ha, h⟩ := h
  have hf := (P.fits_family ψ).congr (b := a) (hc.trans ha.symm)
  have ho : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
  filter_upwards [h, hf.2, ho] with v hv k he w
  let x := Quotient.out (a.val.value v he)
  have hx : Quotient.mk _ x = a.val.value v he := Quotient.out_eq _
  exact ⟨(k he w).1, ((k he w).2 x hx).symm.trans (hv he w x hx)⟩

variable (P)

/-- The twist of a lower label, specified on individual cuspidal classes.
The exceptional finite set may depend on the class. -/
structure Twist (L : HeckeLower R N) where
  input : Polys F K
  label : Represents L.G.P L.c input
  z : ∀ v : FinitePlace F, FinitePlacesAbove K v → ℂˣ
  localize : ∀ m (π : A.Class m), ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v,
    π ∈ L.G.P.unramified w.val m →
      L.τ.map m π ∈ P.unramified w.val m ∧
      (cusp P w.val (L.τ.map m π)).charpoly =
        scale (z v w) (cusp L.G.P w.val π).charpoly

namespace Twist
variable {P} {L : HeckeLower R N} (T : Twist P L)

def output : Polys F K := fun v w => scale (T.z v w) (T.input v w)

theorem one (b : Block A.Class) :
    ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v, b.label ∈ L.G.P.unramified w.val b.m →
      L.τ.map b.m b.label ∈ P.unramified w.val b.m ∧
      P.blockPolynomial w.val ⟨b.m, L.τ.map b.m b.label, b.n⟩ =
        scale (T.z v w) (L.G.P.blockPolynomial w.val b) := by
  filter_upwards [T.localize b.m b.label] with v h w hu
  obtain ⟨hm, he⟩ := h w hu
  refine ⟨hm, ?_⟩
  have hq : 0 < Ideal.absNorm w.val.asIdeal :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff _).mpr inferInstance)
  simp only [HeckeParameter.blockPolynomial, map_list_prod, bind_pure_comp, List.map_eq_map,
    List.map_map, Function.comp_def]
  exact congrArg List.prod (congrArg (fun f => List.map f (exponents b.n))
    (funext (scale_shift (T.z v w) he hq)))

theorem sum (s : FormalSum A.Class) :
    ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v,
      (∀ b ∈ s, b.label ∈ L.G.P.unramified w.val b.m) →
      (∀ b ∈ L.τ.act s, b.label ∈ P.unramified w.val b.m) ∧
        P.poly (L.τ.act s) w.val = scale (T.z v w) (L.G.P.poly s w.val) := by
  induction s using Multiset.induction_on with
  | empty =>
    exact Eventually.of_forall fun _ _ _ => by simp [HeckeRelabel.act, HeckeParameter.poly]
  | cons b s ih =>
    filter_upwards [T.one b, ih] with v h k w hu
    obtain ⟨hm, he⟩ := h w (hu b (Multiset.mem_cons_self _ _))
    obtain ⟨hn, hf⟩ := k w (fun a ha => hu a (Multiset.mem_cons_of_mem ha))
    constructor
    · simpa only [HeckeRelabel.act, Multiset.map_cons, Multiset.forall_mem_cons] using
        And.intro hm hn
    · change (((L.τ.act (b ::ₘ s)).map (P.blockPolynomial w.val)).prod) =
        scale (T.z v w) (((b ::ₘ s).map (L.G.P.blockPolynomial w.val)).prod)
      simp only [HeckeRelabel.act, Multiset.map_cons, Multiset.prod_cons, map_mul, he]
      exact congrArg (_ * ·) hf

theorem summand (hs : s ∈ L.summands) : Describes P s T.output := by
  obtain ⟨ψ, -, hc, rfl⟩ := hs
  filter_upwards [T.label.parameter hc, T.sum ψ.val.val] with v h k w
  obtain ⟨hu, he⟩ := k w (h w).1
  exact ⟨hu, he.trans (congrArg (scale (T.z v w)) (h w).2)⟩

end Twist

/-- Local exchange of the places in a contragredient or conjugate
contragredient. The condition is imposed before the Arthur shifts. -/
structure Exchange where
  swap : ∀ v : FinitePlace F, Equiv.Perm (FinitePlacesAbove K v)
  norm : ∀ v w, Ideal.absNorm (swap v w).val.asIdeal = Ideal.absNorm w.val.asIdeal
  localize : ∀ m (π : A.Class m), ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v,
    π ∈ P.unramified (swap v w).val m →
      A.dual m π ∈ P.unramified w.val m ∧
      HeckeDualBlocks.Opposite (cusp P (swap v w).val π) (cusp P w.val (A.dual m π))

namespace Exchange
variable {P} (E : Exchange P)

def opposite (p : Polys F K) : Polys F K := fun v w => reciprocal (p v (E.swap v w))

theorem one (b : Block A.Class) :
    ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v,
      b.label ∈ P.unramified (E.swap v w).val b.m →
        A.dual b.m b.label ∈ P.unramified w.val b.m ∧
        P.blockPolynomial w.val (dualBlock A b) =
          reciprocal (P.blockPolynomial (E.swap v w).val b) := by
  filter_upwards [E.localize b.m b.label] with v h w hu
  obtain ⟨hm, he⟩ := h w hu
  refine ⟨hm, ?_⟩
  have hq : 0 < Ideal.absNorm w.val.asIdeal :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff _).mpr inferInstance)
  simp only [HeckeParameter.blockPolynomial, dualBlock, E.norm, bind_pure_comp,
    List.map_eq_map, List.map_map, Function.comp_def]
  exact HeckeDualBlocks.product he hq b.n

theorem sum (s : FormalSum A.Class) :
    ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v,
      (∀ b ∈ s, b.label ∈ P.unramified (E.swap v w).val b.m) →
      (∀ b ∈ dual A s, b.label ∈ P.unramified w.val b.m) ∧
        P.poly (dual A s) w.val = reciprocal (P.poly s (E.swap v w).val) := by
  induction s using Multiset.induction_on with
  | empty =>
    exact Eventually.of_forall fun _ _ _ => by simp [dual, HeckeParameter.poly]
  | cons b s ih =>
    filter_upwards [E.one b, ih] with v h k w hu
    obtain ⟨hm, he⟩ := h w (hu b (Multiset.mem_cons_self _ _))
    obtain ⟨hn, hf⟩ := k w (fun a ha => hu a (Multiset.mem_cons_of_mem ha))
    constructor
    · simpa only [dual, Multiset.map_cons, Multiset.forall_mem_cons, dualBlock] using
        And.intro hm hn
    · change (((dual A (b ::ₘ s)).map (P.blockPolynomial w.val)).prod) =
        reciprocal (((b ::ₘ s).map (P.blockPolynomial (E.swap v w).val)).prod)
      simp only [dual, Multiset.map_cons, Multiset.prod_cons, map_mul, he]
      exact congrArg (_ * ·) hf

theorem describes (hs : Describes P s p) : Describes P (dual A s) (E.opposite p) := by
  filter_upwards [hs, E.sum s] with v h k w
  obtain ⟨hu, he⟩ := k w (h (E.swap v w)).1
  exact ⟨hu, he.trans (congrArg reciprocal (h (E.swap v w)).2)⟩

end Exchange

variable {P} {L M : HeckeLower R N}

private theorem degree_add (s r : FormalSum A.Class) : degree (s + r) = degree s + degree r := by
  simp only [degree, Multiset.map_add, Multiset.sum_add]

theorem product (T : Twist P L) (U : Twist P M) (hd : L.n + M.n = N)
    (hc : Represents P c (T.output * U.output)) :
    ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
      ∀ s ∈ L.summands, ∀ r ∈ M.summands, P.Fits a (s + r) := by
  obtain ⟨V, a, ha, h⟩ := hc.fits
  refine ⟨V, a, ha, fun s hs r hr => h _ ?_ ((T.summand hs).add (U.summand hr))⟩
  rw [degree_add, (L.of_mem_summands hs).1, (M.of_mem_summands hr).1, hd]

theorem levi (E : Exchange P) (hs : Describes P s p)
    (hc : Represents P c (p * E.opposite p * q)) :
    ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
      ∀ r, 2 * degree s + degree r = N → Describes P r q → P.Fits a (s + dual A s + r) := by
  obtain ⟨V, a, ha, h⟩ := hc.fits
  refine ⟨V, a, ha, fun r hd hr => h _ ?_ ((hs.add (E.describes hs)).add hr)⟩
  rw [degree_add, degree_add, degree_dual, ← two_mul, hd]

theorem residual (E : Exchange P) (T : Twist P L) (hs : Describes P s p)
    (hd : 2 * degree s + L.n = N) (hc : Represents P c (p * E.opposite p * T.output)) :
    ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
      ∀ r ∈ L.summands, P.Fits a (s + dual A s + r) := by
  obtain ⟨V, a, ha, h⟩ := levi E hs hc
  refine ⟨V, a, ha, fun r hr => h r ?_ (T.summand hr)⟩
  rw [(L.of_mem_summands hr).1, hd]

theorem empty (E : Exchange P) (hs : Describes P s p)
    (hd : 2 * degree s = N) (hc : Represents P c (p * E.opposite p)) :
    ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧ P.Fits a (s + dual A s) := by
  obtain ⟨V, a, ha, h⟩ := hc.fits
  refine ⟨V, a, ha, h _ ?_ (hs.add (E.describes hs))⟩
  rw [degree_add, degree_dual, ← two_mul, hd]

end HeckeBlockTransfer
open HeckeBlockTransfer

/-- Standard polynomial formulas imply the finite block descriptions
simultaneously for all parameters realizing the lower labels. -/
def HeckeBlockTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A) (c : Z.U.CA Z.D),
    (∀ (L : HeckeLower R N) (T : Twist P L), ∀ s ∈ L.summands, Describes P s T.output) ∧
    (∀ (L M : HeckeLower R N) (T : Twist P L) (U : Twist P M),
      L.n + M.n = N → Represents P c (T.output * U.output) →
        ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
          ∀ s ∈ L.summands, ∀ r ∈ M.summands, P.Fits a (s + r)) ∧
    ∀ (E : Exchange P) (s : FormalSum A.Class) (p : Polys F K), Describes P s p →
      Describes P (dual A s) (E.opposite p) ∧
      (2 * degree s = N → Represents P c (p * E.opposite p) →
        ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧ P.Fits a (s + dual A s)) ∧
      ∀ (L : HeckeLower R N) (T : Twist P L), 2 * degree s + L.n = N →
        Represents P c (p * E.opposite p * T.output) →
          ∃ V, ∃ a : Z.U.CAAt Z.D V, classOf a = c ∧
            ∀ r ∈ L.summands, P.Fits a (s + dual A s + r)

end Langlands.Stabilization.Global
