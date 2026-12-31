import Langlands.Stabilization.Global.HeckeInductionProof
import Langlands.Stabilization.Global.HeckeBlocksProof
import Langlands.Stabilization.Global.HeckeSpectralImage

/-! # The split-centre projection for products and proper Levi terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe u

namespace HeckeBlockRadius
variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)

local instance : Fintype (EmbeddingIndex K) := Fintype.ofFinite _

def cusp (f : ℝ → ℝ) (m : ℕ+) (π : A.Class m) : ℝ :=
  ∑ j, ∑ i, f (P.cuspidal m π j i).im

def total (f : ℝ → ℝ) (s : FormalSum A.Class) : ℝ :=
  (s.map fun b => (b.n : ℕ) * cusp P f b.m b.label).sum

/-- Mean squared imaginary size before removing the global central direction.
The divisor counts embeddings, without a rank factor. -/
def square (s : FormalSum A.Class) : ℝ :=
  total P (· ^ 2) s / Fintype.card (EmbeddingIndex K)

/-- The contragredient negates imaginary coordinates, with the change
of embedding for the conjugate dual and an arbitrary Weyl permutation. -/
def Opposite : Prop :=
  ∀ m (π : A.Class m), ∃ σ : Equiv.Perm (EmbeddingIndex K), ∀ j,
    ∃ e : Equiv.Perm (Fin m), ∀ i,
      (P.cuspidal m (A.dual m π) j i).im = -(P.cuspidal m π (σ j) (e i)).im

theorem cusp_dual (h : Opposite P) (f : ℝ → ℝ) (m : ℕ+) (π : A.Class m) :
    cusp P f m (A.dual m π) = cusp P (fun x => f (-x)) m π := by
  obtain ⟨σ, hσ⟩ := h m π
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  obtain ⟨e, he⟩ := hσ j
  exact Fintype.sum_equiv e _ _ fun i => congrArg f (he i)

theorem dual_total (h : Opposite P) (f : ℝ → ℝ) (s : FormalSum A.Class) :
    total P f (dual A s) = total P (fun x => f (-x)) s := by
  unfold total dual
  rw [Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => ?_)
  exact congrArg ((b.n : ℝ) * ·) (cusp_dual P h f b.m b.label)

theorem negated (h : Opposite P) (s : FormalSum A.Class) :
    total P id (dual A s) = -total P id s := by
  rw [dual_total P h]
  induction s using Multiset.induction_on with
  | empty => simp [total]
  | cons b s ih =>
    simp only [total, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih]
    simp [cusp, Finset.sum_neg_distrib, mul_neg, add_comm]

theorem dual_square (h : Opposite P) (s : FormalSum A.Class) :
    square P (dual A s) = square P s := by
  simp only [square, dual_total P h, neg_sq]

theorem add (f : ℝ → ℝ) (s r : FormalSum A.Class) :
    total P f (s + r) = total P f s + total P f r := by
  simp [total]

theorem square_add (s r : FormalSum A.Class) :
    square P (s + r) = square P s + square P r := by
  rw [square, add, add_div, square, square]

private theorem block (f : ℝ → ℝ) (b : Block A.Class) (j : EmbeddingIndex K) :
    ((P.arch {b} j).map fun z => f z.im).sum =
      (b.n : ℕ) * ∑ i, f (P.cuspidal b.m b.label j i).im := by
  have imshift {m : ℕ} (w : Fin m → ℂ) (i : Fin m) (e : ℚ) :
      (LinearParameters.shifted w i + (e : ℂ)).im = (w i).im := by
    simp [LinearParameters.shifted]
  simp only [HeckeParameter.arch, Multiset.singleton_bind, Multiset.map_bind,
    Multiset.sum_bind, Multiset.map_map, Function.comp_def, Finset.sum_map_val, imshift]
  rw [Multiset.map_const', Multiset.sum_replicate]
  simp [exponents, nsmul_eq_mul]

theorem moment (f : ℝ → ℝ) (s : FormalSum A.Class) :
    (∑ j, ((P.arch s j).map fun z => f z.im).sum) = total P f s := by
  induction s using Multiset.induction_on with
  | empty => simp [HeckeParameter.arch, total]
  | cons b s ih =>
    rw [← Multiset.singleton_add, add]
    have e (j) : P.arch ({b} + s) j = P.arch {b} j + P.arch s j := by
      simp [HeckeParameter.arch]
    simp only [e, Multiset.map_add, Multiset.sum_add, Finset.sum_add_distrib, block, ih]
    simp [total, cusp, Finset.mul_sum]

theorem vanishes (h : Opposite P) {s : FormalSum A.Class} (hs : SelfDual A s) :
    total P id s = 0 := by
  have hneg := negated P h s
  rw [show dual A s = s from hs] at hneg
  linarith

theorem radius (s : FormalSum A.Class) (hz : total P id s = 0) :
    HeckeParameter.radius K N (P.arch s) = Real.sqrt (square P s) := by
  have hi : (∑ j, ((P.arch s j).map Complex.im).sum) = 0 := (moment P id s).trans hz
  unfold HeckeParameter.radius square
  simp only [hi, zero_div, sub_zero, moment P (· ^ 2)]

theorem nonneg (s : FormalSum A.Class) : 0 ≤ square P s := by
  unfold square
  refine div_nonneg (Multiset.sum_nonneg ?_) (by positivity)
  intro x hx
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem parameter (h : Opposite P) (ψ : LinearParameters A N) :
    P.t ψ ^ 2 = square P ψ.val.val := by
  have he : HeckeParameter.radius K N (P.arch ψ.val.val) = P.t ψ := by
    have ha : P.arch ψ.val.val =
        fun j => Finset.univ.val.map (LinearParameters.shifted (P.weight ψ j)) :=
      funext fun j => (P.shifts ψ j).symm
    rw [ha]
    unfold HeckeParameter.radius HeckeParameter.t imaginaryInfinitesimalNorm
    simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val]
    simp [LinearParameters.shifted]
  rw [← he, radius P _ (vanishes P h ψ.property), Real.sq_sqrt (nonneg P _)]

variable {R : HeckeRanks F K A} {V : Finset (FinitePlace F)}

/-- A change of embedding preserves the second moment of the imaginary
cuspidal coordinates. The lower parameter system also respects duality. -/
def Compatible (L : HeckeLower R N) : Prop :=
  Opposite L.G.P ∧ ∀ m π,
    cusp P (· ^ 2) m (L.τ.map m π) = cusp L.G.P (· ^ 2) m π

theorem summand (L : HeckeLower R N) (h : Compatible P L)
    {s : FormalSum A.Class} (hs : s ∈ L.summands) : square P s = L.t ^ 2 := by
  obtain ⟨ψ, ht, -, rfl⟩ := hs
  rw [← ht, parameter L.G.P h.1]
  unfold square total HeckeRelabel.act
  rw [Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun b _ => congrArg ((b.n : ℝ) * ·) (h.2 b.m b.label)

theorem product_radius (h : Opposite P) (L M : HeckeLower R N)
    (hl : Compatible P L) (hm : Compatible P M) {s r : FormalSum A.Class}
    (hs : s ∈ L.summands) (hr : r ∈ M.summands) :
    HeckeParameter.radius K N (P.arch (s + r)) = Real.sqrt (L.t ^ 2 + M.t ^ 2) := by
  rw [radius, square_add, summand P L hl hs, summand P M hm hr]
  rw [add, vanishes P h (L.of_mem_summands hs).2,
    vanishes P h (M.of_mem_summands hr).2, add_zero]

theorem levi_radius (h : Opposite P) (s r : FormalSum A.Class) (hr : SelfDual A r) :
    HeckeParameter.radius K N (P.arch (s + dual A s + r)) =
      Real.sqrt (2 * square P s + square P r) := by
  rw [radius, square_add, square_add, dual_square P h, two_mul]
  rw [add, add, negated P h, vanishes P h hr, add_neg_cancel, add_zero]

variable (t : ℝ) (a : Z.U.CAAt Z.D V)

/-- A pair of stable factors, with the direct-sum rule for the squared
sizes and the block description at almost every finite place. -/
def Product (R : HeckeRanks F K A) : Prop :=
  ∃ L M : HeckeLower R N, L.n + M.n = N ∧ L.Stable ∧ M.Stable ∧
    Compatible P L ∧ Compatible P M ∧ t ^ 2 = L.t ^ 2 + M.t ^ 2 ∧
    ∀ s ∈ L.summands, ∀ r ∈ M.summands, P.Fits a (s + r)

/-- The GL part is paired with its dual before centre removal.
The residual factor can be absent. -/
def Levi (R : HeckeRanks F K A) : Prop :=
  ∃ s : FormalSum A.Class, 0 < GlobalGL.degree s ∧
    ((2 * GlobalGL.degree s = N ∧ t ^ 2 = 2 * square P s ∧ P.Fits a (s + dual A s)) ∨
    ∃ L : HeckeLower R N, 2 * GlobalGL.degree s + L.n = N ∧ L.Discrete ∧
      Compatible P L ∧ t ^ 2 = 2 * square P s + L.t ^ 2 ∧
      ∀ r ∈ L.summands, P.Fits a (s + dual A s + r))

private theorem reads {s : FormalSum A.Class} (hf : P.Fits a s)
    (he : HeckeParameter.radius K N (P.arch s) = t) :
    P.Reads t (classOf a) (P.arch s) (P.poly s) :=
  ⟨he, V, a, rfl, hf.2.mono fun _ hv h w => (hv h w).2⟩

private theorem arch_add (s r : FormalSum A.Class) :
    P.arch (s + r) = fun j => P.arch s j + P.arch r j := by
  funext j
  simp [HeckeParameter.arch]

private theorem poly_add (s r : FormalSum A.Class) :
    P.poly (s + r) = fun w => P.poly s w * P.poly r w := by
  funext w
  simp [HeckeParameter.poly]

theorem product (h : Opposite P) (ht : 0 ≤ t) (hp : Product P t a R) :
    P.ProductSource R t (classOf a) := by
  obtain ⟨L, M, hd, hL, hM, hl, hm, he, hf⟩ := hp
  refine ⟨L, M, hd, hL, hM, fun s hs r hr => ?_⟩
  rw [← arch_add, ← poly_add]
  apply reads P t a (hf s hs r hr)
  rw [product_radius P h L M hl hm hs hr, ← he, Real.sqrt_sq ht]

theorem levi (h : Opposite P) (ht : 0 ≤ t) (hp : Levi P t a R) :
    P.LeviSource R t (classOf a) := by
  obtain ⟨s, hs, hp⟩ := hp
  refine ⟨s, hs, ?_⟩
  have aux (r : FormalSum A.Class) (hr : SelfDual A r)
      (he : t ^ 2 = 2 * square P s + square P r) (hf : P.Fits a (s + dual A s + r)) :
      P.Reads t (classOf a) (fun j => P.arch s j + P.arch (dual A s) j + P.arch r j)
        (fun w => P.poly s w * P.poly (dual A s) w * P.poly r w) := by
    have hh := reads P t a hf (by rw [levi_radius P h s r hr, ← he, Real.sqrt_sq ht])
    simpa only [arch_add, poly_add] using hh
  rcases hp with ⟨hd, he, hf⟩ | ⟨L, hd, hL, hl, he, hf⟩
  · exact Or.inl ⟨hd, aux 0 (by simp [SelfDual, dual])
      (by simpa [square, total] using he) (by simpa using hf)⟩
  · refine Or.inr ⟨L, hd, hL, fun r hr => aux r (L.of_mem_summands hr).2 ?_ (hf r hr)⟩
    rw [summand P L hl hr, he]

theorem occurs (h : Opposite P) (ht : 0 ≤ t) (hR : R.Below N) (hs : P.Separates)
    (hp : Product P t a R ∨ Levi P t a R) : P.Occurs t (classOf a) := by
  by_contra hn
  obtain ⟨hprod, hlevi, -⟩ :=
    (((heckeInduction.{u,0,0} heckeBlocks P R hR hs).2 t (classOf a)).2.2 hn)
  exact hp.elim (fun e => hprod (product P t a h ht e)) (fun e => hlevi (levi P t a h ht e))

end HeckeBlockRadius
open HeckeBlockRadius

/-- Recover the archimedean part of the two proper sources from their
squared sizes. Under lower-degree induction either source gives an
ambient parameter with both prescribed labels. -/
def HeckeBlockRadiusStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A), Opposite P →
    (∀ L M : HeckeLower R N, Compatible P L → Compatible P M →
      ∀ s ∈ L.summands, ∀ r ∈ M.summands,
        HeckeParameter.radius K N (P.arch (s + r)) = Real.sqrt (L.t ^ 2 + M.t ^ 2)) ∧
    (∀ s r : FormalSum A.Class, SelfDual A r →
      HeckeParameter.radius K N (P.arch (s + dual A s + r)) =
        Real.sqrt (2 * square P s + square P r)) ∧
    ∀ t, 0 ≤ t → ∀ {V} (a : Z.U.CAAt Z.D V),
      (Product P t a R → P.ProductSource R t (classOf a)) ∧
      (Levi P t a R → P.LeviSource R t (classOf a)) ∧
      (R.Below N → P.Separates → Product P t a R ∨ Levi P t a R → P.Occurs t (classOf a))

end Langlands.Stabilization.Global
