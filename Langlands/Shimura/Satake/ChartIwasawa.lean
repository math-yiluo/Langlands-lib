import Langlands.Shimura.Unitary.AntidiagonalIwasawa
import Langlands.Shimura.Unitary.KottwitzTorusLattice
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Group.GL.CartanProof

/-! # Iwasawa decomposition for the group of an unramified chart

For an unramified chart `c` at `p`, every point `g` of `G(ℚ_p)` can be written `g = b k` with
`b` in the Borel subgroup `c.borel` (upper triangular matrix coordinates) and `k` in the chart
level `c.level` (`exists_mul_mem_borel`). The decomposition is made place by place: at a place
fixed by complex conjugation by `AntidiagonalIwasawa.antidiagonalIwasawa`, at a split pair of
places by the Iwasawa decomposition of `GL_n`, after which the similitude equation makes the
coordinate at the conjugate place upper triangular as well.

The first section contains tools for building points of the chart level from matrices at one
place (insertion of a matrix at one place, lifting integral isometries and, at split places,
integral matrices).
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- The matrices at one place `q` above `p`. -/
abbrev PlaceMatrix (n : ℕ) (q : FinitePlacesAbove K p) :=
  Matrix (Fin n) (Fin n) (q.1.adicCompletion K)

local notation "Places" => FinitePlacesAbove K p
local notation "ChartMatrices" => MatrixProduct K p n
local notation "conjPlace" => placeConj (E := E) p

variable (c : UnramifiedChart σ p n)

local notation "θ" => transportedInvolution σ c.charts
local notation "coords" => fun g : LocalPoints σ p => (pointUnit c.charts g : ChartMatrices)

section Tools

theorem chart_involution_mul (X Y : ChartMatrices) : θ (X * Y) = θ Y * θ X := by
  simp only [transportedInvolution, map_mul, AlgebraInvolution.apply_mul]

theorem chart_involution_involutive (X : ChartMatrices) : θ (θ X) = X := by
  simp only [transportedInvolution, RingEquiv.symm_apply_apply,
    AlgebraInvolution.apply_apply, RingEquiv.apply_symm_apply]

theorem chart_involution_one : θ (1 : ChartMatrices) = 1 := by
  simp only [transportedInvolution, map_one, AlgebraInvolution.apply_one]

theorem involution_mem_integral {X : ChartMatrices} (h : X ∈ integralMatrices K p n) :
    θ X ∈ integralMatrices K p n := by
  intro q i j
  rw [c.involution_eq]
  exact c.conj_integer q _ (h _ _ _)

/-- An integral matrix product with `X θ(X) = 1` is the matrix of a point of the level. -/
theorem exists_level_of_integral_isometry {X : ChartMatrices}
    (hint : X ∈ integralMatrices K p n) (hX : X * θ X = 1) :
    ∃ k ∈ c.level, coords k = X := by
  have h' : θ X * X = 1 := by
    funext q
    exact mul_eq_one_comm.mp (congrFun hX q)
  let U : ChartMatricesˣ := ⟨X, θ X, hX, h'⟩
  have hU : (U : ChartMatrices) * θ (U : ChartMatrices) = chartEquiv c.charts
      (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)
        ((1 : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ)) := by
    simpa only [Units.val_one, map_one] using hX
  let g := mkPoint (σ := σ) c.charts U 1 hU
  have hg : pointUnit c.charts g = U := pointUnit_mkPoint _ _ _ _
  refine ⟨g, ?_, congrArg Units.val hg⟩
  rw [UnramifiedChart.mem_level, hg]
  exact ⟨hint, involution_mem_integral c hint⟩

/-- Insert a matrix at one place, using the identity elsewhere. -/
def matrixAt (q : Places) (X : PlaceMatrix n q) : ChartMatrices := by
  classical
  exact Pi.mulSingle q X

@[simp] theorem matrixAt_self (q : Places) (X : PlaceMatrix n q) : matrixAt q X q = X := by
  classical
  simp [matrixAt]

theorem matrixAt_other {q z : Places} (h : z ≠ q) (X : PlaceMatrix n q) :
    matrixAt q X z = 1 := by
  classical
  simp [matrixAt, Pi.mulSingle, Function.update_of_ne h]

theorem matrixAt_integral (q : Places) {X : PlaceMatrix n q}
    (h : ∀ i j, X i j ∈ q.1.adicCompletionIntegers K) : matrixAt q X ∈ integralMatrices K p n := by
  intro z i j
  by_cases hz : z = q
  · subst z
    rw [matrixAt_self]
    exact h i j
  · rw [matrixAt_other hz]
    exact (one_mem (integralMatrices K p n) : (1 : ChartMatrices) ∈ integralMatrices K p n) z i j

theorem involution_at_eq_one {X : ChartMatrices} {q : Places} (h : X (conjPlace q) = 1) :
    θ X q = 1 := by
  apply Matrix.ext
  intro i j
  rw [c.involution_eq, h]
  simp [Matrix.one_apply, Fin.rev_injective.eq_iff, eq_comm, apply_ite (c.conj q)]

/-- Identify the source completion of a chart map with its target at a fixed place. -/
def transferHom {q z : Places} (e : z = q)
    (f : z.1.adicCompletion K →+* q.1.adicCompletion K) :
    q.1.adicCompletion K →+* q.1.adicCompletion K := by
  subst z
  exact f

theorem transferHom_apply {q z : Places} (e : z = q)
    (f : z.1.adicCompletion K →+* q.1.adicCompletion K) (X : ChartMatrices) (i j : Fin n) :
    transferHom e f (X q i j) = f (X z i j) := by
  subst z
  rfl

theorem transferHom_integral {q z : Places} (e : z = q)
    (f : z.1.adicCompletion K →+* q.1.adicCompletion K)
    (hf : ∀ x, x ∈ z.1.adicCompletionIntegers K → f x ∈ q.1.adicCompletionIntegers K) :
    ∀ x, x ∈ q.1.adicCompletionIntegers K → transferHom e f x ∈ q.1.adicCompletionIntegers K := by
  subst z
  exact hf

theorem conjPlace_ne_of_ne {q z : Places} (h : z ≠ conjPlace q) : conjPlace z ≠ q := by
  intro h'
  apply h
  rw [← h', placeConj_placeConj]

theorem rev_fixed_unique (i j : Fin n) (hi : i.rev = i) (hj : j.rev = j) : i = j := by
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  rw [Fin.val_rev] at hi' hj'
  exact Fin.ext (by omega)

/-- At a split pair, extend an integral matrix at `q` to an integral isometry
by taking its inverse adjoint at the conjugate place. -/
theorem lift_split_level (q : Places) (hq : conjPlace q ≠ q)
    (U : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K))
    (hU : ∀ i j, U.val i j ∈ q.1.adicCompletionIntegers K)
    (hUi : ∀ i j, U.inv i j ∈ q.1.adicCompletionIntegers K) :
    ∃ k ∈ c.level, coords k q = U.val ∧
      ∀ z, z ≠ q → z ≠ conjPlace q → coords k z = 1 := by
  let X := matrixAt q U.val
  let Y := matrixAt q U.inv
  let Z := X * θ Y
  have hθ : θ Y q = 1 := involution_at_eq_one c (matrixAt_other hq U.inv)
  have hXY : X * Y = 1 := by
    funext z
    by_cases hz : z = q
    · subst z
      simpa only [Pi.mul_apply, Pi.one_apply, X, Y, matrixAt_self] using U.val_inv
    · simp [Pi.mul_apply, X, Y, matrixAt_other hz]
  have hcomm : Commute (θ Y) Y := by
    change θ Y * Y = Y * θ Y
    funext z
    simp only [Pi.mul_apply]
    by_cases hz : z = q
    · subst z
      rw [hθ, one_mul, mul_one]
    · rw [show Y z = 1 from matrixAt_other hz U.inv, one_mul, mul_one]
  have hZ : Z * θ Z = 1 := by
    calc
      Z * θ Z = (X * Y) * (θ Y * θ X) := by
        dsimp only [Z]
        rw [chart_involution_mul, chart_involution_involutive]
        exact hcomm.mul_mul_mul_comm X (θ X)
      _ = 1 := by rw [← chart_involution_mul, hXY, chart_involution_one, mul_one]
  have hint : Z ∈ integralMatrices K p n :=
    mul_mem (matrixAt_integral q hU) (involution_mem_integral c (matrixAt_integral q hUi))
  obtain ⟨k, hk, hkZ⟩ := exists_level_of_integral_isometry c hint hZ
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hkZ]
    simp only [Z, Pi.mul_apply, hθ, mul_one, X, matrixAt_self]
  · intro z hz hzc
    have hzθ : θ Y z = 1 :=
      involution_at_eq_one c (matrixAt_other (conjPlace_ne_of_ne hzc) U.inv)
    rw [hkZ]
    simp only [Z, Pi.mul_apply, hzθ, mul_one, X, matrixAt_other hz]


end Tools

section Iwasawa

/-- At a place fixed by complex conjugation, an integral isometry supported at that place makes
the coordinate upper triangular. -/
theorem exists_upper_fixed_place (hn : n ≠ 0) (g : LocalPoints σ p) (q : Places)
    (hq : conjPlace q = q) :
    ∃ b ∈ c.level, (coords (g * b) q).BlockTriangular id ∧ ∀ z, z ≠ q → coords b z = 1 := by
  let d := transferHom hq (c.conj q)
  let vq : Valuation (q.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hθ (X : ChartMatrices) (i j : Fin n) :
      θ X q i j = d (X q (Fin.rev j) (Fin.rev i)) :=
    (c.involution_eq X q i j).trans (transferHom_apply hq (c.conj q) X _ _).symm
  have hd (x : q.1.adicCompletion K) : d (d x) = x := by
    let X : ChartMatrices := matrixAt q (Matrix.of fun _ _ => x)
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have he := congrArg (fun M : ChartMatrices => M q i i) (chart_involution_involutive c X)
    rw [hθ, hθ, Fin.rev_rev] at he
    simpa only [X, matrixAt_self, Matrix.of_apply] using he
  have hvi : ∀ x, vq x ≤ 1 → vq (d x) ≤ 1 :=
    transferHom_integral hq (c.conj q) (c.conj_integer q)
  let μ := FiniteExtension.completionMap p q.1 (g.1.2 : p.adicCompletion ℚ)
  have hμ : μ ≠ 0 := (map_ne_zero _).mpr g.1.2.ne_zero
  have hsim : coords g q * AntidiagonalCartan.adjoint Fin.revPerm d (coords g q) = μ • 1 := by
    have h := congrFun (pointUnit_similitude c.charts g) q
    rw [Pi.mul_apply, chartEquiv_algebraMap, Algebra.algebraMap_eq_smul_one] at h
    have he : θ (coords g) q = AntidiagonalCartan.adjoint Fin.revPerm d (coords g q) :=
      Matrix.ext fun i j => hθ (coords g) i j
    rw [← he]
    exact h
  obtain ⟨V, hV, hup⟩ :=
    AntidiagonalIwasawa.antidiagonalIwasawa (v := vq) (c := d) hd hvi (coords g q) hμ hsim
  have hlift : ∃ k ∈ c.level, coords k = matrixAt q V := by
    refine exists_level_of_integral_isometry c (matrixAt_integral q hV.1) ?_
    funext z
    by_cases hz : z = q
    · subst z
      have he : θ (matrixAt q V) q = AntidiagonalCartan.adjoint Fin.revPerm d V := by
        apply Matrix.ext
        intro i j
        rw [hθ, matrixAt_self]
        rfl
      rw [Pi.mul_apply, matrixAt_self, he, Pi.one_apply]
      exact hV.2
    · rw [Pi.mul_apply, matrixAt_other hz,
        involution_at_eq_one c (matrixAt_other (conjPlace_ne_of_ne (by rwa [hq])) V),
        one_mul, Pi.one_apply]
  obtain ⟨b, hb, hVb⟩ := hlift
  have hVb' : (pointUnit c.charts b : ChartMatrices) = matrixAt q V := hVb
  refine ⟨b, hb, ?_, fun z hz => by rw [hVb, matrixAt_other hz]⟩
  simp only [map_mul, Units.val_mul, Pi.mul_apply]
  rw [hVb', matrixAt_self]
  exact hup

/-- At a split place, a point of the level that is trivial away from the pair of places makes
the coordinate upper triangular. -/
theorem exists_upper_split_place (g : LocalPoints σ p) (q : Places) (hq : conjPlace q ≠ q) :
    ∃ b ∈ c.level, (coords (g * b) q).BlockTriangular id ∧
      ∀ z, z ≠ q → z ≠ conjPlace q → coords b z = 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, one_mem _, fun i => i.elim0, fun z _ _ => by simp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let U := pointUnit c.charts g
  let X : Matrix.GeneralLinearGroup (Fin (m + 1)) (q.1.adicCompletion K) :=
    ⟨U.val q, U.inv q, congrFun U.val_inv q, congrFun U.inv_val q⟩
  let vq : Valuation (q.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  obtain ⟨B, hB, k, hk, hX⟩ := GeneralLinear.Iwasawa.exists_upperTriangular_mul vq X
  have hk' : k ∈ GeneralLinear.Iwasawa.integralRange vq (m + 1) := hk
  obtain ⟨b, hb, hbq, hbrest⟩ := lift_split_level c q hq k⁻¹
    (GeneralLinear.Cartan.entry_mem_of_mem (inv_mem hk'))
    (GeneralLinear.Cartan.entry_mem_of_mem hk')
  refine ⟨b, hb, ?_, hbrest⟩
  have hm : X.val * (k⁻¹).val = B.val := by
    rw [hX, ← Units.val_mul, mul_inv_cancel_right]
  simp only [map_mul, Units.val_mul, Pi.mul_apply, hbq]
  change (X.val * (k⁻¹).val).BlockTriangular id
  rw [hm]
  exact hB

/-- An upper triangular coordinate at `q` forces an upper triangular coordinate at the
conjugate place, by the similitude equation. -/
theorem upper_at_conj (g : LocalPoints σ p) (q : Places)
    (hu : (coords g q).BlockTriangular id) :
    (coords g (conjPlace q)).BlockTriangular id := by
  let z := conjPlace q
  have he : conjPlace z = q := placeConj_placeConj _ _
  have hY : (θ (coords g) z).BlockTriangular id := by
    intro i j hij
    rw [c.involution_eq]
    have hu' : (coords g (conjPlace z)).BlockTriangular id := he ▸ hu
    rw [hu' (show id (Fin.rev i) < id (Fin.rev j) from Fin.rev_lt_rev.mpr hij), map_zero]
  have hprod := congrFun (pointUnit_similitude c.charts g) z
  rw [Pi.mul_apply, chartEquiv_algebraMap, Algebra.algebraMap_eq_smul_one] at hprod
  set μ := FiniteExtension.completionMap p z.1 (g.1.2 : p.adicCompletion ℚ) with hμdef
  have hμ : μ ≠ 0 := (map_ne_zero _).mpr g.1.2.ne_zero
  have h1 : θ (coords g) z * (μ⁻¹ • coords g z) = 1 := by
    have h0 : coords g z * (μ⁻¹ • θ (coords g) z) = 1 := by
      rw [Matrix.mul_smul, hprod, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have h2 := mul_eq_one_comm.mp h0
    rw [Matrix.smul_mul] at h2
    rw [Matrix.mul_smul]
    exact h2
  let _ : Invertible (θ (coords g) z) := invertibleOfRightInverse _ _ h1
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hY
  rw [Matrix.inv_eq_right_inv h1] at hinv
  intro i j hij
  have h3 := hinv hij
  rw [Matrix.smul_apply, smul_eq_mul] at h3
  exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero hμ)

/-- **Iwasawa decomposition** `G = B K` for an unramified chart: every point becomes a point of
the Borel subgroup after right multiplication by a point of the level. -/
theorem exists_mul_mem_borel (g : LocalPoints σ p) : ∃ k ∈ c.level, g * k ∈ c.borel := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨1, one_mem _, fun w i => i.elim0⟩
  suffices h : ∀ s : Finset Places,
      ∃ k ∈ c.level, ∀ q ∈ s, (coords (g * k) q).BlockTriangular id by
    obtain ⟨k, hk, hall⟩ := h Finset.univ
    exact ⟨k, hk, fun w => hall w (Finset.mem_univ w)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q s hqs ih =>
    obtain ⟨k, hk, hs⟩ := ih
    obtain ⟨b, hb, hup, hrest⟩ : ∃ b ∈ c.level, (coords (g * k * b) q).BlockTriangular id ∧
        ∀ z, z ≠ q → z ≠ conjPlace q → coords b z = 1 := by
      by_cases hq : conjPlace q = q
      · obtain ⟨b, hb, hup, hrest⟩ := exists_upper_fixed_place c hn (g * k) q hq
        exact ⟨b, hb, hup, fun z hz _ => hrest z hz⟩
      · exact exists_upper_split_place c (g * k) q hq
    refine ⟨k * b, mul_mem hk hb, fun z hz => ?_⟩
    rw [← mul_assoc]
    by_cases hzq : z = q
    · rw [hzq]
      exact hup
    by_cases hzc : z = conjPlace q
    · rw [hzc]
      exact upper_at_conj c _ q hup
    have hzs : z ∈ s := (Finset.mem_insert.mp hz).resolve_left hzq
    have hbz := hrest z hzq hzc
    simp only [map_mul, Units.val_mul, Pi.mul_apply] at hbz hs ⊢
    rw [hbz, mul_one]
    exact hs z hzs

end Iwasawa

end Langlands.Shimura.KottwitzUnramified.Satake
