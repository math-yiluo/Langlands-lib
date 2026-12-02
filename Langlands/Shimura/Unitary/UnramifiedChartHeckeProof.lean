import Langlands.Shimura.Unitary.UnramifiedChartHeckeStatement
import Langlands.Shimura.LevelHeckeGelfand
import Langlands.Shimura.Unitary.AntidiagonalCartan
import Langlands.Shimura.Unitary.KottwitzTorusLattice
import Langlands.Group.GL.CartanProof

/-! # Commutativity of the Hecke algebra of a standard unramified chart level -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w t

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

private abbrev PlaceMatrix (n : ℕ) (q : FinitePlacesAbove K p) :=
  Matrix (Fin n) (Fin n) (q.1.adicCompletion K)

local notation "Places" => FinitePlacesAbove K p
local notation "ChartMatrices" => MatrixProduct K p n
local notation "conjPlace" => placeConj (E := E) p

variable (c : UnramifiedChart σ p n)

local notation "θ" => transportedInvolution σ c.charts
local notation "coords" => fun g : LocalPoints σ p => (pointUnit c.charts g : ChartMatrices)

private theorem chart_involution_mul (X Y : ChartMatrices) : θ (X * Y) = θ Y * θ X := by
  simp only [transportedInvolution, map_mul, AlgebraInvolution.apply_mul]

private theorem chart_involution_involutive (X : ChartMatrices) : θ (θ X) = X := by
  simp only [transportedInvolution, RingEquiv.symm_apply_apply,
    AlgebraInvolution.apply_apply, RingEquiv.apply_symm_apply]

private theorem chart_involution_one : θ (1 : ChartMatrices) = 1 := by
  simp only [transportedInvolution, map_one, AlgebraInvolution.apply_one]

/-- The point condition in the transported matrix coordinates. -/
private theorem chart_similitude_iff (u : (p.adicCompletion ℚ ⊗[ℚ] A)ˣ)
    (s : (p.adicCompletion ℚ)ˣ) :
    (u, s) ∈ (σ.rationalInvolution.baseChange (p.adicCompletion ℚ)).similitudes ↔
      chartEquiv c.charts (u : p.adicCompletion ℚ ⊗[ℚ] A) *
        θ (chartEquiv c.charts (u : p.adicCompletion ℚ ⊗[ℚ] A)) =
      chartEquiv c.charts (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)
        (s : p.adicCompletion ℚ)) := by
  rw [AlgebraInvolution.mem_similitudes_iff]
  simp only [transportedInvolution, RingEquiv.symm_apply_apply, ← map_mul,
    (chartEquiv c.charts).injective.eq_iff]

private theorem chartPoint_similitude (g : LocalPoints σ p) :
    coords g * θ (coords g) = chartEquiv c.charts
      (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) (g.1.2 : p.adicCompletion ℚ)) :=
  (chart_similitude_iff c g.1.1 g.1.2).mp g.2

/-- Recover a point from a matrix unit and a multiplier satisfying the chart equation. -/
private def pointOfChartUnit (U : ChartMatricesˣ) (s : (p.adicCompletion ℚ)ˣ)
    (h : (U : ChartMatrices) * θ (U : ChartMatrices) = chartEquiv c.charts
      (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) (s : p.adicCompletion ℚ))) :
    LocalPoints σ p :=
  ⟨(Units.map (chartEquiv c.charts).symm.toMonoidHom U, s), by
    refine (chart_similitude_iff c _ _).mpr ?_
    change chartEquiv c.charts ((chartEquiv c.charts).symm (U : ChartMatrices)) *
      θ (chartEquiv c.charts ((chartEquiv c.charts).symm (U : ChartMatrices))) = _
    simpa only [RingEquiv.apply_symm_apply] using h⟩

private theorem pointUnit_pointOfChartUnit (U : ChartMatricesˣ) (s : (p.adicCompletion ℚ)ˣ) (h) :
    pointUnit c.charts (pointOfChartUnit c U s h) = U := by
  apply Units.ext
  exact RingEquiv.apply_symm_apply (chartEquiv c.charts) (U : ChartMatrices)

private theorem chartPoint_ext {g h : LocalPoints σ p}
    (hu : coords g = coords h) (hm : g.1.2 = h.1.2) : g = h :=
  Subtype.ext (Prod.ext (Units.ext ((chartEquiv c.charts).injective hu)) hm)

private theorem chartPoint_mem_level (g : LocalPoints σ p) :
    g ∈ c.level ↔ (pointUnit c.charts g : ChartMatrices) ∈ integralMatrices K p n ∧
      (pointUnit c.charts g).inv ∈ integralMatrices K p n :=
  Iff.rfl

section Transpose

private def matrixTranspose (X : ChartMatrices) : ChartMatrices := fun q => (X q)ᵀ

private theorem matrixTranspose_mul (X Y : ChartMatrices) :
    matrixTranspose (X * Y) = matrixTranspose Y * matrixTranspose X :=
  funext fun q => Matrix.transpose_mul (X q) (Y q)

private theorem matrixTranspose_one : matrixTranspose (1 : ChartMatrices) = 1 :=
  funext fun _ => Matrix.transpose_one

private theorem matrixTranspose_fixed {X : ChartMatrices} (h : ∀ q, (X q).IsDiag) :
    matrixTranspose X = X :=
  funext fun q => (h q).isSymm

private def transposeUnit (U : ChartMatricesˣ) : ChartMatricesˣ where
  val := matrixTranspose U.val
  inv := matrixTranspose U.inv
  val_inv := by rw [← matrixTranspose_mul, U.inv_val, matrixTranspose_one]
  inv_val := by rw [← matrixTranspose_mul, U.val_inv, matrixTranspose_one]

private theorem transpose_involution (X : ChartMatrices) :
    matrixTranspose (θ X) = θ (matrixTranspose X) := by
  funext q
  apply Matrix.ext
  intro i j
  change θ X q j i = θ (matrixTranspose X) q i j
  rw [c.involution_eq, c.involution_eq]
  rfl

private theorem point_similitude_flip (g : LocalPoints σ p) :
    θ (coords g) * coords g = chartEquiv c.charts
      (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) (g.1.2 : p.adicCompletion ℚ)) := by
  let U := pointUnit c.charts g
  let s := chartEquiv c.charts
    (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) (g.1.2 : p.adicCompletion ℚ))
  have hs : Commute s (U : ChartMatrices) := Commute.map
    (Algebra.commutes (g.1.2 : p.adicCompletion ℚ) (g.1.1 : p.adicCompletion ℚ ⊗[ℚ] A))
    (chartEquiv c.charts).toMonoidHom
  have hU : (U : ChartMatrices) * θ (U : ChartMatrices) = s := chartPoint_similitude c g
  change θ (U : ChartMatrices) * (U : ChartMatrices) = s
  calc
    θ (U : ChartMatrices) * (U : ChartMatrices) =
        U.inv * (((U : ChartMatrices) * θ (U : ChartMatrices)) * (U : ChartMatrices)) := by
      rw [← mul_assoc, ← mul_assoc, U.inv_val, one_mul]
    _ = s := by rw [hU, hs.eq, ← mul_assoc, U.inv_val, one_mul]

private theorem transpose_point_eq (g : LocalPoints σ p) :
    matrixTranspose (coords g) * θ (matrixTranspose (coords g)) = chartEquiv c.charts
      (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) (g.1.2 : p.adicCompletion ℚ)) := by
  rw [← transpose_involution, ← matrixTranspose_mul, point_similitude_flip]
  apply matrixTranspose_fixed
  intro q
  rw [chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal]
  exact Matrix.isDiag_diagonal _

/-- Transpose in the chart coordinates, with the original multiplier. -/
private def pointTranspose (g : LocalPoints σ p) : LocalPoints σ p :=
  pointOfChartUnit c (transposeUnit (pointUnit c.charts g)) g.1.2 (transpose_point_eq c g)

private theorem pointUnit_pointTranspose (g : LocalPoints σ p) :
    pointUnit c.charts (pointTranspose c g) = transposeUnit (pointUnit c.charts g) :=
  pointUnit_pointOfChartUnit c _ _ _

private theorem coords_pointTranspose (g : LocalPoints σ p) :
    coords (pointTranspose c g) = matrixTranspose (coords g) :=
  congrArg Units.val (pointUnit_pointTranspose c g)

private theorem pointTranspose_mul (g h : LocalPoints σ p) :
    pointTranspose c (g * h) = pointTranspose c h * pointTranspose c g := by
  apply chartPoint_ext c
  · change coords (pointTranspose c (g * h)) = coords (pointTranspose c h * pointTranspose c g)
    simp only [map_mul, Units.val_mul, coords_pointTranspose, matrixTranspose_mul]
  · change g.1.2 * h.1.2 = h.1.2 * g.1.2
    exact mul_comm _ _

private theorem pointTranspose_involutive (g : LocalPoints σ p) :
    pointTranspose c (pointTranspose c g) = g := by
  refine chartPoint_ext c ?_ rfl
  change coords (pointTranspose c (pointTranspose c g)) = coords g
  rw [coords_pointTranspose, coords_pointTranspose]
  rfl

private theorem pointTranspose_fixed {g : LocalPoints σ p} (h : ∀ q, (coords g q).IsDiag) :
    pointTranspose c g = g := by
  refine chartPoint_ext c ?_ rfl
  change coords (pointTranspose c g) = coords g
  rw [coords_pointTranspose, matrixTranspose_fixed h]

private theorem pointTranspose_mem_level {g : LocalPoints σ p} (hg : g ∈ c.level) :
    pointTranspose c g ∈ c.level := by
  obtain ⟨h, hi⟩ := (chartPoint_mem_level c g).mp hg
  rw [chartPoint_mem_level, pointUnit_pointTranspose]
  exact ⟨fun q i j => h q j i, fun q i j => hi q j i⟩

end Transpose

section LocalOperations

private theorem involution_mem_integral {X : ChartMatrices} (h : X ∈ integralMatrices K p n) :
    θ X ∈ integralMatrices K p n := by
  intro q i j
  rw [c.involution_eq]
  exact c.conj_integer q _ (h _ _ _)

private theorem exists_level_of_integral_isometry {X : ChartMatrices}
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
  let g := pointOfChartUnit c U 1 hU
  have hg : pointUnit c.charts g = U := pointUnit_pointOfChartUnit c _ _ _
  refine ⟨g, ?_, congrArg Units.val hg⟩
  rw [chartPoint_mem_level, hg]
  exact ⟨hint, involution_mem_integral c hint⟩

/-- Insert a matrix at one place, using the identity elsewhere. -/
private def matrixAt (q : Places) (X : PlaceMatrix n q) : ChartMatrices := by
  classical
  exact Pi.mulSingle q X

@[simp] private theorem matrixAt_self (q : Places) (X : PlaceMatrix n q) : matrixAt q X q = X := by
  classical
  simp [matrixAt]

private theorem matrixAt_other {q z : Places} (h : z ≠ q) (X : PlaceMatrix n q) :
    matrixAt q X z = 1 := by
  classical
  simp [matrixAt, Pi.mulSingle, Function.update_of_ne h]

private theorem matrixAt_integral (q : Places) {X : PlaceMatrix n q}
    (h : ∀ i j, X i j ∈ q.1.adicCompletionIntegers K) : matrixAt q X ∈ integralMatrices K p n := by
  intro z i j
  by_cases hz : z = q
  · subst z
    rw [matrixAt_self]
    exact h i j
  · rw [matrixAt_other hz]
    exact (one_mem (integralMatrices K p n) : (1 : ChartMatrices) ∈ integralMatrices K p n) z i j

private theorem involution_at_eq_one {X : ChartMatrices} {q : Places} (h : X (conjPlace q) = 1) :
    θ X q = 1 := by
  apply Matrix.ext
  intro i j
  rw [c.involution_eq, h]
  simp [Matrix.one_apply, Fin.rev_injective.eq_iff, eq_comm, apply_ite (c.conj q)]

/-- Being diagonal at one place forces diagonality at its conjugate. -/
private theorem diagonal_at_conj (g : LocalPoints σ p) (q : Places)
    (hd : (coords g q).IsDiag) : (coords g (conjPlace q)).IsDiag := by
  let z := conjPlace q
  have hD : (θ (coords g) z).IsDiag := by
    intro i j hij
    rw [c.involution_eq]
    have he : conjPlace z = q := placeConj_placeConj _ _
    have hd' : (coords g (conjPlace z)).IsDiag := he ▸ hd
    rw [hd' (Fin.rev_injective.ne hij.symm), map_zero]
  have hprod := congrFun (chartPoint_similitude c g) z
  simp only [Pi.mul_apply, chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal] at hprod
  rw [← hD.diagonal_diag] at hprod
  have hz (i j : Fin n) := congrArg (fun M : PlaceMatrix n z => M i j) hprod
  have hne (j : Fin n) : (θ (coords g) z).diag j ≠ 0 := by
    have he := hz j j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at he
    change coords g z j j * (θ (coords g) z).diag j =
      FiniteExtension.completionMap p z.1 (g.1.2 : p.adicCompletion ℚ) at he
    have h : coords g z j j * (θ (coords g) z).diag j ≠ 0 := by
      rw [he]
      exact (map_ne_zero _).mpr g.1.2.ne_zero
    exact right_ne_zero_of_mul h
  intro i j hij
  have he := hz i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij] at he
  exact (mul_eq_zero.mp he).resolve_right (hne j)

/-- Identify the source completion of a chart map with its target at a fixed place. -/
private def transferHom {q z : Places} (e : z = q)
    (f : z.1.adicCompletion K →+* q.1.adicCompletion K) :
    q.1.adicCompletion K →+* q.1.adicCompletion K := by
  subst z
  exact f

private theorem transferHom_apply {q z : Places} (e : z = q)
    (f : z.1.adicCompletion K →+* q.1.adicCompletion K) (X : ChartMatrices) (i j : Fin n) :
    transferHom e f (X q i j) = f (X z i j) := by
  subst z
  rfl

private theorem transferHom_integral {q z : Places} (e : z = q)
    (f : z.1.adicCompletion K →+* q.1.adicCompletion K)
    (hf : ∀ x, x ∈ z.1.adicCompletionIntegers K → f x ∈ q.1.adicCompletionIntegers K) :
    ∀ x, x ∈ q.1.adicCompletionIntegers K → transferHom e f x ∈ q.1.adicCompletionIntegers K := by
  subst z
  exact hf

private theorem conjPlace_ne_of_ne {q z : Places} (h : z ≠ conjPlace q) : conjPlace z ≠ q := by
  intro h'
  apply h
  rw [← h', placeConj_placeConj]

private theorem rev_fixed_unique (i j : Fin n) (hi : i.rev = i) (hj : j.rev = j) : i = j := by
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  rw [Fin.val_rev] at hi' hj'
  exact Fin.ext (by omega)

/-- Diagonalize at a fixed place by integral isometries supported there. -/
private theorem reduce_fixed_place (hn : n ≠ 0) (g : LocalPoints σ p) (q : Places)
    (hq : conjPlace q = q) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, (coords (a * g * b) q).IsDiag ∧
      ∀ z, z ≠ q → coords a z = 1 ∧ coords b z = 1 := by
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
    have h := congrFun (chartPoint_similitude c g) q
    rw [Pi.mul_apply, chartEquiv_algebraMap, Algebra.algebraMap_eq_smul_one] at h
    have he : θ (coords g) q = AntidiagonalCartan.adjoint Fin.revPerm d (coords g q) :=
      Matrix.ext fun i j => hθ (coords g) i j
    rw [← he]
    exact h
  obtain ⟨U, V, hU, hV, hdiag⟩ :=
    AntidiagonalCartan.antidiagonalCartan (v := vq) (r := Fin.revPerm) (c := d)
      Fin.rev_rev rev_fixed_unique hd hvi (coords g q) μ hμ hsim
  have lift (W : PlaceMatrix n q) (hW : AntidiagonalCartan.IntegralIsometry vq Fin.revPerm d W) :
      ∃ k ∈ c.level, coords k = matrixAt q W := by
    refine exists_level_of_integral_isometry c (matrixAt_integral q hW.1) ?_
    funext z
    by_cases hz : z = q
    · subst z
      have he : θ (matrixAt q W) q = AntidiagonalCartan.adjoint Fin.revPerm d W := by
        apply Matrix.ext
        intro i j
        rw [hθ, matrixAt_self]
        rfl
      rw [Pi.mul_apply, matrixAt_self, he, Pi.one_apply]
      exact hW.2
    · rw [Pi.mul_apply, matrixAt_other hz,
        involution_at_eq_one c (matrixAt_other (conjPlace_ne_of_ne (by rwa [hq])) W),
        one_mul, Pi.one_apply]
  obtain ⟨a, ha, hUa⟩ := lift U hU
  obtain ⟨b, hb, hVb⟩ := lift V hV
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · simp only [map_mul, Units.val_mul, Pi.mul_apply]
    simpa only [hUa, hVb, matrixAt_self] using hdiag
  · intro z hz
    rw [hUa, hVb, matrixAt_other hz, matrixAt_other hz]
    exact ⟨rfl, rfl⟩

/-- At a split pair, extend an integral matrix at `q` to an integral isometry
by taking its inverse adjoint at the conjugate place. -/
private theorem lift_split_level (q : Places) (hq : conjPlace q ≠ q)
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

private theorem primeUnit_uniformizing (q : Places)
    (hq : q.1.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    GeneralLinear.Iwasawa.IsUniformizingElement
      (Valued.v : Valuation (q.1.adicCompletion K) ℤᵐ⁰) (primeUnit p q) := by
  have hv : Valued.v ((primeUnit p q : (q.1.adicCompletion K)ˣ) : q.1.adicCompletion K) =
      WithZero.exp (-1 : ℤ) := valued_residuePrime_place q hq
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hv, WithZero.exp_lt_one_iff]
    decide
  · obtain ⟨z, hz, _⟩ := exists_valued_eq q hq hy
    refine ⟨z, ?_⟩
    rw [hz, hv, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]

/-- Apply the general linear Cartan decomposition at a split place. -/
private theorem reduce_split_place (hp : IsUnramifiedAt p K) (g : LocalPoints σ p) (q : Places)
    (hq : conjPlace q ≠ q) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, (coords (a * g * b) q).IsDiag ∧
      ∀ z, z ≠ q → z ≠ conjPlace q → coords a z = 1 ∧ coords b z = 1 := by
  let U := pointUnit c.charts g
  let X : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K) :=
    ⟨U.val q, U.inv q, congrFun U.val_inv q, congrFun U.inv_val q⟩
  let vq : Valuation (q.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hπ : GeneralLinear.Iwasawa.IsUniformizingElement vq (primeUnit p q) :=
    primeUnit_uniformizing q (hp q)
  obtain ⟨lam, -, k₁, hk₁, k₂, hk₂, hX⟩ := GeneralLinear.Cartan.exists_cartan hπ n X
  have lift (k : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K))
      (hk : k ∈ GeneralLinear.Iwasawa.integralRange vq n) :=
    lift_split_level c q hq k (GeneralLinear.Cartan.entry_mem_of_mem hk)
      (GeneralLinear.Cartan.entry_mem_of_mem (inv_mem hk))
  obtain ⟨a, ha, haq, harest⟩ := lift k₁⁻¹ (inv_mem hk₁)
  obtain ⟨b, hb, hbq, hbrest⟩ := lift k₂⁻¹ (inv_mem hk₂)
  refine ⟨a, ha, b, hb, ?_, fun z hz hzc => ⟨harest z hz hzc, hbrest z hz hzc⟩⟩
  have he : k₁⁻¹ * X * k₂⁻¹ = GeneralLinear.Iwasawa.torus (primeUnit p q) lam := by
    rw [hX]
    group
  have hm := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K) => M.val) he
  simp only [Units.val_mul, GeneralLinear.Iwasawa.torus_val] at hm
  simp only [map_mul, Units.val_mul, Pi.mul_apply, haq, hbq]
  change ((k₁⁻¹).val * X.val * (k₂⁻¹).val).IsDiag
  rw [hm]
  exact Matrix.isDiag_diagonal _

/-- Diagonalize over all conjugation orbits, with two factors in the chart level. -/
private theorem exists_diagonal_in_double_coset (hp : IsUnramifiedAt p K) (g : LocalPoints σ p) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, ∀ q, (coords (a * g * b) q).IsDiag := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨1, one_mem _, 1, one_mem _, fun _ i => i.elim0⟩
  suffices reduce : ∀ s : Finset Places, (∀ q, conjPlace q ∈ s ↔ q ∈ s) →
      ∀ g : LocalPoints σ p, (∀ q ∉ s, (coords g q).IsDiag) →
        ∃ a ∈ c.level, ∃ b ∈ c.level, ∀ q, (coords (a * g * b) q).IsDiag by
    exact reduce Finset.univ (fun _ => by simp) g (fun q h => (h (Finset.mem_univ q)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs g hg
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hqs⟩
    · refine ⟨1, one_mem _, 1, one_mem _, fun q => ?_⟩
      simpa only [one_mul, mul_one] using hg q (Finset.notMem_empty q)
    have hstep : ∃ a ∈ c.level, ∃ b ∈ c.level, (coords (a * g * b) q).IsDiag ∧
        ∀ z, z ≠ q → z ≠ conjPlace q → coords a z = 1 ∧ coords b z = 1 := by
      by_cases hq : conjPlace q = q
      · obtain ⟨a, ha, b, hb, hdiag, hrest⟩ := reduce_fixed_place c hn g q hq
        exact ⟨a, ha, b, hb, hdiag, fun z hz _ => hrest z hz⟩
      · exact reduce_split_place c hp g q hq
    obtain ⟨a, ha, b, hb, hdiag, hrest⟩ := hstep
    let s' := (s.erase q).erase (conjPlace q)
    have hs' : s' ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hqs)
    have hrev : Function.Involutive (conjPlace : Places → Places) := placeConj_placeConj _
    have hstab (z : Places) : conjPlace z ∈ s' ↔ z ∈ s' := by
      have he : conjPlace z = q ↔ z = conjPlace q :=
        ⟨fun h => by rw [← h, hrev z], fun h => by rw [h, hrev q]⟩
      simp only [s', Finset.mem_erase, ne_eq, hrev.injective.eq_iff, he, hs]
      tauto
    have hdiag' (z : Places) (hz : z ∉ s') : (coords (a * g * b) z).IsDiag := by
      by_cases hzq : z = q
      · rwa [hzq]
      by_cases hzc : z = conjPlace q
      · rw [hzc]
        exact diagonal_at_conj c (a * g * b) q hdiag
      have hzs : z ∉ s := fun h => hz (by simp [s', hzq, hzc, h])
      obtain ⟨haz, hbz⟩ := hrest z hzq hzc
      simp only [map_mul, Units.val_mul, Pi.mul_apply, haz, hbz, one_mul, mul_one]
      exact hg z hzs
    obtain ⟨a', ha', b', hb', hdone⟩ := ih s' hs' hstab (a * g * b) hdiag'
    exact ⟨a' * a, mul_mem ha' ha, b * b', mul_mem hb hb', by simpa only [mul_assoc] using hdone⟩

private theorem pointTranspose_doubleCoset (hp : IsUnramifiedAt p K) (g : LocalPoints σ p) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, pointTranspose c g = a * g * b := by
  obtain ⟨a, ha, b, hb, hdiag⟩ := exists_diagonal_in_double_coset c hp g
  have hfix := pointTranspose_fixed c hdiag
  rw [pointTranspose_mul, pointTranspose_mul, ← mul_assoc] at hfix
  refine ⟨(pointTranspose c b)⁻¹ * a, mul_mem (inv_mem (pointTranspose_mem_level c hb)) ha,
    b * (pointTranspose c a)⁻¹, mul_mem hb (inv_mem (pointTranspose_mem_level c ha)), ?_⟩
  calc
    pointTranspose c g = (pointTranspose c b)⁻¹ *
        (pointTranspose c b * pointTranspose c g * pointTranspose c a) *
        (pointTranspose c a)⁻¹ := by group
    _ = _ := by rw [hfix]; group

end LocalOperations

/-- The chart level has commutative coset convolution over every commutative ring. -/
theorem unramifiedChartHeckeCommutative (σ : SecondKindInvolution E K A) (n : ℕ) :
    UnramifiedChartHeckeCommutativeStatement.{u, v, w, t} σ n := by
  intro p hp c R _ a b
  exact LevelHecke.LevelHeckeAlgebra.mul_comm_of_antiInvolution (R := R) (L := c.level)
    (pointTranspose c) (pointTranspose_mul c) (pointTranspose_involutive c)
    (fun _ hg => pointTranspose_mem_level c hg) (pointTranspose_doubleCoset c hp) a b

end Langlands.Shimura.KottwitzUnramified
