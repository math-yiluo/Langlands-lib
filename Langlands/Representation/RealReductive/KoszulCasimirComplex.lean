import Langlands.Representation.RealReductive.KoszulKMatrix
import Langlands.Representation.RealReductive.CasimirTensorInvariance
import Langlands.Algebra.CliffordWignerIdentity
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Koszul–Casimir operators on `W ⊗ Λ 𝔤_ℂ^*` as matrices over the operators of `C_c^∞(G)`

For a complex vector space `W` with a Lie algebra action `π` of `𝔤_ℂ`, this file writes the
Koszul differential `d` and the Casimir homotopy `H` of `C_c^∞(G) ⊗ W ⊗ Λ 𝔤_ℂ^*` as square
matrices, indexed by a tensor product basis of `W ⊗ Λ 𝔤_ℂ^*`, with entries in the operators
`Module.End ℂ R.smoothTestFunctions`:

* `d = ∑ⱼ α(eⱼ) ε(eʲ) + d_Λ` with `α(x) = x ⊗ 1 + 1 ⊗ π(x)` (`koszulD`),
* `H = ∑ₐ sₐ β(1 ⊗ Yₐ) ι(1 ⊗ Yₐ)` with `β(x) = x ⊗ 1 - 1 ⊗ π(x)` (`koszulH`),

where `x ∈ 𝔤_ℂ` acts on `C_c^∞(G)` by `envelopingTestAction` and `(Yₐ, sₐ)` is an adapted basis of
a Casimir form. It proves Wigner's identity `d H + H d = Ω ⊗ 1 - w` when the Casimir element
acts on `W` by `w` (`koszulD_mul_koszulH_add`) and Cartan's formula
`ι(x) d + d ι(x) = α(x) + λ(x)` (`koszulContr_mul_koszulD_add`). The general part, in the
namespace `Langlands.CliffordWigner`, defines `koszulDOp` and `koszulHOp` in an arbitrary
complex algebra and proves the supertrace identity `casimir_supertrace_eq`: from `d H + H d =
t - w` and the compatibilities of a projection `P`, a grading `Γ` and a twist `Θ`, the element
`t τ - w τ` with `τ = ∑ᵢ (Γ P Θ)ᵢᵢ` is a sum of twisted commutators.
-/

noncomputable section

open scoped TensorProduct
open Langlands.CliffordWigner

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

/-- A diagonal matrix with constant diagonal commutes with a matrix of scalars. -/
theorem commute_diagonal_map_algebraMap {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒜 : Type*}
    [Ring 𝒜] [Algebra ℂ 𝒜] (t : 𝒜) (M : Matrix ι ι ℂ) :
    Commute (Matrix.diagonal fun _ : ι => t) (M.map (algebraMap ℂ 𝒜)) := by
  change _ * _ = _ * _
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Algebra.commutes]

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.CliffordWigner

/-! ## Generic identities for the Koszul operators -/

section KoszulAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {ext : Module.Dual ℂ L →ₗ[ℂ] A} {con : L →ₗ[ℂ] A} {κ : Type*} [Fintype κ]
  (e : Module.Basis κ ℂ L)

/-- **The Wigner identity for `α = T + M`, `β = T - M`**: if `T` and `M` commute with the
`ε`'s and `ι`'s and with each other and are Lie algebra maps, and `(a, b)` is an invariant
symmetric tensor, then `d_α H_β + H_β d_α = ∑ₗ T(aₗ) T(bₗ) - ∑ₗ M(aₗ) M(bₗ)`. -/
theorem dOp_add_mul_hOp_sub_add (h : IsCAR ext con) {T M : L →ₗ[ℂ] A}
    (hT : ∀ x, CommutesCAR ext con (T x)) (hM : ∀ x, CommutesCAR ext con (M x))
    (hTM : ∀ x y, Commute (T x) (M y))
    (hTl : ∀ x y, T x * T y - T y * T x = T ⁅x, y⁆)
    (hMl : ∀ x y, M x * M y - M y * M x = M ⁅x, y⁆)
    {μ : Type*} [Fintype μ] (a b : μ → L)
    (hinv : ∀ x : L, ∑ l, (⁅x, a l⁆ ⊗ₜ[ℂ] b l + a l ⊗ₜ[ℂ] ⁅x, b l⁆) = 0)
    (hsym : ∑ l, a l ⊗ₜ[ℂ] b l = ∑ l, b l ⊗ₜ[ℂ] a l) {tT tM : A}
    (hTT : ∑ l, T (a l) * T (b l) = tT) (hMM : ∑ l, M (a l) * M (b l) = tM) :
    dOp ext con e (T + M) * hOp con (T - M) a b + hOp con (T - M) a b * dOp ext con e (T + M) =
      tT - tM := by
  have hα : ∀ y, CommutesCAR ext con ((T + M) y) := fun y =>
    ⟨fun φ => ((hT y).1 φ).add_left ((hM y).1 φ), fun x => ((hT y).2 x).add_left ((hM y).2 x)⟩
  have hβ : ∀ y, CommutesCAR ext con ((T - M) y) := fun y =>
    ⟨fun φ => ((hT y).1 φ).sub_left ((hM y).1 φ), fun x => ((hT y).2 x).sub_left ((hM y).2 x)⟩
  have hαβ : ∀ x y, (T + M) x * (T - M) y - (T - M) y * (T + M) x = (T - M) ⁅x, y⁆ := by
    intro x y
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    rw [← hTl, ← hMl, add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, (hTM x y).eq,
      ← (hTM y x).eq]
    abel
  rw [dOp_mul_hOp_add e h hα hβ hαβ a b hinv]
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  rw [sum_sub_mul_add_eq T M hTM a b hsym, Finset.sum_sub_distrib, hTT, hMM]

/-- **An odd element anticommutes with `d`**: if `U` anticommutes with the `ε(φ)` and `ι(x)` and
commutes with the `α(x)`, then `U d_α = -(d_α U)`. -/
theorem mul_dOp_eq_neg (U : A) (hext : ∀ φ, U * ext φ = -(ext φ * U))
    (hcon : ∀ x, U * con x = -(con x * U)) (α : L →ₗ[ℂ] A) (hα : ∀ x, U * α x = α x * U) :
    U * dOp ext con e α = -(dOp ext con e α * U) := by
  have hlam : ∀ x, U * lam ext con e x = lam ext con e x * U := by
    intro x
    simp only [lam_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hext, neg_mul, mul_assoc, hcon, mul_neg, neg_neg, ← mul_assoc]
  have h2 : ∀ j, U * (ext (e.coord j) * lam ext con e (e j)) =
      -(ext (e.coord j) * lam ext con e (e j) * U) := by
    intro j
    rw [← mul_assoc, hext, neg_mul, mul_assoc, hlam, ← mul_assoc]
  have hd : U * dLam ext con e = -(dLam ext con e * U) := by
    rw [dLam, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_neg_distrib, smul_neg]
  have h1 : ∀ j, U * (α (e j) * ext (e.coord j)) = -(α (e j) * ext (e.coord j) * U) := by
    intro j
    rw [← mul_assoc, hα, mul_assoc, hext, mul_neg, ← mul_assoc]
  rw [dOp, mul_add, add_mul, hd, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_neg_distrib, neg_add]

/-- Algebra homomorphisms carry `d_α` to `d_{f ∘ α}` for `f ∘ ε`, `f ∘ ι`. -/
theorem map_dOp {A' : Type*} [Ring A'] [Algebra ℂ A'] (f : A →ₐ[ℂ] A') (α : L →ₗ[ℂ] A) :
    f (dOp ext con e α) =
      dOp (f.toLinearMap ∘ₗ ext) (f.toLinearMap ∘ₗ con) e (f.toLinearMap ∘ₗ α) := by
  simp only [dOp, dLam, lam_apply, map_add, map_sum, map_mul, map_smul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]

end KoszulAlgebra

section KoszulOperators

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- **The Koszul differential** `d = d_{T + M}` for the tensor product action `T + M`. -/
def koszulDOp (ext : Module.Dual ℂ L →ₗ[ℂ] A) (con : L →ₗ[ℂ] A) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℂ L) (T M : L →ₗ[ℂ] A) : A :=
  dOp ext con e (T + M)

/-- **The Casimir homotopy** `H = H_{T - M} = ∑ₗ (T - M)(bₗ) ι(aₗ)`. -/
def koszulHOp (con : L →ₗ[ℂ] A) (T M : L →ₗ[ℂ] A) {μ : Type*} [Fintype μ] (a b : μ → L) : A :=
  hOp con (T - M) a b

end KoszulOperators

section MatrixSupertrace

variable {R : Type*} [Ring R] {n : Type*} [Fintype n]

/-- **Twisted supertrace of an anticommutator, matrix grading.** If `Γ a = -(a Γ)` and
`a Θ = Θ σ(a)` for an involution `σ` of `R`, then `∑ᵢ (Γ (a b + b a) Θ)ᵢᵢ` is minus the sum of
the twisted commutators `σ(x) y - y x` with `x = σ(a_{ij})`, `y = (Γ b Θ)_{ji}`. -/
theorem supertrace_anticomm_matrix_eq (σ : R → R) (hσ : ∀ r, σ (σ r) = r)
    (Γ a b Θ : Matrix n n R) (hodd : Γ * a = -(a * Γ)) (hΘ : a * Θ = Θ * a.map σ) :
    ∑ i, (Γ * (a * b + b * a) * Θ) i i =
      -∑ i, ∑ j, (σ (σ (a i j)) * (Γ * b * Θ) j i - (Γ * b * Θ) j i * σ (a i j)) := by
  have h1 : Γ * (a * b) * Θ = -(a * (Γ * b * Θ)) := by
    rw [← Matrix.mul_assoc Γ a b, hodd]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have h2 : Γ * (b * a) * Θ = Γ * b * Θ * a.map σ := by
    simp only [Matrix.mul_assoc]
    rw [hΘ]
  have hc : ∑ i, ∑ j, (Γ * b * Θ) i j * σ (a j i) = ∑ i, ∑ j, (Γ * b * Θ) j i * σ (a i j) :=
    Finset.sum_comm
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  set y := Γ * b * Θ
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.map_apply, hσ,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib, neg_sub, hc]
  abel

variable [Algebra ℂ R] [DecidableEq n]

/-- **The supertrace of the Casimir relation.** Let `d`, `H` with `d H + H d = t - w`, a
projection-like `P` with `P d P = d P`, `P H P = H P`, a scalar grading `Γ` with `Γ d = -(d Γ)`,
`Γ P = P Γ`, and `Θ` with `Θ² = 1`, `Θ d = σ(d) Θ`, `Θ P = σ(P) Θ`. Then with `τ = ∑ᵢ (Γ P Θ)ᵢᵢ`,
`t τ - w τ = -∑ (σ(x) y - y x)` for `x = σ((d P)_{ij})`, `y = (Γ H P Θ)_{ji}`. -/
theorem casimir_supertrace_eq (σ : R →+* R) (hσ : ∀ r, σ (σ r) = r) (Γ0 : Matrix n n ℂ)
    (d H P Θ : Matrix n n R) (t : R) (w : ℂ)
    (hdH : d * H + H * d = Matrix.scalar n t - algebraMap ℂ (Matrix n n R) w)
    (hPd : P * (d * P) = d * P) (hPH : P * (H * P) = H * P)
    (hΓd : Γ0.map (algebraMap ℂ R) * d = -(d * Γ0.map (algebraMap ℂ R)))
    (hΓP : Γ0.map (algebraMap ℂ R) * P = P * Γ0.map (algebraMap ℂ R))
    (hΘ2 : Θ * Θ = 1) (hΘd : Θ * d = d.map σ * Θ) (hΘP : Θ * P = P.map σ * Θ) :
    t * ∑ i, (Γ0.map (algebraMap ℂ R) * P * Θ) i i -
        w • ∑ i, (Γ0.map (algebraMap ℂ R) * P * Θ) i i =
      -∑ i, ∑ j, (σ (σ ((d * P) i j)) * (Γ0.map (algebraMap ℂ R) * (H * P) * Θ) j i -
        (Γ0.map (algebraMap ℂ R) * (H * P) * Θ) j i * σ ((d * P) i j)) := by
  set Γ := Γ0.map (algebraMap ℂ R) with hΓ
  have hodd : Γ * (d * P) = -(d * P * Γ) := by
    rw [← Matrix.mul_assoc, hΓd, Matrix.neg_mul, Matrix.mul_assoc, hΓP, ← Matrix.mul_assoc]
  have e1 : d.map σ = Θ * d * Θ := by
    rw [hΘd, Matrix.mul_assoc, hΘ2, Matrix.mul_one]
  have e2 : P.map σ = Θ * P * Θ := by
    rw [hΘP, Matrix.mul_assoc, hΘ2, Matrix.mul_one]
  have hΘa : d * P * Θ = Θ * (d * P).map σ := by
    rw [Matrix.map_mul, e1, e2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Θ Θ, hΘ2, Matrix.one_mul, ← Matrix.mul_assoc Θ Θ, hΘ2, Matrix.one_mul]
  have hab : d * P * (H * P) + H * P * (d * P) = Matrix.scalar n t * P - w • P := by
    rw [Matrix.mul_assoc d, hPH, Matrix.mul_assoc H, hPd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.add_mul, hdH, Matrix.sub_mul, ← Algebra.smul_def]
  have hcomm : Γ * Matrix.scalar n t = Matrix.scalar n t * Γ := by
    rw [Matrix.scalar_apply]
    exact (Langlands.RealReductive.RealReductiveGroup.commute_diagonal_map_algebraMap t Γ0).eq.symm
  rw [← supertrace_anticomm_matrix_eq σ hσ Γ (d * P) (H * P) Θ hodd hΘa, hab, Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.mul_assoc Γ (Matrix.scalar n t), hcomm, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc, Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply,
    Matrix.diagonal_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.smul_sum]

end MatrixSupertrace

end Langlands.CliffordWigner

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## Scalar matrices and the diagonal action of `𝔤_ℂ` -/

section Scalar

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Operators of `V` as scalar matrices**: the matrix of `f` in the basis `b`, with entries
in `ℂ ⊆ End(C_c^∞(G))`. -/
def testScalar (b : Module.Basis ι ℂ V) :
    Module.End ℂ V →ₐ[ℂ] Matrix ι ι (Module.End ℂ R.smoothTestFunctions) :=
  (Algebra.ofId ℂ (Module.End ℂ R.smoothTestFunctions)).mapMatrix.comp
    (LinearMap.toMatrixAlgEquiv b).toAlgHom

theorem testScalar_apply (b : Module.Basis ι ℂ V) (f : Module.End ℂ V) :
    R.testScalar b f =
      (LinearMap.toMatrix b b f).map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) :=
  rfl

variable (ι) in
/-- **The diagonal action of `𝔤_ℂ`**: `x ↦ diag(x, …, x)`, `x` acting on `C_c^∞(G)` by
`envelopingTestAction`. -/
def testDiagonal :=
  ((Matrix.scalarAlgHom ι ℂ).comp R.envelopingTestAction).toLinearMap ∘ₗ
    (UniversalEnvelopingAlgebra.ι ℂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ _).toLinearMap

theorem testDiagonal_eq_scalar (x : R.complexLieAlgebra) :
    R.testDiagonal ι x =
      Matrix.scalar ι (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ x)) := by
  simp only [testDiagonal, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Matrix.scalarAlgHom_apply, LieHom.coe_toLinearMap]

theorem testDiagonal_apply (x : R.complexLieAlgebra) :
    R.testDiagonal ι x =
      Matrix.diagonal fun _ => R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ x) := by
  rw [testDiagonal_eq_scalar, Matrix.scalar_apply]

theorem commute_testDiagonal_testScalar (b : Module.Basis ι ℂ V) (x : R.complexLieAlgebra)
    (f : Module.End ℂ V) : Commute (R.testDiagonal ι x) (R.testScalar b f) := by
  have h := commute_diagonal_map_algebraMap (ι := ι)
    (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ x)) (LinearMap.toMatrix b b f)
  rw [← testDiagonal_apply, ← testScalar_apply] at h
  exact h

theorem testDiagonal_lie (x y : R.complexLieAlgebra) :
    R.testDiagonal ι x * R.testDiagonal ι y - R.testDiagonal ι y * R.testDiagonal ι x =
      R.testDiagonal ι ⁅x, y⁆ := by
  simp only [testDiagonal_apply, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul]
  · exact sub_zero 0

end Scalar

/-! ## The operators of the Koszul complex -/

section Koszul

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ιW ιΛ : Type*} [Fintype ιW] [DecidableEq ιW]
  [Fintype ιΛ] [DecidableEq ιΛ] (bW : Module.Basis ιW ℂ W)
  (bΛ : Module.Basis ιΛ ℂ (DualExterior R.complexLieAlgebra))

/-- **Operators of `Λ 𝔤_ℂ^*` acting on `W ⊗ Λ 𝔤_ℂ^*`**: `f ↦ 1 ⊗ f` in the basis `bW ⊗ bΛ`, with
scalar entries. -/
def koszulExterior :
    Module.End ℂ (DualExterior R.complexLieAlgebra) →ₐ[ℂ]
      Matrix (ιW × ιΛ) (ιW × ιΛ) (Module.End ℂ R.smoothTestFunctions) :=
  (R.testScalar (bW.tensorProduct bΛ)).comp (Module.End.lTensorAlgHom ℂ _ W)

/-- **Operators of `W` acting on `W ⊗ Λ 𝔤_ℂ^*`**: `f ↦ f ⊗ 1` in the basis `bW ⊗ bΛ`, with scalar
entries. -/
def koszulModule :
    Module.End ℂ W →ₐ[ℂ] Matrix (ιW × ιΛ) (ιW × ιΛ) (Module.End ℂ R.smoothTestFunctions) :=
  (R.testScalar (bW.tensorProduct bΛ)).comp (Module.End.rTensorAlgHom ℂ W _)

theorem koszulExterior_apply (f : Module.End ℂ (DualExterior R.complexLieAlgebra)) :
    R.koszulExterior bW bΛ f = R.testScalar (bW.tensorProduct bΛ) (f.lTensor W) :=
  rfl

theorem koszulModule_apply (f : Module.End ℂ W) :
    R.koszulModule bW bΛ f = R.testScalar (bW.tensorProduct bΛ) (f.rTensor _) :=
  rfl

theorem commute_koszulModule_koszulExterior (f : Module.End ℂ W)
    (g : Module.End ℂ (DualExterior R.complexLieAlgebra)) :
    Commute (R.koszulModule bW bΛ f) (R.koszulExterior bW bΛ g) := by
  have h : Commute (f.rTensor (DualExterior R.complexLieAlgebra)) (g.lTensor W) := by
    change _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  have h' := h.map (R.testScalar (bW.tensorProduct bΛ))
  rw [← koszulModule_apply, ← koszulExterior_apply] at h'
  exact h'

theorem commute_testDiagonal_koszulExterior (x : R.complexLieAlgebra)
    (f : Module.End ℂ (DualExterior R.complexLieAlgebra)) :
    Commute (R.testDiagonal (ιW × ιΛ) x) (R.koszulExterior bW bΛ f) := by
  have h := R.commute_testDiagonal_testScalar (bW.tensorProduct bΛ) x (f.lTensor W)
  rw [← koszulExterior_apply] at h
  exact h

theorem commute_testDiagonal_koszulModule (x : R.complexLieAlgebra) (f : Module.End ℂ W) :
    Commute (R.testDiagonal (ιW × ιΛ) x) (R.koszulModule bW bΛ f) := by
  have h := R.commute_testDiagonal_testScalar (bW.tensorProduct bΛ) x (f.rTensor _)
  rw [← koszulModule_apply] at h
  exact h

/-- **Exterior multiplication** `ε(φ)` on `W ⊗ Λ 𝔤_ℂ^*`. -/
def koszulExt :=
  (R.koszulExterior bW bΛ).toLinearMap ∘ₗ extMul R.complexLieAlgebra

/-- **Contraction** `ι(x)` on `W ⊗ Λ 𝔤_ℂ^*`. -/
def koszulContr :=
  (R.koszulExterior bW bΛ).toLinearMap ∘ₗ contr R.complexLieAlgebra

theorem koszulExt_apply (φ : Module.Dual ℂ R.complexLieAlgebra) :
    R.koszulExt bW bΛ φ = R.koszulExterior bW bΛ (extMul R.complexLieAlgebra φ) :=
  rfl

theorem koszulContr_apply (x : R.complexLieAlgebra) :
    R.koszulContr bW bΛ x = R.koszulExterior bW bΛ (contr R.complexLieAlgebra x) :=
  rfl

local notation "𝕄" => Matrix (ιW × ιΛ) (ιW × ιΛ) (Module.End ℂ R.smoothTestFunctions)

/-- The canonical anticommutation relations for `ε` and `ι` on `W ⊗ Λ 𝔤_ℂ^*`. -/
theorem isCAR_koszul :
    IsCAR (M := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) := by
  unfold koszulExt koszulContr
  exact (isCAR_extMul_contr (L := R.complexLieAlgebra)).map _

theorem commutesCAR_of_commute {a : 𝕄} (ha : ∀ f, Commute a (R.koszulExterior bW bΛ f)) :
    CommutesCAR (M := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) a :=
  ⟨fun _ => ha _, fun _ => ha _⟩

theorem lam_koszul {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra)
    (x : R.complexLieAlgebra) :
    lam (L := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) e x =
      R.koszulExterior bW bΛ (lam (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra) e x) := by
  simp only [lam_apply, map_sum, map_mul, koszulExt_apply, koszulContr_apply]

variable (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- `x ↦ 1 ⊗ π(x)` on `W ⊗ Λ 𝔤_ℂ^*`. -/
def koszulModuleAction :=
  (R.koszulModule bW bΛ).toLinearMap ∘ₗ π.toLinearMap

theorem koszulModuleAction_apply (x : R.complexLieAlgebra) :
    R.koszulModuleAction bW bΛ π x = R.koszulModule bW bΛ (π x) :=
  rfl

/-- **The Koszul differential** of `C_c^∞(G) ⊗ W ⊗ Λ 𝔤_ℂ^*`:
`d = ∑ⱼ α(eⱼ) ε(eʲ) + d_Λ` with `α(x) = x ⊗ 1 + 1 ⊗ π(x)`. -/
def koszulD {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ R.complexLieAlgebra) : 𝕄 :=
  koszulDOp (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ) e (R.testDiagonal _)
    (R.koszulModuleAction bW bΛ π)

/-- **The Casimir homotopy** `H = ∑ₐ sₐ β(1 ⊗ Yₐ) ι(1 ⊗ Yₐ)` with `β(x) = x ⊗ 1 - 1 ⊗ π(x)`. -/
def koszulH {N : ℕ} (Y : Fin N → R.lieAlgebra) (s' : Fin N → ℝ) : 𝕄 :=
  koszulHOp (A := 𝕄) (R.koszulContr bW bΛ) (R.testDiagonal _) (R.koszulModuleAction bW bΛ π)
    (fun a => (s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) (fun a => (1 : ℂ) ⊗ₜ[ℝ] Y a)

theorem commutesCAR_testDiagonal (x : R.complexLieAlgebra) :
    CommutesCAR (M := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ)
      (R.testDiagonal _ x) :=
  R.commutesCAR_of_commute bW bΛ (R.commute_testDiagonal_koszulExterior bW bΛ x)

theorem commutesCAR_koszulModuleAction (x : R.complexLieAlgebra) :
    CommutesCAR (M := R.complexLieAlgebra) (A := 𝕄) (R.koszulExt bW bΛ) (R.koszulContr bW bΛ)
      (R.koszulModuleAction bW bΛ π x) :=
  R.commutesCAR_of_commute bW bΛ (R.commute_koszulModule_koszulExterior bW bΛ (π x))

theorem koszulModuleAction_lie (x y : R.complexLieAlgebra) :
    R.koszulModuleAction bW bΛ π x * R.koszulModuleAction bW bΛ π y -
        R.koszulModuleAction bW bΛ π y * R.koszulModuleAction bW bΛ π x =
      R.koszulModuleAction bW bΛ π ⁅x, y⁆ := by
  simp only [koszulModuleAction_apply]
  rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul]

theorem sum_testDiagonal_mul_testDiagonal {N : ℕ} (Y : Fin N → R.lieAlgebra) (s' : Fin N → ℝ) :
    ∑ a, R.testDiagonal (ιW × ιΛ) ((s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) *
        R.testDiagonal (ιW × ιΛ) ((1 : ℂ) ⊗ₜ[ℝ] Y a) =
      Matrix.scalar (ιW × ιΛ) (R.envelopingTestAction (R.casimir Y s')) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.sum_apply, testDiagonal_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.scalar_apply, casimir, map_sum, map_smul, map_mul,
    smul_mul_assoc, Matrix.smul_apply]
  split_ifs
  · rfl
  · simp

theorem sum_koszulModuleAction_mul {N : ℕ} (Y : Fin N → R.lieAlgebra) (s' : Fin N → ℝ) (w : ℂ)
    (hw : UniversalEnvelopingAlgebra.lift ℂ π (R.casimir Y s') = algebraMap ℂ _ w) :
    ∑ a, R.koszulModuleAction bW bΛ π ((s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) *
        R.koszulModuleAction bW bΛ π ((1 : ℂ) ⊗ₜ[ℝ] Y a) = algebraMap ℂ 𝕄 w := by
  have hc : UniversalEnvelopingAlgebra.lift ℂ π (R.casimir Y s') =
      ∑ a, π ((s' a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)) * π ((1 : ℂ) ⊗ₜ[ℝ] Y a) := by
    simp only [casimir, map_sum, map_smul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
      smul_mul_assoc]
  rw [hw] at hc
  simp only [koszulModuleAction_apply]
  rw [← AlgHom.commutes (R.koszulModule bW bΛ) w, hc, map_sum]
  simp only [map_mul]

/-- **The Wigner identity on `C_c^∞(G) ⊗ W ⊗ Λ 𝔤_ℂ^*`**: `d H + H d = Ω ⊗ 1 - w` when the
Casimir element `Ω` acts on `W` by the scalar `w`. -/
theorem koszulD_mul_koszulH_add {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra)
    {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s' : Fin N → ℝ}
    (hY : B.IsAdaptedBasis Y s') (w : ℂ)
    (hw : UniversalEnvelopingAlgebra.lift ℂ π (R.casimir Y s') = algebraMap ℂ _ w) :
    R.koszulD bW bΛ π e * R.koszulH bW bΛ π Y s' + R.koszulH bW bΛ π Y s' * R.koszulD bW bΛ π e =
      Matrix.scalar (ιW × ιΛ) (R.envelopingTestAction (R.casimir Y s')) - algebraMap ℂ 𝕄 w :=
  dOp_add_mul_hOp_sub_add e (R.isCAR_koszul bW bΛ) (R.commutesCAR_testDiagonal bW bΛ)
    (R.commutesCAR_koszulModuleAction bW bΛ π)
    (fun x y => R.commute_testDiagonal_koszulModule bW bΛ x (π y))
    (fun x y => R.testDiagonal_lie x y) (R.koszulModuleAction_lie bW bΛ π) _ _
    hY.sum_lie_tmul_add (Langlands.RealReductive.RealReductiveGroup.sum_smul_tmul_symm Y s')
    (R.sum_testDiagonal_mul_testDiagonal Y s') (R.sum_koszulModuleAction_mul bW bΛ π Y s' w hw)

/-- **Cartan's formula** `ι(x) d + d ι(x) = α(x) + λ(x)`. -/
theorem koszulContr_mul_koszulD_add {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℂ R.complexLieAlgebra) (x : R.complexLieAlgebra) :
    R.koszulContr bW bΛ x * R.koszulD bW bΛ π e + R.koszulD bW bΛ π e * R.koszulContr bW bΛ x =
      R.testDiagonal _ x + R.koszulModuleAction bW bΛ π x +
        R.koszulExterior bW bΛ (lam (extMul R.complexLieAlgebra) (contr R.complexLieAlgebra) e x) := by
  rw [koszulD, koszulDOp, con_mul_dOp_add e (R.isCAR_koszul bW bΛ) _
    (fun y => ⟨fun φ => ((R.commutesCAR_testDiagonal bW bΛ y).1 φ).add_left
        ((R.commutesCAR_koszulModuleAction bW bΛ π y).1 φ),
      fun z => ((R.commutesCAR_testDiagonal bW bΛ y).2 z).add_left
        ((R.commutesCAR_koszulModuleAction bW bΛ π y).2 z)⟩) x,
    R.lam_koszul bW bΛ e x]
  rfl

end Koszul



end Langlands.RealReductive.RealReductiveGroup
