import Langlands.Representation.RealReductive.Basic
import Langlands.Group.GL.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# `GL_n(ℝ)` and `GL_n(ℂ)` as linear real reductive groups

Wallach, *Real Reductive Groups I* (1988), Examples 2.1.2 (1) and (3), printed p. 42:
`GL(n, ℝ)` and `GL(n, ℂ)`, the latter viewed as a real group, are real reductive groups,
with Cartan involution `θ(g) = (g⁻¹)*`. This module realizes both as instances of
`Langlands.RealReductive.RealReductiveGroup` on the Library's carriers
`Langlands.GeneralLinear n ℝ` and `Langlands.GeneralLinear n ℂ`:

* `glReal n`: `𝔸 = M_n(ℝ)`, `†` the transpose;
* `glComplex n`: `𝔸 = M_n(ℂ)` as a real algebra, `†` the conjugate transpose.

In both cases `†` is `Langlands.Shimura.AlgebraInvolution.ofStar`, `toUnits` is the identity
of the unit group, the set of equations is empty and the hull is the whole unit group.

The module also supplies the module topology instances `IsModuleTopology ℝ (Matrix m m ℝ)`
and `IsModuleTopology ℝ (Matrix m m ℂ)` for the product topology of matrices, the real
trace of left multiplication on `M_n(ℝ)` and the positivity of the transpose and of the
conjugate transpose.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

/-! ## The module topology of matrix algebras -/

/-- The product topology of real matrices is the module topology over `ℝ`. -/
instance instIsModuleTopologyMatrixReal (m : Type*) [Finite m] :
    IsModuleTopology ℝ (Matrix m m ℝ) :=
  inferInstanceAs (IsModuleTopology ℝ (m → m → ℝ))

/-- The product topology of complex matrices is the module topology over `ℝ`. -/
instance instIsModuleTopologyMatrixComplex (m : Type*) [Finite m] :
    IsModuleTopology ℝ (Matrix m m ℂ) :=
  isModuleTopologyOfFiniteDimensional

/-! ## Positivity of the transpose and of the conjugate transpose -/

/-- The real trace of left multiplication on real `n × n` matrices:
`Tr_{M_n(ℝ)/ℝ}(L_y) = n · tr y`. -/
theorem trace_mulLeft_realMatrix (n : ℕ) (y : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.trace ℝ (Matrix (Fin n) (Fin n) ℝ) (LinearMap.mulLeft ℝ y) =
      n * Matrix.trace y := by
  classical
  let b := (Module.Basis.singleton Unit ℝ).matrix (Fin n) (Fin n)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, b, Module.Basis.matrix_apply,
    LinearMap.mulLeft_apply, matrix_repr_apply, Matrix.mul_single_apply_same,
    Fintype.sum_prod_type, Module.Basis.singleton_apply, Module.Basis.singleton_repr]
  simp [Matrix.trace, Finset.mul_sum]

/-- The transpose of real matrices (`AlgebraInvolution.ofStar`) is a positive involution:
`0 < Tr_{M_n(ℝ)/ℝ}(L_{xᵀ x})` for `x ≠ 0`. -/
theorem isPositive_ofStar_realMatrix (n : ℕ) :
    (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Matrix (Fin n) (Fin n) ℝ)).IsPositive := by
  intro x hx
  change 0 < LinearMap.trace ℝ _ (LinearMap.mulLeft ℝ (star x * x))
  rw [trace_mulLeft_realMatrix]
  have h0 : 0 ≤ (Matrix.conjTranspose x * x).trace :=
    Matrix.PosSemidef.trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self x)
  have h1 : (Matrix.conjTranspose x * x).trace ≠ 0 := fun h =>
    hx (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  have hpos : 0 < (Matrix.conjTranspose x * x).trace := lt_of_le_of_ne h0 h1.symm
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Matrix.trace] at hpos
    · exact hn
  change 0 < (n : ℝ) * (Matrix.conjTranspose x * x).trace
  positivity

/-- The conjugate transpose of complex matrices (`AlgebraInvolution.ofStar` over `ℝ`) is a
positive involution of the real algebra `M_n(ℂ)`: `0 < Tr_{M_n(ℂ)/ℝ}(L_{x* x})` for
`x ≠ 0`. -/
theorem isPositive_ofStar_complexMatrix (n : ℕ) :
    (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Matrix (Fin n) (Fin n) ℂ)).IsPositive :=
  fun _ hx => trace_mulLeft_conjTranspose_mul_self_pos hx

/-! ## `GL_n(ℝ)` -/

/-- `GL_n(ℝ)` as a linear real reductive group (Wallach 1988, Example 2.1.2 (1), printed
p. 42): `𝔸 = M_n(ℝ)` with the transpose, `toUnits` the identity of
`Langlands.GeneralLinear n ℝ = M_n(ℝ)ˣ`, no equations and the whole unit group as hull. -/
def glReal (n : ℕ) :
    RealReductiveGroup (Matrix (Fin n) (Fin n) ℝ) (Langlands.GeneralLinear n ℝ) where
  dagger := AlgebraInvolution.ofStar
  dagger_isPositive := isPositive_ofStar_realMatrix n
  toUnits := MonoidHom.id _
  isEmbedding := Topology.IsEmbedding.id
  equations := ∅
  equations_le := Set.empty_subset _
  hull := ⊤
  mem_hull u := ⟨fun _ _ hp => absurd hp (Set.notMem_empty _), fun _ => Subgroup.mem_top u⟩
  dagger_mem_hull _ _ := Subgroup.mem_top _
  range_le := le_top
  isOpen_range := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr ⟨u.1, rfl⟩
  dagger_mem_range g := ⟨AlgebraInvolution.ofStar.units g, rfl⟩

namespace glReal

variable (n : ℕ)

theorem dagger_eq : (glReal n).dagger = AlgebraInvolution.ofStar := rfl

/-- The involution of `glReal n` is the transpose. -/
@[simp] theorem dagger_apply (x : Matrix (Fin n) (Fin n) ℝ) : (glReal n).dagger x = x.transpose :=
  Matrix.conjTranspose_eq_transpose_of_trivial x

theorem toUnits_eq : (glReal n).toUnits = MonoidHom.id _ := rfl

@[simp] theorem toUnits_apply (g : Langlands.GeneralLinear n ℝ) : (glReal n).toUnits g = g :=
  rfl

theorem equations_eq : (glReal n).equations = ∅ := rfl

theorem hull_eq : (glReal n).hull = ⊤ := rfl

/-- The Cartan involution of `glReal n` is `g ↦ (g⁻¹)ᵀ`. -/
theorem cartan_val (g : Langlands.GeneralLinear n ℝ) :
    (((glReal n).cartan g : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (((g⁻¹ : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ)).transpose := by
  have h := congrArg Units.val ((glReal n).toUnits_cartan g)
  rw [RealReductiveGroup.cartanUnits_val, toUnits_apply, toUnits_apply, dagger_apply] at h
  exact h

end glReal

/-! ## `GL_n(ℂ)` -/

/-- `GL_n(ℂ)`, viewed as a real group, as a linear real reductive group (Wallach 1988,
Example 2.1.2 (3), printed p. 42): `𝔸 = M_n(ℂ)` as a real algebra with the conjugate
transpose, `toUnits` the identity of `Langlands.GeneralLinear n ℂ = M_n(ℂ)ˣ`, no equations
and the whole unit group as hull. -/
def glComplex (n : ℕ) :
    RealReductiveGroup (Matrix (Fin n) (Fin n) ℂ) (Langlands.GeneralLinear n ℂ) where
  dagger := AlgebraInvolution.ofStar
  dagger_isPositive := isPositive_ofStar_complexMatrix n
  toUnits := MonoidHom.id _
  isEmbedding := Topology.IsEmbedding.id
  equations := ∅
  equations_le := Set.empty_subset _
  hull := ⊤
  mem_hull u := ⟨fun _ _ hp => absurd hp (Set.notMem_empty _), fun _ => Subgroup.mem_top u⟩
  dagger_mem_hull _ _ := Subgroup.mem_top _
  range_le := le_top
  isOpen_range := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr ⟨u.1, rfl⟩
  dagger_mem_range g := ⟨AlgebraInvolution.ofStar.units g, rfl⟩

namespace glComplex

variable (n : ℕ)

theorem dagger_eq : (glComplex n).dagger = AlgebraInvolution.ofStar := rfl

/-- The involution of `glComplex n` is the conjugate transpose. -/
@[simp] theorem dagger_apply (x : Matrix (Fin n) (Fin n) ℂ) :
    (glComplex n).dagger x = x.conjTranspose :=
  rfl

theorem toUnits_eq : (glComplex n).toUnits = MonoidHom.id _ := rfl

@[simp] theorem toUnits_apply (g : Langlands.GeneralLinear n ℂ) :
    (glComplex n).toUnits g = g :=
  rfl

theorem equations_eq : (glComplex n).equations = ∅ := rfl

theorem hull_eq : (glComplex n).hull = ⊤ := rfl

/-- The Cartan involution of `glComplex n` is `g ↦ (g⁻¹)*`, the conjugate transpose of the
inverse. -/
theorem cartan_val (g : Langlands.GeneralLinear n ℂ) :
    (((glComplex n).cartan g : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (((g⁻¹ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ)).conjTranspose := by
  have h := congrArg Units.val ((glComplex n).toUnits_cartan g)
  rw [RealReductiveGroup.cartanUnits_val, toUnits_apply, toUnits_apply, dagger_apply] at h
  exact h

end glComplex

end Langlands.RealReductive
