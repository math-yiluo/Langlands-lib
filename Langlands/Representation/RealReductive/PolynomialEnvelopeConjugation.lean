import Langlands.Representation.RealReductive.PolynomialEnvelope

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private polynomial_apply_mul inverseNumerator polynomial_inverseNumerator
  inverseNumerator_unit from Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {H : Subgroup G}
  {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A linear relation between the ambient coordinates holds throughout the
polynomial envelope if it holds on the subgroup. -/
theorem linear_eq_zero_polynomialEnvelope (f : A →ₗ[ℝ] M)
    (hf : ∀ g ∈ H, f (R.toUnits g) = 0) {g : G} (hg : g ∈ R.polynomialEnvelope H) :
    f (R.toUnits g) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  apply hg _ (dual_mem_polynomialFunctions (l.comp f))
  exact fun a ha => (congrArg l (hf a ha)).trans (map_zero _)

/-- A product of two linear coordinates equal to one on a subgroup remains
one on its polynomial envelope. -/
theorem mul_eq_one_polynomialEnvelope {C : Type*} [Ring C] [Algebra ℝ C]
    (f k : A →ₗ[ℝ] C) (hf : ∀ g ∈ H, f (R.toUnits g) * k (R.toUnits g) = 1)
    {g : G} (hg : g ∈ R.polynomialEnvelope H) : f (R.toUnits g) * k (R.toUnits g) = 1 := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  let B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
    (LinearMap.mul ℝ C).compl₁₂ f k |>.compr₂ l
  rw [map_sub]
  apply hg _ (Subalgebra.sub_mem _ (bilin_diag_mem_polynomialFunctions B)
    (const_mem_polynomialFunctions (l 1)))
  intro a ha
  change l (f (R.toUnits a) * k (R.toUnits a)) - l 1 = 0
  rw [hf a ha, sub_self]

/-- If all conjugates of `X` by a subgroup belong to a prescribed subspace,
then so do its conjugates by the polynomial envelope. -/
theorem conjugate_mem_polynomialEnvelope (V : Submodule ℝ A) (X : A)
    (hX : ∀ g ∈ H, (R.toUnits g : A) * X * ↑(R.toUnits g)⁻¹ ∈ V)
    {g : G} (hg : g ∈ R.polynomialEnvelope H) :
    (R.toUnits g : A) * X * ↑(R.toUnits g)⁻¹ ∈ V := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro l hl
  let p := fun x : A => l (x * X * inverseNumerator x)
  have hp : p ∈ polynomialFunctions A :=
    polynomial_apply_mul (f := fun x : A => x * X) (g := inverseNumerator)
      (fun m => dual_mem_polynomialFunctions (m.comp (LinearMap.mulRight ℝ X)))
      polynomial_inverseNumerator l
  have he (u : Aˣ) : p u = (leftDeterminantPolynomial (A := A)).val u * l (↑u * X * ↑u⁻¹) := by
    unfold p
    rw [inverseNumerator_unit, mul_smul_comm, map_smul, smul_eq_mul]
  have hz : p (R.toUnits g) = 0 := by
    apply hg _ hp
    intro a ha
    rw [he, (V.mem_dualAnnihilator l).mp hl _ (hX a ha), mul_zero]
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_left (leftDeterminantPolynomial_ne_zero _)

end Langlands.RealReductive.RealReductiveGroup
