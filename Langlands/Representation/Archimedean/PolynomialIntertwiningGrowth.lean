import Langlands.Representation.Archimedean.AdmissibleTensorCovariants
import Langlands.Representation.PolynomialCovariantGrowth

/-! # Polynomial multiplicity bounds from graded covariants -/

open Function Langlands.Algebra Langlands.Algebra.PolynomialRepresentation
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G X Y V W ι κ : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable (b : Module.Basis ι ℂ X) (ρ : Representation ℂ G X)

local notation "F" => MvPolynomial.homogeneousSubmodule ι ℂ

/-- Polynomial growth of the multiplicities of the duals of the
homogeneous polynomial representations in a fixed target representation. -/
def HasPolynomialIntertwiningGrowth (π : Representation ℂ G V) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ,
    FiniteDimensional ℂ ((homogeneousAction b ρ n).dual.IntertwiningMap π) ∧
      Module.finrank ℂ ((homogeneousAction b ρ n).dual.IntertwiningMap π) ≤ C * (n + 1) ^ d

theorem finiteDimensional_homogeneousPolynomial [Finite ι] (n : ℕ) :
    FiniteDimensional ℂ (F n) :=
  Module.Finite.of_fg (MvPolynomial.weightedHomogeneousSubmodule_fg ℂ (1 : ι → ℕ)
    (fun _ ↦ one_ne_zero) n)

variable [Fintype ι] [TopologicalSpace G] in
theorem continuous_homogeneousAction_coefficient
    (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun g ↦ l (ρ g v))
    (n : ℕ) (v : F n) (l : F n →ₗ[ℂ] ℂ) :
    Continuous fun g ↦ l (homogeneousAction b ρ n g v) := by
  obtain ⟨L, hL⟩ := l.exists_extend
  have h (g : G) : L (induced b ρ g v) = l (homogeneousAction b ρ n g v) :=
    DFunLike.congr_fun hL (homogeneousAction b ρ n g v)
  simpa only [h] using continuous_induced_coefficient b ρ hρ v.val L

private theorem HasPolynomialIntertwiningGrowth.of_injective_family
    {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (h : HasPolynomialIntertwiningGrowth b ρ π)
    (hmap : ∀ n : ℕ, ∃ f : (homogeneousAction b ρ n).dual.IntertwiningMap σ →ₗ[ℂ]
        (homogeneousAction b ρ n).dual.IntertwiningMap π, Injective f) :
    HasPolynomialIntertwiningGrowth b ρ σ := by
  obtain ⟨C, d, h⟩ := h
  refine ⟨C, d, fun n ↦ ?_⟩
  obtain ⟨f, hf⟩ := hmap n
  let : FiniteDimensional ℂ ((homogeneousAction b ρ n).dual.IntertwiningMap π) := (h n).1
  exact ⟨FiniteDimensional.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans (h n).2⟩

theorem HasPolynomialIntertwiningGrowth.of_injective
    {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (h : HasPolynomialIntertwiningGrowth b ρ π)
    (T : σ.IntertwiningMap π) (hT : Injective T) :
    HasPolynomialIntertwiningGrowth b ρ σ := by
  apply HasPolynomialIntertwiningGrowth.of_injective_family b ρ h
  intro n
  refine ⟨Representation.IntertwiningMap.llcomp (homogeneousAction b ρ n).dual σ π T, ?_⟩
  intro f g hfg
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact hT (congrArg (fun A : (homogeneousAction b ρ n).dual.IntertwiningMap π ↦ A x) hfg)

variable [Fintype ι]

/-- Intertwiners from finite-dimensional sources already have image in the
finite vectors, so a bound for the finite part also bounds the full representation. -/
theorem HasPolynomialIntertwiningGrowth.of_finitePart {π : Representation ℂ G V}
    (h : HasPolynomialIntertwiningGrowth b ρ (Langlands.FiniteVectors.representation π)) :
    HasPolynomialIntertwiningGrowth b ρ π := by
  apply HasPolynomialIntertwiningGrowth.of_injective_family b ρ h
  intro n
  let τ := (homogeneousAction b ρ n).dual
  let : FiniteDimensional ℂ (F n) := finiteDimensional_homogeneousPolynomial n
  let H := Langlands.FiniteVectors.subrepresentation π
  let lift (f : τ.IntertwiningMap π) : τ.IntertwiningMap H.toRepresentation :=
    { toLinearMap := f.toLinearMap.codRestrict H.toSubmodule fun x ↦
        Langlands.FiniteVectors.IsFiniteVector.map f
          (show FiniteDimensional ℂ (Langlands.FiniteVectors.orbitSpan τ x) from inferInstance)
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext
        (Representation.IntertwiningMap.isIntertwining _ _ f g x) }
  let L : τ.IntertwiningMap π →ₗ[ℂ] τ.IntertwiningMap H.toRepresentation :=
    { toFun := lift
      map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) }
  refine ⟨L, fun f g hfg ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  exact congrArg (fun T : τ.IntertwiningMap H.toRepresentation ↦ (T x).val) hfg

section PolynomialModule

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  (c : Module.Basis κ ℂ Y) (τ : Representation ℂ G Y)
  (π : Representation ℂ G V)
  [Fintype κ] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Module (MvPolynomial κ ℂ) V] [IsScalarTower ℂ (MvPolynomial κ ℂ) V]
  [Module.Finite (MvPolynomial κ ℂ) V]

noncomputable local instance homogeneousTensorAddCommGroup (n : ℕ) : AddCommGroup (F n ⊗[ℂ] V) :=
  TensorProduct.addCommGroup

noncomputable local instance polynomialTensorAddCommGroup : AddCommGroup (MvPolynomial ι ℂ ⊗[ℂ] V) :=
  TensorProduct.addCommGroup

/-- For a compact topological group, an admissible target with finite-dimensional
orbit spans and continuous algebraic coefficients has polynomial multiplicities
when it is finite over a polynomial algebra with equivariant scalar multiplication.
Both generating representations have finite-dimensional spaces and continuous
coefficients, and the polynomial module structure extends the complex scalar action.
One pair of natural numbers `C, d` bounds the finite dimension in every degree `n`
by `C * (n + 1) ^ d`. -/
theorem hasPolynomialIntertwiningGrowth_of_admissible_module
    (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun g ↦ l (ρ g v))
    (hτ : ∀ (v : Y) (l : Y →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
    (hπ : Langlands.Representation.HasContinuousFiniteOrbits π)
    (hcov : ∀ (g : G) (a : MvPolynomial κ ℂ) (v : V), π g (a • v : V) = (induced c τ g a) • π g v)
    (hadm : IsAdmissibleGKModule π) : HasPolynomialIntertwiningGrowth b ρ π := by
  let : ∀ n, FiniteDimensional ℂ (F n) := finiteDimensional_homogeneousPolynomial
  let hfin (n : ℕ) : FiniteDimensional ℂ (homogeneousCovariants b ρ π n) :=
    finiteDimensional_tensorInvariants_of_isAdmissibleGKModule (homogeneousAction b ρ n) π
      (continuous_homogeneousAction_coefficient b ρ hρ n) hadm
  let : ∀ n, FiniteDimensional ℂ (homogeneousCovariants b ρ π n) := hfin
  obtain ⟨d, C, h⟩ := exists_polynomialGradedGrowth_covariants b ρ π c τ hρ hτ hπ hcov
  refine ⟨C, d, fun n ↦ ?_⟩
  let e := tensorInvariantsEquivIntertwiningMap (homogeneousAction b ρ n) π
  let f := (covariantPieceEquiv b ρ π n).trans e
  let : FiniteDimensional ℂ (homogeneousCovariants b ρ π n) := hfin n
  have hfin' : FiniteDimensional ℂ ((homogeneousAction b ρ n).dual.IntertwiningMap π) :=
    Module.Finite.equiv e
  let U := ⨆ i : Fin (n + 1), covariantPiece b ρ π i
  let : FiniteDimensional ℂ U := (h n).1
  have hle : covariantPiece b ρ π n ≤ U := le_iSup_of_le ⟨n, Nat.lt_succ_self n⟩ le_rfl
  refine ⟨hfin', ?_⟩
  rw [← f.finrank_eq]
  exact (Submodule.finrank_mono hle).trans (h n).2

end PolynomialModule

end Langlands.Archimedean
