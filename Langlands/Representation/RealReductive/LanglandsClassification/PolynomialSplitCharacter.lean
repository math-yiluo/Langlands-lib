import Langlands.Representation.RealReductive.ChamberExpansionSplitDerivative
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantSpectrum
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof
import Langlands.Representation.RealReductive.IrreducibleGKFiniteGeneration
import Langlands.Representation.RealReductive.GKModuleMaximalQuotient

/-! # Extracting a split character from a polynomial-valued map -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing
open CoefficientExpansion

universe u v w

private theorem exists_top_monomial {σ W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (f : W →ₗ[ℂ] MvPolynomial σ ℂ) (hf : f ≠ 0) :
    ∃ m : σ →₀ ℕ, (MvPolynomial.lcoeff ℂ m).comp f ≠ 0 ∧
      ∀ w, (f w).totalDegree ≤ m.sum (fun _ n => n) := by
  classical
  let b := Module.finBasis ℂ W
  let S := {m : σ →₀ ℕ | (MvPolynomial.lcoeff ℂ m).comp f ≠ 0}
  have hs : S.Finite := by
    apply (Set.finite_iUnion (fun i => (f (b i)).support.finite_toSet)).subset
    intro m hm
    by_contra hn
    apply hm
    apply b.ext
    intro i
    exact MvPolynomial.notMem_support_iff.mp fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hne : S.Nonempty := by
    by_contra he
    apply hf
    ext w m
    exact LinearMap.congr_fun (show (MvPolynomial.lcoeff ℂ m).comp f = 0 from
      Classical.byContradiction fun hn => he ⟨m, hn⟩) w
  obtain ⟨m, hm⟩ := hs.exists_maximalFor (fun m => m.sum (fun _ n => n)) S hne
  refine ⟨m, hm.1, fun w => Finset.sup_le fun n hn => ?_⟩
  have hnS : n ∈ S := fun hz => MvPolynomial.mem_support_iff.mp hn (LinearMap.congr_fun hz w)
  exact le_of_not_gt fun hlt => hlt.not_ge (hm.2 hnS hlt.le)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R) (P : ParabolicPair R)

/-- A map annihilating the images of positive real root spaces descends to
ordinary coinvariants. -/
theorem nilradicalPower_le_ker_of_root {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : X.Space →ₗ[ℂ] W)
    (hroot : ∀ α ∈ P.positiveRoots, ∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.rootSpace α →
      ∀ z, f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) z) = 0) :
    X.nilradicalPower P 1 ≤ LinearMap.ker f := by
  let S : Submodule ℝ 𝔸 :=
    { carrier := {x | ∃ hx : x ∈ R.lieAlgebra,
        ∀ z, f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨x, hx⟩ : R.lieAlgebra)) z) = 0}
      zero_mem' := by
        refine ⟨R.lieAlgebra.zero_mem, fun z => ?_⟩
        rw [show (⟨0, R.lieAlgebra.zero_mem⟩ : R.lieAlgebra) = 0 from rfl]
        simp
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨R.lieAlgebra.add_mem ha hb, fun z => ?_⟩
        rw [show (⟨a + b, R.lieAlgebra.add_mem ha hb⟩ : R.lieAlgebra) =
          ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, TensorProduct.tmul_add, map_add, LinearMap.add_apply,
          map_add, ha', hb', zero_add]
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        refine ⟨R.lieAlgebra.smul_mem c ha, fun z => ?_⟩
        rw [show (⟨c • a, R.lieAlgebra.smul_mem c ha⟩ : R.lieAlgebra) =
          c • (⟨a, ha⟩ : R.lieAlgebra) from rfl, CoefficientShift.one_tmul_real_smul,
          map_smul, LinearMap.smul_apply, map_smul, ha', smul_zero] }
  have hS : P.nilradical ≤ S := iSup_le fun α => iSup_le fun hα =>
    fun y hy => ⟨hy.1, hroot α hα ⟨y, hy.1⟩ hy⟩
  rw [nilradicalPower_succ]
  apply Submodule.span_le.mpr
  rintro _ ⟨Y, hY, z, _, rfl⟩
  obtain ⟨a, rfl⟩ := hY
  induction a using TensorProduct.inductionOn with
  | tmul c Z =>
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply]
    have he : c ⊗ₜ[ℝ] Z.val = c • ((1 : ℂ) ⊗ₜ[ℝ] Z.val) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    obtain ⟨_, hz⟩ := hS (show (Z.val : 𝔸) ∈ P.nilradical from Z.property)
    rw [he, map_smul, LinearMap.smul_apply]
    exact (LinearMap.ker f).smul_mem _ (hz z)
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (LinearMap.ker f).add_mem ha hb

/-- The top coefficients of a polynomial map with the normalized split action give a
nonzero scalar quotient of ordinary coinvariants. -/
theorem mem_splitCoinvariantExponents_of_polynomial (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hirr : X.IsIrreducible) (hadm : X.IsAdmissible) (ν : P.ComplexDual)
    (p : X.Space →ₗ[ℂ] MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ)
    (hp : p ≠ 0) (hnil : X.nilradicalPower P 1 ≤ LinearMap.ker p)
    (hsplit : ∀ (H : P.splitPart) (y : X.Space),
      p (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨H, P.splitPart_le H.2⟩ : R.lieAlgebra)) y) =
        directional (fun i => ((Module.finBasis ℝ P.splitPart).repr H i : ℂ)) (p y) +
          (ν H + (P.rho H : ℂ)) • p y) :
    ν ∈ X.splitCoinvariantExponents P := by
  have := finiteDimensional_quotient_nilradicalPower_one P X
    (osborneFiniteGeneration 𝔸 G R hR P hP X hadm (X.isFinitelyGenerated_of_isIrreducible hirr))
  let q := (X.nilradicalPower P 1).liftQ p hnil
  have hq : q ≠ 0 := by
    intro hz
    apply hp
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hz ((X.nilradicalPower P 1).mkQ x)
  obtain ⟨m, hm, hdeg⟩ := exists_top_monomial q hq
  apply X.mem_splitCoinvariantExponents_of_map P ν hm
  intro H y
  obtain ⟨z, rfl⟩ := (X.nilradicalPower P 1).mkQ_surjective y
  change (p (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨H, P.splitPart_le H.2⟩ : R.lieAlgebra)) z)).coeff m =
    (ν H + (P.rho H : ℂ)) • (p z).coeff m
  rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, directional_coeff_zero _ _ _
    (show (p z).totalDegree ≤ _ from hdeg ((X.nilradicalPower P 1).mkQ z)),
    zero_add, MvPolynomial.coeff_smul]

end Langlands.RealReductive.GKModule
