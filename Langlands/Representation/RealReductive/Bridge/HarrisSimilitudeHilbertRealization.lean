import Langlands.Analysis.HilbertSchmidtIntegralKernel
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentation
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Shimura.PEL.HarrisNormOneTemperedUniverse
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Realization of irreducible admissible Hilbert actions of the Harris similitude group

The positive scalar character follows from irreducibility and admissibility.
Separable Hilbert spaces admit isometric models in any universe.
-/

noncomputable section

open Function MeasureTheory Set
open scoped InnerProductSpace Matrix
open Langlands.Archimedean Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open Langlands.Shimura Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

universe u v w h h'

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R

private theorem exists_cartanFiniteVector (π : HilbertRepresentation.{w,h'} G)
    [Nontrivial π.Space] :
    letI : Module.Finite ℚ A := D.finite_rat
    ∃ x : π.Space, x ≠ 0 ∧ IsFiniteVector (normCompactRepresentation K π.action) x := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := (σ).points_t2Space ℝ
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R).isMaximalCompact.1
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let ι := Fin (Module.finrank ℝ (SimilitudeAmbient A))
  let f : K →* Matrix ι ι ℂ := (R).complexMatrixRealization.comp (K).subtype
  let τ : Representation ℂ K (ι → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp f
  have hf : Continuous f :=
    (R).isEmbedding_complexMatrixRealization.continuous.comp continuous_subtype_val
  have hτ (x : ι → ℂ) : Continuous fun k : K => τ k x := hf.matrix_mulVec continuous_const
  have hinj : Injective τ := Matrix.toLinAlgEquiv'.injective.comp
    ((R).isEmbedding_complexMatrixRealization.injective.comp Subtype.val_injective)
  have hd := dense_normCompactFinite_of_dense_weights π.action π.continuous_action K μ
    (dense_finiteWeights τ hτ hinj)
  obtain ⟨v, hv⟩ := exists_ne (0 : π.Space)
  have hopen : IsOpen ({0}ᶜ : Set π.Space) := isClosed_singleton.isOpen_compl
  obtain ⟨x, hx, hfin⟩ := hd.inter_open_nonempty _ hopen ⟨v, hv⟩
  exact ⟨x, hx, hfin⟩

private theorem exists_cartanIntertwiner (π : HilbertRepresentation.{w,h'} G)
    [Nontrivial π.Space] :
    letI : Module.Finite ℚ A := D.finite_rat
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ),
      Continuous τ ∧ Nontrivial (intertwiners π.action K d τ) := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨v, hv, hfin⟩ := exists_cartanFiniteVector D C π
  let ρ := normCompactRepresentation K π.action
  let W := orbitSubrepresentation ρ v
  let : FiniteDimensional ℂ W.toSubmodule := hfin
  let d := Module.finrank ℂ W.toSubmodule
  let b : Module.Basis (Fin d) ℂ W.toSubmodule := Module.finBasis ℂ _
  let τ : K →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp W.toRepresentation
  let T : (Fin d → ℂ) →ₗ[ℂ] π.Space := W.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap
  have hmul (k : K) (z : W.toSubmodule) :
      τ k *ᵥ b.equivFun z = b.equivFun (W.toRepresentation k z) :=
    LinearMap.toMatrix_mulVec_repr b b (W.toRepresentation k) z
  have hT : T ∈ intertwiners π.action K d τ := by
    intro k x
    obtain ⟨z, rfl⟩ := b.equivFun.surjective x
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, hmul, LinearEquiv.symm_apply_apply]
    rfl
  have hT0 : T ≠ 0 := by
    intro h0
    have h := LinearMap.congr_fun h0 (b.equivFun ⟨v, self_mem_orbitSpan ρ v⟩)
    apply hv
    simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply, LinearMap.zero_apply] using h
  refine ⟨d, τ, ?_, nontrivial_of_ne ⟨T, hT⟩ 0 (fun h => hT0 (congrArg Subtype.val h))⟩
  refine continuous_matrix fun i j => ?_
  have hact : Continuous fun k : K => W.toRepresentation k (b j) :=
    continuous_induced_rng.mpr
      (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  change Continuous fun k : K => (LinearMap.toMatrix b b (W.toRepresentation k)) i j
  simp only [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  exact (b.coord i).continuous_of_finiteDimensional.comp hact

private theorem exists_scalar_of_cartanAdmissible (π : HilbertRepresentation.{w,h'} G)
    (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K)
    (z : Subgroup.center G) : ∃ c : ℂ, ∀ x : π.Space, π.action z.val x = c • x := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial π.Space := hirr.1
  obtain ⟨d, τ, hτ, hnon⟩ := exists_cartanIntertwiner D C π
  let I := intertwiners π.action K d τ
  let : Nontrivial I := hnon
  let : FiniteDimensional ℂ I := hadm d τ hτ
  have hcomm (g : G) (x : π.Space) :
      π.action z.val (π.action g x) = π.action g (π.action z.val x) := by
    change (π.action z.val * π.action g) x = (π.action g * π.action z.val) x
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp z.property g).symm]
  let post : Module.End ℂ ((Fin d → ℂ) →ₗ[ℂ] π.Space) :=
    LinearMap.llcomp ℂ (Fin d → ℂ) π.Space π.Space (π.action z.val).toLinearMap
  let B : Module.End ℂ I := post.restrict fun T hT k x => by
    change π.action z.val (T (τ k *ᵥ x)) = π.action k.val (π.action z.val (T x))
    rw [hT k x, hcomm]
  obtain ⟨c, hc⟩ := B.exists_eigenvalue
  obtain ⟨T, hT⟩ := hc.exists_hasEigenvector
  obtain ⟨x, hx⟩ : ∃ x, T.val x ≠ 0 := by
    by_contra! h
    exact hT.2 (Subtype.ext (LinearMap.ext h))
  let J := Module.End.eigenspace (π.action z.val).toLinearMap c
  have hxJ : T.val x ∈ J := Module.End.mem_eigenspace_iff.mpr
    (congrArg (fun S : I => S.val x) hT.apply_eq_smul)
  have hclosed : IsClosed (J : Set π.Space) := by
    change IsClosed {x | x ∈ Module.End.eigenspace (π.action z.val).toLinearMap c}
    simp only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
    exact isClosed_eq (π.action z.val).continuous (continuous_const.smul continuous_id)
  have hJ : J = ⊤ := by
    refine (hirr.2 J hclosed ?_).resolve_left fun h => ?_
    · intro g y hy
      have hy' : π.action z.val y = c • y := Module.End.mem_eigenspace_iff.mp hy
      apply Module.End.mem_eigenspace_iff.mpr
      change π.action z.val (π.action g y) = c • π.action g y
      rw [hcomm, hy', map_smul]
    · rw [h, Submodule.mem_bot] at hxJ
      exact hx hxJ
  exact ⟨c, fun y => Module.End.mem_eigenspace_iff.mp (show y ∈ J by rw [hJ]; trivial)⟩

/-- Every irreducible admissible Hilbert action of the Harris real similitude
group has a character on the positive scalar points. -/
theorem exists_positiveScalarCharacter_of_cartanAdmissible (π : HilbertRepresentation.{w,h'} G)
    (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K) :
    ∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x := by
  let : Nontrivial π.Space := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have h (r : positiveRealScalars) :
      ∃ c : ℂ, ∀ y : π.Space, π.action (scalarPoint σ r.val) y = c • y :=
    exists_scalar_of_cartanAdmissible D C π hirr hadm (scalarCentral σ r.val)
  choose c hc using h
  let f : positiveRealScalars →* ℂ :=
    { toFun := c
      map_one' := smul_left_injective ℂ hx (by
        change c 1 • x = (1 : ℂ) • x
        rw [← hc 1, Subgroup.coe_one, map_one, map_one, one_smul]
        rfl)
      map_mul' r s := smul_left_injective ℂ hx (by
        change c (r * s) • x = (c r * c s) • x
        rw [← hc (r * s), Subgroup.coe_mul, map_mul, map_mul]
        change π.action (scalarPoint σ r.val) (π.action (scalarPoint σ s.val) x) =
          (c r * c s) • x
        rw [hc s, map_smul, hc r, smul_smul, mul_comm]) }
  exact ⟨f.toHomUnits, hc⟩

private theorem exists_countableHilbertBasis {V : Type h'} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V] :
    ∃ s : Set ℕ, Nonempty (HilbertBasis (ULift.{h} s) ℂ V) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ V
  let : Countable ι := Langlands.Analysis.OperatorIdeals.countable_of_hilbertBasis b
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let e : ι ≃ ULift.{h} (Set.range f) := (Equiv.ofInjective f hf).trans Equiv.ulift.symm
  refine ⟨Set.range f, ⟨HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) ?_⟩⟩
  change ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e.symm))).topologicalClosure
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, b.dense_span]

/-- Every irreducible admissible Hilbert action on a separable space is
isometrically equivalent to a Harris representation in any Hilbert universe. -/
theorem exists_harrisRepresentation_of_separableHilbert
    (π : HilbertRepresentation.{w,h'} G) (hsep : TopologicalSpace.SeparableSpace π.Space)
    (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K) :
    ∃ (P : RealRepresentation.{u,v,w,h} D C) (e : π.Space ≃ₗᵢ[ℂ] P.Space),
      ∀ (g : G) (x : π.Space), e (π.action g x) = P.action g (e x) := by
  obtain ⟨ψ, hψ⟩ := exists_positiveScalarCharacter_of_cartanAdmissible D C π hirr hadm
  let P := harrisRepresentationOfHilbert D C π hirr hadm hψ
  obtain ⟨s, ⟨b⟩⟩ := exists_countableHilbertBasis (V := π.Space)
  let e : π.Space ≃ₗᵢ[ℂ] lp (fun _ : ULift.{h} s => ℂ) 2 := b.repr
  exact ⟨P.transportIsometry e, e, fun g x =>
    (transportRepresentation_apply_image e.toContinuousLinearEquiv P.action g x).symm⟩

end Langlands.RealReductive.Bridge
