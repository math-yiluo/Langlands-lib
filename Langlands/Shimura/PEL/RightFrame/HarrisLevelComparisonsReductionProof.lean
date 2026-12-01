import Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement

/-! # The level comparisons from the admissibility and continuity of the tower

A proof of `CMHarrisLambdaLevelComparisonsReductionStatement`: the fixed-vector comparison,
admissibility and continuity of the `λ`-adic tower cohomology
(`CMHarrisLambdaTowerAdmissibleContinuousStatement`) give, in every degree, the fixed-vector
comparison, the continuity of the Galois action on the level cohomology and the finite
dimensionality of the Hecke multiplicity spaces. See `HarrisLevelComparisonsReductionProof.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower

/-! ## Fixed vectors of an extension of scalars -/

section BaseChange

variable {K M G V : Type*} [Field K] [Field M] [Algebra K M] [Group G]
  [AddCommGroup V] [Module K V]

/-- If the vectors of a representation `π` over `K` fixed by a subgroup `H` form a
finite-dimensional space, so do the `H`-fixed vectors of its extension of scalars `M ⊗[K] π`
to a field extension `M` of `K`: in a basis of `M` over `K`, the coefficients of an `H`-fixed
vector of `M ⊗[K] V` are `H`-fixed. -/
theorem finite_fixedVectors_baseChangeHom (π : Representation K G V) (H : Subgroup G)
    [Module.Finite K (fixedVectors π H)] :
    Module.Finite M (fixedVectors ((Module.End.baseChangeHom K M V).toMonoidHom.comp π) H) := by
  classical
  let N := fixedVectors π H
  have hmem : ∀ t : M ⊗[K] N, N.subtype.baseChange M t ∈
      fixedVectors ((Module.End.baseChangeHom K M V).toMonoidHom.comp π) H := by
    intro t h
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
      change (π (h : G)).baseChange M (a ⊗ₜ[K] (v : V)) = a ⊗ₜ[K] (v : V)
      rw [LinearMap.baseChange_tmul]
      exact congrArg (fun w : V => a ⊗ₜ[K] w) (v.property h)
    | add s t hs ht =>
      rw [map_add, map_add, hs, ht]
  let f : M ⊗[K] N →ₗ[M]
      fixedVectors ((Module.End.baseChangeHom K M V).toMonoidHom.comp π) H :=
    (N.subtype.baseChange M).codRestrict _ hmem
  refine Module.Finite.of_surjective f ?_
  rintro ⟨t, ht⟩
  have ht' : ∀ h : H, (π (h : G)).baseChange M t = t := fun h => ht h
  let b := Module.Free.chooseBasis K M
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  have hcoeff : ∀ (g : G) (s : M ⊗[K] V) (i : Module.Free.ChooseBasisIndex K M),
      e (((π g).baseChange M) s) i = π g (e s i) := by
    intro g s i
    induction s using TensorProduct.inductionOn with
    | tmul m x =>
      rw [LinearMap.baseChange_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add s s' hs hs' => simp only [map_add, Finsupp.add_apply, hs, hs']
  have hfix : ∀ i, e t i ∈ N := by
    intro i h
    change π (h : G) (e t i) = e t i
    rw [← hcoeff]
    exact congrArg (fun s => e s i) (ht' h)
  refine ⟨∑ i ∈ (e t).support, b i ⊗ₜ[K] (⟨e t i, hfix i⟩ : N), Subtype.ext ?_⟩
  have hsum : (e t).sum (fun i x => b i ⊗ₜ[K] x) = t := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ hsum
  change N.subtype.baseChange M (∑ i ∈ (e t).support, b i ⊗ₜ[K] (⟨e t i, hfix i⟩ : N)) = _
  simp only [map_sum, LinearMap.baseChange_tmul, Submodule.subtype_apply, Finsupp.sum]

/-- Over a field `k`, the maps between two finite-dimensional spaces which are linear over a
`k`-algebra `R` form a finite-dimensional space: they are among the `k`-linear maps. -/
theorem finite_linearMap_of_algebra {k R X Y : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X]
    [AddCommGroup Y] [Module k Y] [Module R Y] [IsScalarTower k R Y]
    [Module.Finite k X] [Module.Finite k Y] :
    Module.Finite k (X →ₗ[R] Y) := by
  have : IsNoetherian k (X →ₗ[k] Y) := IsNoetherian.iff_fg.mpr inferInstance
  exact Module.Finite.of_injective (LinearMap.restrictScalarsₗ k R X Y k)
    (LinearMap.restrictScalars_injective k)

end BaseChange

/-! ## The reduction -/

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

variable
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

/-- The admissibility and continuity of the tower in every degree give the level comparisons:
the fixed-vector comparison is part of the tower statement; the comparison isomorphism
`cmHarrisLambdaTowerFixedLegIso` carries the continuity of the Galois action on the fixed
vectors of the tower to the level cohomology; the Hecke multiplicity space is a subspace of
the linear maps between two finite-dimensional spaces of fixed vectors. -/
theorem cmHarrisLambdaLevelComparisonsReduction :
    CMHarrisLambdaLevelComparisonsReductionStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
      ρ U := by
  intro htower hdiv V _ _ πf hπ ℓ _ _ lam i
  obtain ⟨hfix, hadm, hcont⟩ := htower ℓ lam i hdiv
  let e := cmHarrisLambdaTowerFixedLegIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i hfix U
  have hsurj : Function.Surjective e.inv.hom.hom := by
    intro y
    refine ⟨e.hom.hom.hom y, ?_⟩
    exact congrArg (fun φ => φ.hom.hom y) e.hom_inv_id
  refine ⟨hfix, ?_, ?_⟩
  · exact ContinuousGaloisAction.hasContinuousOrbits_of_surjective e.inv.hom.hom
      (fun g x => congrArg (fun φ => φ.hom x) (e.inv.comm g)) hsurj
      (hcont (inverseOpposite U.obj))
  · have hfixTower := hadm.2 (inverseOpposite U.obj).openSubgroup
    have : Module.Finite (FiniteCompletion K lam.1)
        ((cmHarrisLambdaLevelCohomology D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam
          i).obj (op U)).V :=
      Module.Finite.of_surjective e.inv.hom.hom hsurj
    have := finite_towerExtendScalarsFixedVectors (FiniteCompletion K lam.1)
      (hH := isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
        hRigid lam i) hfix U
    have := hπ.2 (inverseOpposite U.obj).openSubgroup
    have := finite_fixedVectors_baseChangeHom (M := FiniteCompletion K lam.1) πf
      (inverseOpposite U.obj).subgroup
    exact finite_linearMap_of_algebra (k := FiniteCompletion K lam.1)
      (X := fixedVectors ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp
        πf) (inverseOpposite U.obj).subgroup)
      (Y := fixedVectors (cmHarrisLambdaTowerExtendScalars D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
        hRigid lam i (FiniteCompletion K lam.1)).V.representation
        (inverseOpposite U.obj).subgroup)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
