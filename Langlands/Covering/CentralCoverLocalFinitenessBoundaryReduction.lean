import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Covering.CentralCoverUniformGrowthCompare
import Langlands.Analysis.Meromorphic.FredholmExactFiber
import Langlands.Analysis.Meromorphic.ReproducingFredholm

/-! # A compact boundary reduction for covering local finiteness -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry Set ContinuousLinearMap
open scoped CategoryTheory.MonObj Manifold

namespace Langlands.Covering.CentralCover.CoverLocalFinitenessData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {iT : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
  [∀ α, IsAffine (Ua α).X.left] {uMap : ∀ α, Ua α ⟶ G}
  [∀ α, IsClosedImmersion (uMap α).hom.hom.left]
  {t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp}
  {r n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  {z : Fin r → AdelicGroupPoints F T.toGrp}
  (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) r n W)
  (hπ : IsFiniteCentralCovering π) (D : LocalFinitenessCoverData π σ iT ν uMap t z)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (L : Subgroup E)

local notation "Growth[" R "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "eval[" R "]" => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L

/-- The coefficient of a test function after dividing by the eigenvalue. -/
def normalizedCoefficient (i : X.Idx) (k : Fin (X.m i)) (s : W) : ℂ :=
  X.b i k s / X.c i s

/-- The smoothing operator for the normalized convolution equation at `s`. -/
def combinedSmoothing {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {i : X.Idx} {R : ℝ} (K : Fin (X.m i) → B →L[ℂ] Growth[R]) (s : W) :
    B →L[ℂ] Growth[R] :=
  haveI := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  haveI := UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  ∑ k, X.normalizedCoefficient i k s • K k

/-- Hilbert equations and smoothing maps whose lifted solutions reproduce the
normalized convolution equation on the covering. At the base point the boundary
operator vanishes on the kernel of the combined smoothing map. -/
structure BoundaryModel (i : X.Idx) (s₀ : W)
    (B : Type v) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (C : Type w) [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C] where
  S : Set W
  isOpen_S : IsOpen S
  mem_S : s₀ ∈ S
  R₀ : ℝ
  lhs : W → B →L[ℂ] C
  rhs : W → B →L[ℂ] C
  holomorphic_lhs : IsHolomorphicOperatorFamilyOn 𝓘(ℂ, Fin n → ℂ) lhs S
  holomorphic_rhs : IsHolomorphicOperatorFamilyOn 𝓘(ℂ, Fin n → ℂ) rhs S
  embedding_lhs : Topology.IsEmbedding (lhs s₀)
  compact_rhs : IsCompactOperator (rhs s₀)
  K : Fin (X.m i) → B →L[ℂ] Growth[R₀]
  compatible : ∀ x, X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L K s₀ x = 0 →
    rhs s₀ x = 0
  lift_solution : ∀ s ∈ S, ∀ R, R₀ ≤ R → ∀ f ∈ X.solutions hπ D rho hN hrho hsmooth hcalc R L s,
    ∃ x : B, lhs s x = rhs s x ∧
      ∀ e, eval[R₀] e (X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L K s x) =
        ∑ k, X.normalizedCoefficient i k s * coverRightConvolution hπ (X.h i k)
          (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f) e

/-- A compact boundary model gives finite type for the actual covering equations
on one neighbourhood for all growth exponents at least `model.R₀`. -/
theorem finiteType_on_of_boundaryModel (hX : X.IsAdmissible π) {i : X.Idx} {s₀ : W}
    (hi : X.c i s₀ ≠ 0)
    {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {C : Type w} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (model : X.BoundaryModel hπ D rho hN hrho hsmooth hcalc L i s₀ B C) :
    ∃ U : Set W, IsOpen U ∧ s₀ ∈ U ∧ ∀ R : ℝ, model.R₀ ≤ R →
      IsFiniteTypeOn 𝓘(ℂ, Fin n → ℂ) (X.solutions hπ D rho hN hrho hsmooth hcalc R L) U := by
  let S := model.S ∩ {s | X.c i s ≠ 0}
  have hc : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (X.c i) univ :=
    hX.2.2.1 i (ContinuousLinearMap.id ℂ ℂ)
  have hS : IsOpen S :=
    model.isOpen_S.inter (isOpen_ne_fun (continuousOn_univ.mp hc.continuousOn) continuous_const)
  have hs₀ : s₀ ∈ S := ⟨model.mem_S, hi⟩
  have hb (k : Fin (X.m i)) :
      MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (X.normalizedCoefficient i k) S := by
    have hbk : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (X.b i k) univ :=
      hX.2.1 i k (ContinuousLinearMap.id ℂ ℂ)
    exact (hbk.mono (subset_univ S)).div (hc.mono (subset_univ S)) (fun _ hs => hs.2)
  let A (s : W) := model.lhs s - model.rhs s
  let K := X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L model.K
  have hA : IsHolomorphicOperatorFamilyOn 𝓘(ℂ, Fin n → ℂ) A S := by
    intro x φ
    refine (((model.holomorphic_lhs x φ).sub (model.holomorphic_rhs x φ)).mono
      (inter_subset_left : S ⊆ model.S)).congr fun s _ => ?_
    change φ ((model.lhs s - model.rhs s) x) = φ (model.lhs s x) - φ (model.rhs s x)
    rw [sub_apply, map_sub]
  have hleft : (model.lhs s₀).HasLeftInverse := by
    obtain ⟨c, hanti⟩ := (model.lhs s₀).antilipschitz_of_isEmbedding model.embedding_lhs
    have hclosed : IsClosed (range (model.lhs s₀)) :=
      hanti.isClosed_range (model.lhs s₀).uniformContinuous
    let : CompleteSpace (model.lhs s₀).range := hclosed.completeSpace_coe
    exact HasLeftInverse.of_injective_of_isClosed_range_of_closedComplement_range
      model.embedding_lhs.injective hclosed (model.lhs s₀).range.isTopCompl_orthogonal.closedComplemented
  let leftInv := hleft.leftInverse
  have hcompact : IsCompactOperator (leftInv ∘L A s₀ - ContinuousLinearMap.id ℂ B) := by
    have hcomp : leftInv ∘L model.lhs s₀ = ContinuousLinearMap.id ℂ B :=
      ContinuousLinearMap.ext hleft.leftInverse_leftInverse
    have heq : leftInv ∘L A s₀ - ContinuousLinearMap.id ℂ B = -(leftInv ∘L model.rhs s₀) := by
      change leftInv ∘L (model.lhs s₀ - model.rhs s₀) - ContinuousLinearMap.id ℂ B =
        -(leftInv ∘L model.rhs s₀)
      rw [comp_sub, hcomp]
      abel
    rw [heq]
    exact (model.compact_rhs.clm_comp leftInv).neg
  have hsep (f : Growth[model.R₀]) (hf : ∀ e : E, eval[model.R₀] e f = 0) : f = 0 := by
    apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho model.R₀ L
    funext e
    exact hf e
  obtain ⟨U, hUS, hUo, hsU, m, ℓ, hℓ, hℓi, hℓk, hℓ₀⟩ :=
    exactFiberFredholmCriterion hS hA hs₀ leftInv hcompact
  let Λ : W → (Fin m → ℂ) →L[ℂ] Growth[model.R₀] := fun s => K s ∘L ℓ s
  have hΛ : IsHolomorphicOperatorFamilyOn 𝓘(ℂ, Fin n → ℂ) Λ U := by
    have := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho model.R₀
      L hπ.isCoveringMap
    have := UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc rho π σ hN hrho model.R₀
      L hπ.isCoveringMap
    exact hℓ.finset_smul_comp Finset.univ model.K (fun k _ => (hb k).mono hUS)
  have hΛ₀ : Function.Injective (Λ s₀) := by
    have hker : (Λ s₀).ker = ⊥ := by
      refine le_antisymm (fun x hx => ?_) bot_le
      rw [Submodule.mem_bot]
      have hm : ℓ s₀ x ∈ (A s₀).ker := by
        change ℓ s₀ x ∈ ((A s₀).ker : Set B)
        rw [← hℓ₀]
        exact ⟨x, rfl⟩
      have hrhs : model.rhs s₀ (ℓ s₀ x) = 0 := model.compatible _ hx
      have hlhs : model.lhs s₀ (ℓ s₀ x) = 0 := by
        have heq : model.lhs s₀ (ℓ s₀ x) - model.rhs s₀ (ℓ s₀ x) = 0 := hm
        simpa only [hrhs, sub_zero] using heq
      apply hℓi s₀ hsU
      apply model.embedding_lhs.injective
      simpa only [map_zero] using hlhs
    exact LinearMap.ker_eq_bot.mp hker
  obtain ⟨V, hVU, hVo, hsV, hΛi⟩ := hΛ.exists_open_injective hUo hsU hΛ₀ (eval[model.R₀]) hsep
  refine ⟨V, hVo, hsV, fun R hR => ?_⟩
  let wR := UniformGrowthFrechetSpace.weakenCLM hsmooth hcalc rho π σ hN hrho hπ.isCoveringMap
    hR (le_refl L)
  have hwR : Function.Injective wR := by
    intro f g hfg
    apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho model.R₀ L
    exact congrArg (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L) hfg
  refine ⟨m, fun s => wR ∘L Λ s, fun x φ => (hΛ x (φ ∘L wR)).mono hVU,
    fun s hs => hwR.comp (hΛi s hs), ?_⟩
  intro s hs f hf
  have hsS := hUS (hVU hs)
  obtain ⟨x, hμν, hK⟩ := model.lift_solution s hsS.1 R hR f hf
  have hx : A s x = 0 := sub_eq_zero.mpr hμν
  obtain ⟨b, hb'⟩ := hℓk s (hVU hs) x hx
  have hf' : wR (K s x) = f := by
    apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
    funext e
    change eval[model.R₀] e (K s x) = eval[R] e f
    have heq := hf.1 i e
    rw [hK e]
    simp only [normalizedCoefficient, div_eq_inv_mul, mul_assoc]
    rw [← Finset.mul_sum, heq, ← mul_assoc, inv_mul_cancel₀ hsS.2, one_mul]
    rfl
  exact ⟨b, by change wR (K s (ℓ s b)) = f; rw [hb', hf']⟩

end Langlands.Covering.CentralCover.CoverLocalFinitenessData
