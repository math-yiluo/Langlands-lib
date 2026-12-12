import Langlands.Algebra.EnvelopingRadialSymbol
import Langlands.Representation.RealReductive.ChamberRadialEnveloping
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Representation.RealReductive.ParabolicLeviTrace
import Langlands.Representation.RealReductive.SplitTracePositivity

/-! # The split principal symbol of a chamber radial operator -/

noncomputable section

set_option autoImplicit false

universe u v w x

open scoped TensorProduct
open LieAlgebra Langlands.Algebra.UniversalEnveloping
open Langlands.Algebra.IsPositiveAdjointForm

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "𝔤" => R.lieAlgebra
local notation "𝔤ℂ" => R.complexLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ))
local notation "Ω" => Subtype (fun H : P.splitPart => H ∈ P.openPositiveChamber)

/-- The trace projection of the real Lie algebra onto the split component. -/
def chamberRealSplitProjection : 𝔤 →ₗ[ℝ] P.splitPart :=
  (P.splitProj.codRestrict P.splitPart P.splitProj_mem).comp R.lieAlgebra.toSubmodule.subtype

@[simp] theorem chamberRealSplitProjection_splitLieMap (H : P.splitPart) :
    P.chamberRealSplitProjection (P.splitLieMap H) = H :=
  Subtype.ext (P.splitProj_of_mem H.property)

private theorem chamberRealSplitProjection_eq_zero_of_trace {X : 𝔤}
    (hX : ∀ H : P.splitPart, traceForm (X : 𝔸) (H : 𝔸) = 0) :
    P.chamberRealSplitProjection X = 0 := by
  apply Subtype.ext
  change P.splitProj (X : 𝔸) = 0
  by_contra hne
  have hmem := P.splitProj_mem (X : 𝔸)
  have h := P.involutionTraceForm_sub_splitProj (X : 𝔸) hmem
  rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ hmem, traceForm_sub_left,
    hX ⟨_, hmem⟩, zero_sub, mul_eq_zero] at h
  exact (P.traceForm_self_pos_of_mem hmem hne).ne' (neg_eq_zero.mp (h.resolve_left two_ne_zero))

private theorem splitLieMap_lie (X Y : P.splitPart) :
    ⁅P.splitLieMap X, P.splitLieMap Y⁆ = 0 :=
  Subtype.ext (sub_eq_zero.mpr (P.commute _ X.property _ Y.property))

private theorem chamberRealSplitProjection_lie_eq_zero {X : 𝔤} (Y : 𝔤)
    (hX : ∀ H : P.splitPart, ⁅X, P.splitLieMap H⁆ = 0) :
    P.chamberRealSplitProjection ⁅X, Y⁆ = 0 := by
  apply P.chamberRealSplitProjection_eq_zero_of_trace
  intro H
  have hc : (X : 𝔸) * H = (H : 𝔸) * X :=
    sub_eq_zero.mp (congrArg Subtype.val (hX H))
  change traceForm ((X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸)) (H : 𝔸) = 0
  rw [traceForm_sub_left, sub_eq_zero]
  calc
    traceForm ((X : 𝔸) * Y) H = traceForm (X : 𝔸) ((Y : 𝔸) * H) := by
      simp only [traceForm, mul_assoc]
    _ = traceForm ((Y : 𝔸) * H) X := traceForm_comm _ _
    _ = traceForm ((Y : 𝔸) * X) H := by
      simp only [traceForm, mul_assoc, hc]

/-- The complex linear extension of the split projection. -/
def chamberSplitProjection : 𝔤ℂ →ₗ[ℂ] ℂ ⊗[ℝ] P.splitPart :=
  P.chamberRealSplitProjection.baseChange ℂ

@[simp] theorem chamberSplitProjection_splitLieMap (c : ℂ) (H : P.splitPart) :
    P.chamberSplitProjection (c ⊗ₜ[ℝ] P.splitLieMap H) = c ⊗ₜ[ℝ] H := by
  simp [chamberSplitProjection]

/-- Brackets with an element that centralizes the split subspace have zero split projection. -/
theorem chamberSplitProjection_lie_eq_zero {X : 𝔤ℂ} (Y : 𝔤ℂ)
    (hX : ∀ H : P.splitPart, ⁅X, (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H⁆ = 0) :
    P.chamberSplitProjection ⁅X, Y⁆ = 0 := by
  have hre (H : P.splitPart) : ⁅reTensor 𝔤 X, P.splitLieMap H⁆ = 0 := by
    rw [← reTensor_lie_tmul, hX, map_zero]
  have him (H : P.splitPart) : ⁅imTensor 𝔤 X, P.splitLieMap H⁆ = 0 := by
    rw [← imTensor_lie_tmul, hX, map_zero]
  induction Y using TensorProduct.inductionOn with
  | tmul c Z =>
    nth_rewrite 1 [← one_tmul_re_add_I_tmul_im X]
    simp only [add_lie, ExtendScalars.bracket_tmul, map_add, chamberSplitProjection,
      LinearMap.baseChange_tmul, P.chamberRealSplitProjection_lie_eq_zero Z hre,
      P.chamberRealSplitProjection_lie_eq_zero Z him, TensorProduct.tmul_zero, add_zero]
  | add Y Z hY hZ =>
    have h : ⁅X, (Y + Z : 𝔤ℂ)⁆ = ⁅X, (Y : 𝔤ℂ)⁆ + ⁅X, (Z : 𝔤ℂ)⁆ := lie_add X Y Z
    rw [h, map_add, hY, hZ, add_zero]

private theorem chamberSplitProjection_compact {X : 𝔤ℂ} (hX : X ∈ R.compactRadialGenerators) :
    P.chamberSplitProjection X = 0 := by
  obtain ⟨V, rfl⟩ := hX
  have h : P.chamberRealSplitProjection V = 0 := by
    apply P.chamberRealSplitProjection_eq_zero_of_trace
    intro H
    have hform : involutionTraceForm R.dagger (H : 𝔸) (V : 𝔸) = 0 := by
      rw [involutionTraceForm_apply, R.mem_realKAlgebra.mp V.property,
        P.dagger_eq _ H.property, neg_mul, map_neg]
      change traceForm (H : 𝔸) (V : 𝔸) + -traceForm (V : 𝔸) (H : 𝔸) = 0
      rw [traceForm_comm (H : 𝔸), add_neg_cancel]
    rw [P.involutionTraceForm_of_split _ H.property, mul_eq_zero] at hform
    exact hform.resolve_left two_ne_zero
  simp [chamberSplitProjection, h]

private theorem chamberSplitProjection_root {X : 𝔤ℂ} (hX : X ∈ P.positiveRadialGenerators) :
    P.chamberSplitProjection X = 0 := by
  obtain ⟨α, V, rfl⟩ := hX
  have h := P.chamberRealSplitProjection_lie_eq_zero (X := P.splitLieMap P.regularElement)
    (P.rootLieMap α.val V) (P.splitLieMap_lie P.regularElement)
  have heig : ⁅P.splitLieMap P.regularElement, P.rootLieMap α.val V⁆ =
      α.val P.regularElement • P.rootLieMap α.val V :=
    Subtype.ext ((P.mem_rootSpace.mp V.property).2 P.regularElement)
  rw [heig, map_smul] at h
  have hzero := (smul_eq_zero.mp h).resolve_left α.property.2.ne'
  simp [chamberSplitProjection, hzero]

variable {I : Type w} (b : Module.Basis I ℝ P.splitPart)

/-- The split projection with each projected vector written as a linear polynomial. -/
def chamberSplitLinearSymbol : 𝔤ℂ →ₗ[ℂ] MvPolynomial I ℂ :=
  ((b.baseChange ℂ).constr ℂ MvPolynomial.X).comp P.chamberSplitProjection

private theorem commute_splitBasisGenerators (i j : I) :
    Commute (gen ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i)))
      (gen ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b j))) := by
  have h := (gen).map_lie ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i))
    ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b j))
  rw [ExtendScalars.bracket_tmul, P.splitLieMap_lie, TensorProduct.tmul_zero, map_zero,
    Ring.lie_def] at h
  exact sub_eq_zero.mp h.symm

/-- Evaluate a polynomial in the commuting enveloping generators of a real split basis. -/
def chamberSplitLift : MvPolynomial I ℂ →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ 𝔤ℂ := by
  let g : I → U := fun i => gen ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i))
  let S := Algebra.adjoin ℂ (Set.range g)
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact P.commute_splitBasisGenerators b i j)
  letI : CommSemiring S := { toSemiring := inferInstance, mul_comm := mul_comm' }
  exact S.val.comp (MvPolynomial.aeval (fun i => ⟨g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : I → S))

@[simp] theorem chamberSplitLift_X (i : I) :
    P.chamberSplitLift b (MvPolynomial.X i) = gen ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i)) := by
  simp [chamberSplitLift]

theorem chamberSplitLift_linearSymbol {X : 𝔤ℂ} (hX : X ∈ P.splitRadialGenerators) :
    P.chamberSplitLift b (P.chamberSplitLinearSymbol b X) = gen X := by
  let σ : (ℂ ⊗[ℝ] P.splitPart) →ₗ[ℂ] MvPolynomial I ℂ :=
    (b.baseChange ℂ).constr ℂ MvPolynomial.X
  have he : (P.chamberSplitLift b).toLinearMap.comp σ =
      (gen).toLinearMap.comp (P.splitLieMap.baseChange ℂ) := by
    apply (b.baseChange ℂ).ext
    intro i
    simp only [LinearMap.comp_apply, σ, Module.Basis.constr_basis,
      AlgHom.toLinearMap_apply, P.chamberSplitLift_X, LieHom.coe_toLinearMap]
    rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  obtain ⟨H, rfl⟩ := hX
  change (P.chamberSplitLift b).toLinearMap.comp σ
      (P.chamberSplitProjection ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H)) = _
  rw [he, P.chamberSplitProjection_splitLieMap]
  rfl

theorem chamberSplitLinearSymbol_eq_zero {X : 𝔤ℂ}
    (hX : X ∈ P.positiveRadialGenerators ∪ R.compactRadialGenerators) :
    P.chamberSplitLinearSymbol b X = 0 := by
  rcases hX with hX | hX
  · simp [chamberSplitLinearSymbol, P.chamberSplitProjection_root hX]
  · simp [chamberSplitLinearSymbol, P.chamberSplitProjection_compact hX]

/-- Subtracting the lifted split symbol of a chamber radial operator lowers its split order. -/
theorem constant_sub_chamberSplitLift_radialPrincipalSymbol_mem_on
    {s : Set (P.simpleRestrictedRoots → ℂ)} (hs : s ⊆ P.radialRootRegularDomain)
    (hP : P.IsMinimal) {J : Type x} [Fintype J] [DecidableEq J] (a : Module.Basis J ℂ 𝔤ℂ)
    {l : List J} (hl : l.Nodup) (hall : ∀ j, j ∈ l) {d : ℕ} {Y : U}
    (hY : Y ∈ degreeFiltration ℂ 𝔤ℂ (d + 1)) :
    (fun _ : Ω => Y - P.chamberSplitLift b
      (radialPrincipalSymbol a hl hall (P.chamberSplitLinearSymbol b) (d + 1) Y)) ∈
        P.chamberRadialFiltrationOn s (d + 1) d :=
  constant_sub_lift_radialPrincipalSymbol_mem a hl hall (P.chamberSplitLinearSymbol b)
    P.chamberRadialAdjoint (P.chamberRadialCoefficientsOn s) P.splitRadialGenerators
    R.compactRadialGenerators P.positiveRadialGenerators (P.span_radialGenerators_eq_top hP)
    (P.hasRadialGeneratorReductionOn hs) (fun _ => P.chamberSplitLinearSymbol_eq_zero b)
    (P.chamberSplitLift b) (fun _ => P.chamberSplitLift_linearSymbol b) hY

theorem constant_sub_chamberSplitLift_radialPrincipalSymbol_mem
    (hP : P.IsMinimal) {J : Type x} [Fintype J] [DecidableEq J] (a : Module.Basis J ℂ 𝔤ℂ)
    {l : List J} (hl : l.Nodup) (hall : ∀ j, j ∈ l) {d : ℕ} {Y : U}
    (hY : Y ∈ degreeFiltration ℂ 𝔤ℂ (d + 1)) :
    (fun _ : Ω => Y - P.chamberSplitLift b
      (radialPrincipalSymbol a hl hall (P.chamberSplitLinearSymbol b) (d + 1) Y)) ∈
        P.chamberRadialFiltration (d + 1) d :=
  P.constant_sub_chamberSplitLift_radialPrincipalSymbol_mem_on b
    P.unitPolydisc_subset_radialRootRegularDomain hP a hl hall hY

end Langlands.RealReductive.ParabolicPair
