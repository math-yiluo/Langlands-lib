import Langlands.Representation.Archimedean.GKConstituentExactSequence
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedEquivalence
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardBlockRefinement

/-! # Constituents of inductions of standard modules -/

open scoped Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
  Langlands.LocalFactor.Archimedean
open ConstituentCompression RealLeviSlices
open HarishChandraPair (mem_coefficientIntertwiners)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The instance of induction in stages in which the inner normalized
inductions carry no twists of their inducing blocks. -/
abbrev BlockInductionStagesAtZeroFor (F : Type) [RCLike F] [MeasurableSpace F] : Prop :=
  ∀ (n : ℕ) (B : BlockShape n) (π : Blocks F B) (C : BlockRefinement B)
    (δ : ∀ i, Blocks F (C i)) (s : Fin B.length → ℂ),
    (∀ i, IsProductPresentation (π i) (C i) (δ i) 0) →
    let e := B.flattenBlockEquiv C
    ∃ T : InducedMap (B' := B.flatten C) π s (fun k => δ (e.symm k).1 (e.symm k).2)
        (fun k => s (e.symm k).1),
      Function.Bijective T.val

/-- Induction in stages with zero inner twists copies each outer twist to its
refined factors. -/
theorem blockInductionStagesAtZero {F : Type} [RCLike F] [MeasurableSpace F]
    (κ : ∀ n : ℕ, LeviTensor.CompactFactor F n) : BlockInductionStagesAtZeroFor F := by
  intro n B π C δ s hprod
  choose T hT hbij using hprod
  let e (i : Fin B.length) := LinearEquiv.ofBijective (T i) (hbij i)
  let E (i : Fin B.length) := (e i).symm
  let v (i : Fin B.length) : Fin (C i).length → ℝ := 0
  have hE (i : Fin B.length) : (E i).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners (π i).gkRep (π i).gkLie
        (inducedRep (δ i) fun j => (v i j : ℂ))
        (inducedLie (δ i) fun j => (v i j : ℂ)) :=
    LeviTensor.symm_mem_coefficientIntertwiners (e i) (hT i)
  let L := refinementEquiv π C δ v E hE s (κ n) (fun i => κ (B.size i))
  have hL : ∃ T : InducedMap π s (flattenedBlocks (S := C) δ) (refinedParameter B C v s),
      Function.Bijective T.val :=
    ⟨⟨L.toLinearMap, refinementEquiv_mem_coefficientIntertwiners π C δ v E hE s
      (κ n) (fun i => κ (B.size i))⟩, L.bijective⟩
  have hs : refinedParameter B C v s = fun k => s ((B.flattenBlockEquiv C).symm k).1 := by
    funext k
    simp [refinedParameter, v]
  rw [hs] at hL
  exact hL

variable {n : ℕ} {B : BlockShape n} {J : Type*} [AddCommGroup J] [Module ℂ J]

/-- Inducing real standard blocks has the same constituents as the standard
module of the twisted union. -/
theorem realStandardGKConstituent_iff_induced (hstages : BlockInductionStagesAtZeroFor ℝ)
    (ds : Fin B.length → List RealBlock)
    (hr : ∀ i, realRank (ds i) = B.size i)
    (hw : ∀ i d, RealBlock.induced d ∈ ds i → 0 < d.weight)
    (v : Fin B.length → ℝ)
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ J} :
    let es := twistedParameterUnion twistBlock ds v
    let A : Blocks ℝ B := fun i => realStandardBlock (B.size i) (ds i)
    let s : Fin B.length → ℂ := fun i => (v i : ℂ)
    IsGKConstituent (realStandardRep n es) (realStandardLie n es) σ τ ↔
      IsGKConstituent (inducedRep A s) (inducedLie A s) σ τ := by
  intro es A s
  obtain ⟨E, hE⟩ := exists_realRefinedStandardEquiv ds hr hw v
  obtain ⟨hEK, hEL⟩ := mem_coefficientIntertwiners.mp hE
  obtain ⟨T, hT⟩ := hstages n B A (fun i => realStandardShape (ds i) (hr i))
    (fun i => realStandardFactors (ds i) (hr i)) s
    (fun i => realStandardBlock_isProductPresentation (ds i) (hr i) (hw i))
  obtain ⟨hTK, hTL⟩ := mem_coefficientIntertwiners.mp T.prop
  exact ⟨fun h => (h.of_bijective E.toLinearMap E.bijective hEK hEL)
      |>.of_surjective T.val hT.surjective hTK hTL,
    fun h => (h.of_bijective T.val hT hTK hTL)
      |>.of_surjective E.toLinearMap E.surjective hEK hEL⟩

/-- Inducing complex standard blocks has the same constituents as the standard
module of the twisted union. -/
theorem complexStandardGKConstituent_iff_induced (hstages : BlockInductionStagesAtZeroFor ℂ)
    (ds : Fin B.length → List ComplexCharacterData)
    (hr : ∀ i, (ds i).length = B.size i) (v : Fin B.length → ℝ)
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ J} :
    let es := twistedParameterUnion (fun v x => characterOfParams x.weight (x.exponent + v)) ds v
    let A : Blocks ℂ B := fun i => complexStandardModuleBlock (B.size i) (ds i)
    let s : Fin B.length → ℂ := fun i => (v i : ℂ)
    IsGKConstituent (complexStandardRep n es) (complexStandardLie n es) σ τ ↔
      IsGKConstituent (inducedRep A s) (inducedLie A s) σ τ := by
  intro es A s
  obtain ⟨E, hE⟩ := exists_complexRefinedStandardEquiv ds hr v
  obtain ⟨hEK, hEL⟩ := mem_coefficientIntertwiners.mp hE
  obtain ⟨T, hT⟩ := hstages n B A (fun i => complexStandardShape (ds i) (hr i))
    (fun i => complexStandardFactors (ds i) (hr i)) s
    (fun i => complexStandardModuleBlock_isProductPresentation (ds i) (hr i))
  obtain ⟨hTK, hTL⟩ := mem_coefficientIntertwiners.mp T.prop
  exact ⟨fun h => (h.of_bijective E.toLinearMap E.bijective hEK hEL)
      |>.of_surjective T.val hT.surjective hTK hTL,
    fun h => (h.of_bijective T.val hT hTK hTL)
      |>.of_surjective E.toLinearMap E.surjective hEK hEL⟩

end Langlands.NormalizedIntertwining.Archimedean
