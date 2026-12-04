import Langlands.Representation.Archimedean.SpecialUnitaryEqualCasimirCoboundariesStatement
import Langlands.Representation.Archimedean.SpecialUnitaryRegularLaplacian
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.Shimura.PEL.HarrisTaylorCMRegularCoefficientFactorStatement
import Langlands.Shimura.Unitary.HarrisDistinguishedCasimirStatement
import Langlands.Shimura.Unitary.HarrisDistinguishedModuleProjectionStatement

/-! # The real reduction from the distinguished-factor comparisons -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra
open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Intertwining

variable {n : ℕ} {V W X F : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]

private theorem casimir_intertwine {π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V}
    {π' : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X} (T : V →ₗ[ℂ] X)
    (h : ∀ Y v, T (π Y v) = π' Y (T v)) (v : V) :
    T (slCasimir π v) = slCasimir π' (T v) := by
  simp only [slCasimir, casimirOperator_apply, map_sum, h]

private theorem functionalTensor_map (T : V →ₗ[ℂ] X) (S : W →ₗ[ℂ] F)
    (ℓ : X →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) :
    functionalTensor ℓ (TensorProduct.map T S t) = S (functionalTensor (ℓ.comp T) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [TensorProduct.map_tmul, functionalTensor, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul]
  | add s t hs ht => simp only [map_add, hs, ht]

private theorem exists_functionalTensor_ne_zero (t : V ⊗[ℂ] W) (ht : t ≠ 0) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, functionalTensor ℓ t ≠ 0 := by
  classical
  by_contra! h
  exact ht (eq_zero_of_forall_functionalTensor_eq_zero t h)

private theorem relativeCocycle_comp_of_intertwine {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    {π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ A} {π' : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ B}
    (k : LieSubalgebra ℂ (sl (Fin n) ℂ)) (T : A →ₗ[ℂ] B)
    (hT : ∀ Y v, T (π Y v) = π' Y (T v)) {q : ℕ} {f : sl (Fin n) ℂ [⋀^Fin q]→ₗ[ℂ] A}
    (hf : f ∈ relativeCocycles π k q) : T.compAlternatingMap f ∈ relativeCocycles π' k q := by
  have hfR := (Submodule.mem_inf.mp hf).1
  have hfD := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2
  rw [mem_relativeCochains_iff] at hfR
  apply Submodule.mem_inf.mpr
  refine ⟨?_, ?_⟩
  · rw [mem_relativeCochains_iff]
    refine ⟨fun x j hj => by simp [hfR.1 x j hj], fun Y hY x => ?_⟩
    simp only [LinearMap.compAlternatingMap_apply, ← hT, hfR.2 Y hY, map_sum]
  · apply LinearMap.mem_ker.mpr
    funext x
    have H := congrArg (fun g : (Fin (q + 1) → sl (Fin n) ℂ) → A => T (g x)) hfD
    simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply,
      map_add, map_sum, map_zsmul, hT, Pi.zero_apply, map_zero] at H ⊢
    exact H

end Intertwining

set_option maxHeartbeats 600000 in
private theorem harrisRelativeToSpecialUnitary
    (hCasimir : HarrisDistinguishedCasimirStatement.{0, 0, 0})
    (hCoboundaries : SpecialUnitaryEqualCasimirCoboundariesStatement.{0})
    (hV : HarrisDistinguishedModuleProjectionStatement)
    {n : ℕ} (hn : 1 < n) {I : Type} [Finite I] [DecidableEq I] (d : I)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (πK : Representation ℂ (harrisKInfinity n I d) V)
    (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : Representation ℂ (HarrisRealGroup n I d) W)
    (σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hGK : (harrisPair n I d).IsGKModule πK π) (hirr : IsIrreducibleGKModule πK π)
    (hadm : IsAdmissibleGKModule πK) (hu : IsHarrisEssentiallyUnitarizable πK π)
    (hτ : ∀ (k : harrisKInfinity n I d) X w, τ k (σ X w) = σ (harrisAd n I d k X) (τ k w))
    (i : ℕ) (hcoh : Nontrivial (harrisTensorCohomology πK π τ σ i))
    {Fc : Type} [AddCommGroup Fc] [Module ℂ Fc] [FiniteDimensional ℂ Fc]
    (σF : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ Fc)
    (hirrF : IsIrreducibleLieRepresentation σF)
    (hsepF : ∀ w : W, w ≠ 0 → ∃ S : W →ₗ[ℂ] Fc, S w ≠ 0 ∧
      ∀ Y u, S (σ (harrisDistinguishedLie d Y) u) = σF Y (S u)) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X)
      (ρX : Representation ℂ (specialUnitaryCompact n (n - 1)) X)
      (πX : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X),
      IsSpecialUnitaryGKModule n (n - 1) ρX πX ∧ IsIrreducibleGKModule ρX πX ∧
        IsAdmissibleGKModule ρX ∧ IsSpecialUnitaryUnitarizable n (n - 1) ρX πX ∧
        Nontrivial (relativeLieAlgebraCohomology (lieTensorRepresentation πX σF)
          (specialUnitaryCompactLie n (n - 1)) i) := by
  classical
  let P := harrisPair n I d
  let τK := τ.comp (harrisKInfinity n I d).subtype
  let πd := π.comp (harrisDistinguishedLie d)
  let σd := σ.comp (harrisDistinguishedLie d)
  let k := specialUnitaryCompactLie n (n - 1)
  obtain ⟨c, hcF⟩ := exists_slCasimir_eq_smul_one hirrF
  have hcW : slCasimir σd = c • (1 : Module.End ℂ W) := by
    apply LinearMap.ext
    intro w
    by_contra h
    have hn : slCasimir σd w - c • w ≠ 0 := sub_ne_zero.mpr h
    obtain ⟨S, hS, hSint⟩ := hsepF _ hn
    apply hS
    rw [map_sub, casimir_intertwine (π := σd) (π' := σF) S hSint, hcF]
    simp
  have hcV : slCasimir πd = c • (1 : Module.End ℂ V) :=
    hCasimir n d πK π τ σ hGK hirr hτ c hcW i hcoh
  let πσ := lieTensorRepresentation π σ
  have hnon : Nontrivial (P.cocycles (πK.tprod τK) πσ i) :=
    (Submodule.mkQ_surjective (P.coboundaries (πK.tprod τK) πσ i)).nontrivial
  obtain ⟨z, hz⟩ := exists_ne (0 : P.cocycles (πK.tprod τK) πσ i)
  have hzR : z.val ∈ relativeCochains πσ (harrisKAlgebra n I d) i := z.property.1.1
  have hzD : chevalleyEilenbergDifferential πσ i z.val = 0 := LinearMap.mem_ker.mp z.property.2
  let g := harrisRestrictCochain d z.val
  have hgR : g ∈ relativeCocycles (lieTensorRepresentation πd σd) k i := by
    refine ⟨harrisRestrictCochain_mem d πσ hzR, ?_⟩
    apply LinearMap.mem_ker.mpr
    funext x
    change chevalleyEilenbergDifferential (πσ.comp (harrisDistinguishedLie d)) i
      (harrisRestrictCochain d z.val) x = 0
    rw [harrisRestrictCochain_differential, hzD, Pi.zero_apply]
  have hg : g ≠ 0 := fun h => hz (Subtype.ext ((harrisRestrictCochain_eq_zero_iff d πσ hzR).1 h))
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact hg (AlternatingMap.ext h)
  let t := g x
  obtain ⟨ℓ, hℓ⟩ := exists_functionalTensor_ne_zero t hx
  obtain ⟨S, hS, hSint⟩ := hsepF _ hℓ
  let s := TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) S t
  have hs : s ≠ 0 := by
    intro h
    apply hS
    have H := functionalTensor_map (LinearMap.id : V →ₗ[ℂ] V) S ℓ t
    change functionalTensor ℓ s = _ at H
    simpa [h] using H.symm
  let u := TensorProduct.comm ℂ V Fc s
  have hU : u ≠ 0 := fun h => hs ((TensorProduct.comm ℂ V Fc).injective (h.trans (map_zero _).symm))
  obtain ⟨m, hm⟩ := exists_functionalTensor_ne_zero u hU
  let v := functionalTensor m u
  obtain ⟨X, addX, modX, ρX, πX, hGKX, hirrX, hadmX, huX, T, hT, hTK, hTint⟩ :=
    hV n hn d πK π hGK hirr hadm hu v hm
  have hTrange : T.range = ⊤ := by
    rcases hirrX.2 T.range (fun k _ ⟨w, hw⟩ => ⟨_, (hTK k w).trans (congrArg (ρX k) hw)⟩)
        (fun Y _ ⟨w, hw⟩ => ⟨_, (hTint Y w).trans (congrArg (πX Y) hw)⟩) with h | h
    · exact (hT (LinearMap.range_eq_bot.mp h ▸ map_zero T)).elim
    · exact h
  have hcX : slCasimir πX = c • (1 : Module.End ℂ X) := by
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.mp hTrange y
    rw [← casimir_intertwine (π := πd) (π' := πX) T hTint, hcV]
    simp
  let M := TensorProduct.map T S
  have hMt : M t ≠ 0 := by
    intro h
    apply hT
    have H := functionalTensor_map (LinearMap.id : Fc →ₗ[ℂ] Fc) T m u
    have He : TensorProduct.map (LinearMap.id : Fc →ₗ[ℂ] Fc) T u = 0 := by
      change TensorProduct.map _ _ (TensorProduct.comm ℂ V Fc s) = 0
      rw [TensorProduct.map_comm]
      change TensorProduct.comm ℂ X Fc (TensorProduct.map T LinearMap.id
        (TensorProduct.map LinearMap.id S t)) = 0
      rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
      change TensorProduct.comm ℂ X Fc (M t) = 0
      rw [h, map_zero]
    simpa [He, v] using H.symm
  have hM (Y : sl (Fin n) ℂ) (w : V ⊗[ℂ] W) :
      M (lieTensorRepresentation πd σd Y w) = lieTensorRepresentation πX σF Y (M w) := by
    induction w using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [M, lieTensorRepresentation_tmul, map_add, TensorProduct.map_tmul, πd, σd,
        LieHom.comp_apply, hTint]
      rw [hSint]
    | add u w hu hw => simp only [map_add, hu, hw]
  let f := M.compAlternatingMap g
  let z' : relativeCocycles (lieTensorRepresentation πX σF) k i :=
    ⟨f, relativeCocycle_comp_of_intertwine k M hM hgR⟩
  have hz' : z' ≠ 0 := fun h => hMt (congrArg (fun z => z.val x) h)
  have hbot : relativeCoboundaries (lieTensorRepresentation πX σF) k i = ⊥ :=
    hCoboundaries n (n - 1) ρX πX huX σF hirrF c hcX hcF i
  have hQ : Nontrivial (relativeLieAlgebraCohomology (lieTensorRepresentation πX σF) k i) := by
    refine not_subsingleton_iff_nontrivial.mp ?_
    intro h
    have htop : relativeCoboundaries (lieTensorRepresentation πX σF) k i = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp h
    have hmem : z' ∈ relativeCoboundaries (lieTensorRepresentation πX σF) k i :=
      htop ▸ Submodule.mem_top
    have hmem' : z' ∈ (⊥ : Submodule ℂ (relativeCocycles (lieTensorRepresentation πX σF) k i)) :=
      hbot ▸ hmem
    exact hz' (by simpa only [Submodule.mem_bot] using hmem')
  exact ⟨X, addX, modX, ρX, πX, hGKX, hirrX, hadmX, huX, hQ⟩

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option maxHeartbeats 600000 in
/-- The factor comparisons and the vanishing of equal-Casimir coboundaries imply the
real reduction with the original Harris cohomology and coefficient objects. -/
theorem cmHarrisMatsushimaRealReduction_of_factor_inputs
    (hCasimir : HarrisDistinguishedCasimirStatement.{0, 0, 0})
    (hCoboundaries : SpecialUnitaryEqualCasimirCoboundariesStatement.{0})
    (hV : HarrisDistinguishedModuleProjectionStatement)
    (hW : CMHarrisRegularCoefficientFactorStatement D C ρ) :
    CMHarrisMatsushimaRealReductionStatement D C ρ := by
  classical
  intro _ hρ hreg _ i V _ _ πK π σ hGK hirr hadm hu hσ hcoh
  obtain ⟨hτ, Fc, addF, modF, finF, σF, hirrF, hregF, hsepF⟩ := hW hρ hreg σ hσ
  obtain ⟨X, addX, modX, ρX, πX, hGKX, hirrX, hadmX, huX, hQ⟩ :=
    harrisRelativeToSpecialUnitary hCasimir hCoboundaries hV C.rank_gt_one C.distinguished
      πK π (cmHarrisRealCoefficientRep D C ρ) σ hGK hirr hadm hu hτ i hcoh σF hirrF hsepF
  exact ⟨X, addX, modX, ρX, πX, Fc, addF, modF,
    finF, σF, hGKX, hirrX, hadmX, huX, hirrF, hregF, hQ⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
