import Langlands.GroupScheme.Rational.NormOneDefectScalarExtension
import Langlands.ClassFieldTheory.Global.ArchimedeanNormPowerApproximation

/-! # Lifting through the cubic norm-one kernel after scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry groupCohomology
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.IsCentralIsogeny

open Langlands.Algebra
open Langlands.ClassFieldTheory.Local
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem exists_normOne_primitive_of_cubic_torsion_primitive
    {K D N : Type u} [Field K] [Field D] [Field N] [Algebra K D] [Algebra K N]
    [FiniteDimensional K D] (hD : Module.finrank K D = 3)
    (a : Gal(N/K) → (D ⊗[K] N)ˣ) (ha : ∀ σ, a σ ^ 2 = 1)
    (hc : ∀ σ τ, tensorNormUnits K D N (tensorDifferential a σ τ) = 1) :
    ∃ p : Gal(N/K) → (D ⊗[K] N)ˣ, (∀ σ, p σ ^ 2 = 1) ∧
      (∀ σ, tensorNormUnits K D N (p σ) = 1) ∧
      ∀ σ τ, tensorDifferential p σ τ = tensorDifferential a σ τ := by
  let Nrm := tensorNormUnits K D N
  let b (σ : Gal(N/K)) : (D ⊗[K] N)ˣ := scalarTensorUnit (Nrm (a σ))
  have hN (σ : Gal(N/K)) : Nrm (a σ) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hb₁ (σ : Gal(N/K)) : b σ ^ 2 = 1 := by
    dsimp only [b]
    rw [← map_pow, hN, map_one]
  have hb₂ (σ : Gal(N/K)) : Nrm (b σ) = Nrm (a σ) := by
    change tensorNormUnits K D N (scalarTensorUnit (Nrm (a σ))) = _
    rw [tensorNormUnits_scalarTensorUnit, hD, show (3 : ℕ) = 2 + 1 by decide,
      pow_succ, hN, one_mul]
  have hact (σ : Gal(N/K)) (s : Nˣ) : tensorAction K D N σ (scalarTensorUnit s) =
      (scalarTensorUnit (σ • s) : (D ⊗[K] N)ˣ) := rfl
  have hb (σ τ : Gal(N/K)) : tensorDifferential b σ τ = 1 := by
    have h := tensorNorm_isMulCocycle a hc σ τ
    change Nrm (a (σ * τ)) = σ • Nrm (a τ) * Nrm (a σ) at h
    dsimp only [tensorDifferential, b]
    rw [hact, ← map_div, ← map_mul, h]
    simp
  refine ⟨fun σ => a σ / b σ, ?_, ?_, ?_⟩
  · intro σ
    rw [div_pow, ha, hb₁, div_self']
  · intro σ
    change Nrm (a σ / b σ) = 1
    rw [map_div, hb₂, div_self']
  · intro σ τ
    change tensorAction K D N σ (a τ / b τ) / (a (σ * τ) / b (σ * τ)) *
      (a σ / b σ) = _
    rw [map_div, div_div_div_comm, div_mul_div_comm]
    change tensorDifferential a σ τ / tensorDifferential b σ τ = _
    rw [hb, div_one]

section Transfer

variable {F B K D L M N : Type u} [Field F] [Field B] [Field K] [Field D] [Field L]
  [Field M] [Field N] [Algebra F B] [Algebra F K] [Algebra F L] [Algebra F M] [Algebra F N]
  [Algebra K D] [Algebra K M] [Algebra K N] [Algebra L M] [Algebra L N] [Algebra M N]
  [IsScalarTower F K M] [IsScalarTower F K N] [IsScalarTower F L M] [IsScalarTower F L N]
  [IsScalarTower K M N] [IsScalarTower L M N]
  (e : K ⊗[F] B ≃ₐ[K] D)

/-- Coefficient extension commutes with the tensor-unit transport. -/
private theorem extend_transferTensorUnit (x : (B ⊗[F] L)ˣ) :
    extendTensorUnit N (transferTensorUnit (M := M) e x) = transferTensorUnit (M := N) e x := by
  apply Units.ext
  let c (P : Type u) [Field P] [Algebra K P] :=
    Algebra.TensorProduct.congr e (AlgEquiv.refl : P ≃ₐ[K] P)
  change Algebra.TensorProduct.lTensor (S := D) D (IsScalarTower.toAlgHom K M N)
      (c M (WeilGm.baseChangeTensorEquiv F K B M
        (Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F L M) x))) =
    c N (WeilGm.baseChangeTensorEquiv F K B N
      (Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F L N) x))
  generalize (x : B ⊗[F] L) = t
  induction t using TensorProduct.inductionOn with
  | tmul b l =>
    change Algebra.TensorProduct.lTensor (S := D) D (IsScalarTower.toAlgHom K M N)
      (c M (WeilGm.baseChangeTensorEquiv F K B M (b ⊗ₜ[F] algebraMap L M l))) =
      c N (WeilGm.baseChangeTensorEquiv F K B N (b ⊗ₜ[F] algebraMap L N l))
    simp only [c, WeilGm.baseChangeTensorEquiv_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply]
    change (e ((1 : K) ⊗ₜ[F] b)) ⊗ₜ[K] algebraMap M N (algebraMap L M l) = _
    rw [← IsScalarTower.algebraMap_apply L M N]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Transfer

variable {F B K D L M : Type u} [Field F] [Field B] [Field K] [Field D] [Field L] [Field M]
  [Algebra F B] [Algebra F K] [Algebra F L] [Algebra F M]
  [Algebra K D] [Algebra K M] [Algebra L M] [IsScalarTower F K M] [IsScalarTower F L M]
  [Algebra D M] [IsScalarTower K D M] [FiniteDimensional F B] [FiniteDimensional K D]
  [FiniteDimensional K M] [IsGalois K M] [IsGalois F L] [Algebra.IsSeparable K D] [CharZero K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {f : G ⟶ H}
  (hf : IsCentralIsogeny f) {ξ : Cocycle H (GaloisCocycle.cover F L)} (d : hf.GaloisLift ξ)
  (j : kernel f ≅ WeilGm.normOneTorsion F B 2) (e : K ⊗[F] B ≃ₐ[K] D)

/-- A vanishing transferred tensor-unit obstruction lifts the adjoint cocycle
through its cubic norm-one two-torsion kernel after finite Galois refinement. -/
theorem exists_lift_of_transferNormOneDefectCocycle_eq_zero
    (hD : Module.finrank K D = 3)
    (hzero : H2π _ (transferNormOneDefectCocycle (M := M) hf d 2 j e) = 0) :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra K N) (_ : FiniteDimensional K N) (_ : IsGalois K N)
      (_ : Algebra F N) (_ : IsScalarTower F K N) (_ : Algebra L N) (_ : IsScalarTower F L N)
      (α : Cocycle ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) (GaloisCocycle.cover K N)),
      α.map ((GroupScheme.baseChange (algebraBaseMap F K)).map f) =
        GaloisCocycle.scalarExtension (K := K) (M := N) ξ := by
  let q := kernelNormOneToWeil 2 j
  let c (p : Gal(M/K) × Gal(M/K)) : (D ⊗[K] M)ˣ :=
    transferTensorUnit (M := M) e
      (hf.kernelTensorDefect q d (coefficientRestriction p.1, coefficientRestriction p.2))
  obtain ⟨a₀, ha₀⟩ := (H2π_eq_zero_iff (transferNormOneDefectCocycle (M := M) hf d 2 j e)).mp hzero
  have hpr : ∃ a : Gal(M/K) → (D ⊗[K] M)ˣ, ∀ σ τ, tensorDifferential a σ τ = c (σ, τ) := by
    refine ⟨fun σ => (a₀ σ).toMul, fun σ τ => ?_⟩
    have h := congrArg (fun a => (a (σ, τ)).toMul) ha₀
    rw [d₁₂_hom_apply] at h
    exact h
  have hpow (p : Gal(M/K) × Gal(M/K)) : c p ^ 2 = 1 := by
    dsimp only [c, kernelTensorDefect]
    rw [← map_pow, kernelTensorUnitMap_pow_eq_one 2 j, map_one]
  obtain ⟨N, _, _, _, _, _, _, a, ha, hd⟩ :=
    tensorTorsionPrimitiveAfterRefinement_of_units 2 (by decide) c hpow hpr
  let : Algebra F N := Algebra.compHom N (algebraMap F M)
  let : Algebra L N := Algebra.compHom N (algebraMap L M)
  let : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower L M N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K M N, ← IsScalarTower.algebraMap_apply F K M]
    rfl
  let : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply L M N, ← IsScalarTower.algebraMap_apply F L M]
    rfl
  let ρ : Gal(N/K) →* Gal(L/F) := coefficientRestriction
  have hρ (σ : Gal(N/K)) : coefficientRestriction (σ.restrictNormal M) = ρ σ := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap L N).injective
    calc
      _ = algebraMap M N ((σ.restrictNormal M) (algebraMap L M x)) := by
        rw [IsScalarTower.algebraMap_apply L M N]
        exact congrArg (algebraMap M N) (((σ.restrictNormal M).restrictScalars F).restrictNormal_commutes L x)
      _ = σ (algebraMap L N x) := by
        rw [AlgEquiv.restrictNormal_commutes, ← IsScalarTower.algebraMap_apply L M N]
      _ = _ := ((σ.restrictScalars F).restrictNormal_commutes L x).symm
  have hd' (σ τ : Gal(N/K)) : tensorDifferential a σ τ =
      transferTensorUnit e (hf.kernelTensorDefect q d (ρ σ, ρ τ)) := by
    rw [hd]
    dsimp only [c]
    rw [extend_transferTensorUnit e, hρ, hρ]
  have hnorm (σ τ : Gal(N/K)) : tensorNormUnits K D N (tensorDifferential a σ τ) = 1 := by
    rw [hd', transferTensorUnit_norm]
    change Units.map (algebraMap L N).toMonoidHom
      (tensorNormUnits F B L (kernelTensorUnitMap q L (d.defect (ρ σ, ρ τ)))) = 1
    rw [kernelTensorUnitMap_norm_eq_one 2 j, map_one]
  obtain ⟨p, hp, hNp, hdp⟩ := exists_normOne_primitive_of_cubic_torsion_primitive hD a ha hnorm
  let b := algebraBaseMap F K
  let fK := (GroupScheme.baseChange b).map f
  let dN := hf.scalarExtensionGaloisLift (K := K) (M := N) d
  let E := scalarExtensionKernelPointsEquiv (K := K) (M := N) (f := f)
  let W := kernelNormOneEquiv 2 j N
  let V := baseChangeTensorUnitEquiv (M := N) e
  let R := V.toMonoidHom.comp ((kernelTensorUnitMap q N).comp E.toMonoidHom)
  have hR (x : GaloisCocycle.cover K N ⟶ (kernel fK).X) : R x = V (W (E x)).val := by
    change V (kernelTensorUnitMap q N (E x)) = V (W (E x)).val
    rw [kernelNormOneEquiv_val]
  have hRinj : Function.Injective R := fun x y h => by
    rw [hR, hR] at h
    exact E.injective (W.injective (Subtype.ext (V.injective h)))
  have hcomm (σ : Gal(N/K)) (x : GaloisCocycle.cover K N ⟶ (kernel fK).X) :
      R (σ • x) = tensorAction K D N σ (R x) := by
    have hE : E (σ • x) = GaloisPoint.relativeConjugate F K N (kernel f) σ (E x) := by
      rw [scalarExtensionKernelPointsEquiv_apply, scalarExtensionKernelPointsEquiv_apply]
      exact GaloisCocycle.scalarExtensionPointsEquiv_conjugate (x ≫ (kernelBaseChangeIso b f).inv.hom.hom) σ
    change V (kernelTensorUnitMap q N (E (σ • x))) = _
    rw [hE]
    have h := kernelTensorUnitMap_naturality q (σ.restrictScalars F).toAlgHom (E x)
    change kernelTensorUnitMap q N (GaloisPoint.relativeConjugate F K N _ σ (E x)) =
      tensorAction F B N (σ.restrictScalars F) (kernelTensorUnitMap q N (E x)) at h
    rw [h, baseChangeTensorUnitEquiv_action e]
    rfl
  let p₀ (σ : Gal(N/K)) : GaloisCocycle.cover K N ⟶ (kernel fK).X :=
    E.symm (W.symm ⟨V.symm (p σ), (mem_rootsOfUnity 2 _).mpr (by rw [← map_pow, hp, map_one]),
      by change tensorNormUnits F B N (V.symm (p σ)) = 1
         rw [← baseChangeTensorUnitEquiv_norm e, MulEquiv.apply_symm_apply, hNp]⟩)
  have hval (σ : Gal(N/K)) : R (p₀ σ) = p σ := by
    rw [hR]
    dsimp only [p₀]
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hdef (σ τ : Gal(N/K)) : R (dN.defect (σ, τ)) =
      transferTensorUnit e (hf.kernelTensorDefect q d (ρ σ, ρ τ)) := by
    change V (kernelTensorUnitMap q N (E (dN.defect (σ, τ)))) = _
    rw [show E (dN.defect (σ, τ)) = GaloisPoint.relativeExtend F L N (kernel f) (d.defect (ρ σ, ρ τ)) from
      hf.scalarExtensionGaloisLift_defect d σ τ]
    exact congrArg V (kernelTensorUnitMap_naturality q (IsScalarTower.toAlgHom F L N) _)
  have hcb : IsMulCoboundary₂ dN.defect := by
    refine ⟨p₀, fun σ τ => hRinj ?_⟩
    rw [map_mul, map_div, hcomm, hval, hval, hval, hdef, ← hd', ← hdp]
    rfl
  obtain ⟨α, hα⟩ := ((hf.baseChange b).galoisLift_isMulCoboundary₂_iff _ dN).mp hcb
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, α, hα⟩

end Langlands.GroupScheme.IsCentralIsogeny
