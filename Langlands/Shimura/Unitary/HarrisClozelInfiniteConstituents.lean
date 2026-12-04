import Langlands.Shimura.Unitary.HarrisClozelArchimedeanConstituentTransport
import Langlands.Shimura.Unitary.DivisionInfiniteInvolution
import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityReduction
import Langlands.Automorphic.CuspidalConjugateTranspose
import Langlands.Automorphic.CuspidalL2.Basics

/-! # Common constituents at infinity for the Harris transfer -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000

open CategoryTheory NumberField
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Global Langlands.Global.CMConjugation Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

private theorem exists_isometric_twist_of_inner
    {J H : Type} [Group J] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ρ : Representation ℂ J H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (α ψ : J ≃* J) (u : J) (hu : ∀ g, ψ g = u * α g * u⁻¹)
    (L : H ≃ₗᵢ[ℂ] H) (hL : ∀ g x, L (ρ g x) = ρ (α g) (L x)) :
    ∃ M : H ≃ₗᵢ[ℂ] H, ∀ g x, M (ρ g x) = ρ (ψ g) (M x) := by
  let j : H →ₗᵢ[ℂ] H := ⟨ρ u, hρ u⟩
  let U := LinearIsometryEquiv.ofSurjective j (ρ.apply_bijective u).surjective
  refine ⟨L.trans U, fun g x => ?_⟩
  change ρ u (L (ρ g x)) = ρ (ψ g) (ρ u (L x))
  rw [hL]
  change (ρ u * ρ (α g)) (L x) = (ρ (ψ g) * ρ u) (L x)
  rw [← map_mul, ← map_mul, hu, inv_mul_cancel_right]

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E] [IsCMField E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E A] [Algebra E₀ A] [IsScalarTower E₀ E A] [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)
local notation "R" => InfiniteAdeleRing E

omit [NumberField E₀] [IsScalarTower E₀ E A] in
private theorem exists_chart_conjugateTranspose {n : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A n) (s : (R ⊗[E] A) ≃ₐ[R] Matrix (Fin n) (Fin n) R) :
    ∃ u : InfiniteAdelicGL E n, ∀ g : InfiniteAdelicGroupPoints E Gd,
      divisionInfiniteMatrixChart s (divisionInfiniteInvolution D g) =
        u * infiniteConjugateTranspose E n (divisionInfiniteMatrixChart s g) * u⁻¹ := by
  obtain ⟨u, hu⟩ := exists_divisionInfiniteMatrixChart_involution D s
  refine ⟨u, fun g => (hu g).trans ?_⟩
  rw [cmConjugation_toRingEquiv_eq_fieldConj]
  rfl

variable [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

set_option maxRecDepth 8192 in
/-- Infinite transfer and a conjugate inverse-transpose isometry of the source give a
common archimedean constituent for the transfer and its involutive pullback. -/
theorem commonInfiniteConstituent_of_involution_equiv {r : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A (r + 1))
    {H V V' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [PseudoMetricSpace V]
    [AddCommGroup V'] [Module ℂ V'] [PseudoMetricSpace V']
    (π : AdelicGL E (r + 1) →* (H →L[ℂ] H))
    (hπ : ∀ g x, ‖π g x‖ = ‖x‖)
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation
      (Langlands.Archimedean.linearRepresentation π) ⊤)
    (L : H ≃ₗᵢ[ℂ] H) (hL : ∀ (g : InfiniteAdelicGL E (r + 1)) (x : H),
      L (π (AdelicGL.ofInfinite E (r + 1) g) x) =
        π (AdelicGL.ofInfinite E (r + 1) (infiniteConjugateTranspose E (r + 1) g)) (L x))
    {τ : Representation ℂ (AdelicGroupPoints E Gd) V}
    {τ' : Representation ℂ (AdelicGroupPoints E Gd) V'}
    (U : Representation.Equiv (τ.comp (divisionAdelicInvolution D).toMonoidHom) τ')
    (hU : Isometry U) (hinf : IsInfiniteTransfer (A := A) π τ) :
    CommonIsometricConstituent (τ.comp (AdelicGroupPoints.ofInfinite E Gd).toMonoidHom)
      (τ'.comp (AdelicGroupPoints.ofInfinite E Gd).toMonoidHom) := by
  obtain ⟨s, W, hW, f, hf⟩ := hinf
  let e := divisionInfiniteMatrixChart s
  let θInf := divisionInfiniteInvolution D
  let ψ := (e.symm.trans θInf).trans e
  let i := (AdelicGL.ofInfinite E (r + 1)).toMonoidHom
  let j := (AdelicGL.ofFinite E (r + 1)).toMonoidHom
  let ρ := Langlands.Archimedean.linearRepresentation π
  let α := (infiniteConjugateTranspose E (r + 1)).toMulEquiv
  have hψ (g : InfiniteAdelicGroupPoints E Gd) : ψ (e g) = e (θInf g) := by
    change e (θInf (e.symm (e g))) = _
    rw [e.symm_apply_apply]
  obtain ⟨u, hu⟩ := exists_chart_conjugateTranspose D s
  have hinner (g : InfiniteAdelicGL E (r + 1)) : ψ g = u * α g * u⁻¹ := by
    change e (θInf (e.symm g)) = _
    have h := hu (e.symm g)
    change e (θInf (e.symm g)) = u * α (e (e.symm g)) * u⁻¹ at h
    rwa [e.apply_symm_apply] at h
  have hρ (g : AdelicGL E (r + 1)) (x : H) : ‖ρ g x‖ = ‖x‖ := hπ g x
  obtain ⟨M, hM⟩ := exists_isometric_twist_of_inner (ρ.comp i) (fun g x => hρ (i g) x)
    α ψ u hinner L hL
  obtain ⟨B, hB⟩ := exists_isometric_constituent_equiv_comp ρ hρ hirr i j
    (AdelicGL.ofInfinite_commute E (r + 1))
    (fun g => ⟨AdelicGL.infinite E (r + 1) g, AdelicGL.finite E (r + 1) g,
      AdelicGL.eq_ofInfinite_mul_ofFinite E (r + 1) g⟩)
    ψ M hM W hW
  exact commonIsometricConstituent_of_equiv_comp (AdelicGroupPoints.ofInfinite E Gd).toMonoidHom
    (divisionAdelicInvolution D) θInf (divisionAdelicInvolution_ofInfinite D)
    e ψ hψ W hW f hf B hB U hU

end Langlands.Shimura.HarrisClozel
