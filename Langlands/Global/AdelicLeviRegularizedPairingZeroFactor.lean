import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # The regularized Levi integral with a zero factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (SQ : Finset (characterLattice T))
  (mu : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
  (Tp : V T) {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set _)))
  (β : (Fin n → ℝ) → ℝ)
  (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set _)))

/-- If one input is zero, the regularized Levi integral has a unique value at every
twist, and that value is zero. -/
def LeviRegularizedPairingZeroFactorStatement : Prop :=
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ), φ = 0 ∨ ψ = 0 →
  ∀ (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ),
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ mu Tp e β x x' φ ψ ω₀ v ↔ v = 0

set_option maxHeartbeats 1300000 in
theorem leviRegularizedPairingZeroFactor :
    LeviRegularizedPairingZeroFactorStatement hG hi D hK hρ SQ mu Tp e β x x' := by
  intro φ ψ hZero ω₀ v
  let U := (V T →ₗ[ℝ] ℂ)
  let : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  let : FiniteDimensional ℂ U := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hTrunc (R : Finset (characterLattice T)) (g : AdelicGroupPoints F G) :
      relativeTruncation hG hi D hK hρ R Tp 0 g = 0 := by
    simp [relativeTruncation, constantTerm, AdelicGroupPoints.subgroupConstantTerm]
  have hInt (ω : U) (R : Finset (characterLattice T)) (k : K)
      (m : AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))) :
      leviTwistedPairingIntegrand hG hi D hK hρ R SQ Tp e β x x' ω φ ψ k m = 0 := by
    rcases hZero with h | h <;> simp [h, leviTwistedPairingIntegrand, hTrunc]
  have hConv (ω : U) :
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ mu Tp e β x x' φ ψ ω := by
    intro R _
    simp only [hInt]
    exact integrable_zero _ ℂ _
  have hValue (ω : U) : leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ mu Tp e β x x' φ ψ ω = 0 := by
    simp [leviTwistedTruncatedInnerProduct, hInt]
  have hMer : IsMeromorphicInCoordinatesOn (fun _ : U => (0 : ℂ)) univ :=
    isMeromorphicInCoordinatesOn_univ (fun _ _ => differentiable_const _)
  refine ⟨?_, ?_⟩
  · rintro ⟨I, D₀, W, hI, hω, hv, hW, hWne, hval⟩
    let m := Module.finrank ℂ U
    let c : (Fin m → ℂ) ≃ₗ[ℂ] U := (Module.finBasis ℂ U).equivFun.symm
    have hne : (c ⁻¹' W).Nonempty := hWne.preimage c.surjective
    exact hv.symm.trans (hI.eqOn_of_eqOn_open hMer c (hW m c) hne
      (fun z hz => (hval (c z) hz.1).2.trans (hValue _)) ⟨hω, trivial⟩)
  · rintro rfl
    refine ⟨fun _ => 0, univ, univ, hMer, trivial, rfl, fun _ _ => ?_,
      univ_nonempty, fun ω _ => ⟨hConv ω, (hValue ω).symm⟩⟩
    simp

end Langlands.Global.ArthurTruncation
