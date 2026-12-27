import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalStages
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexEvenAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentExponent
import Langlands.Representation.RealReductive.InductionOrthogonalSum

/-! # From a complex Levi representation to the parameter of normalized induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
  Langlands.RealReductive MeasureTheory ArchimedeanGLFactor SmoothModel.Component
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix _root_.InnerProductSpace

universe u v w w'

section Induction

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A change of coefficient by an equivariant isometry commutes with normalized induction. -/
theorem IsUnitaryEquivalent.normalizedInduction (ν : P.ComplexDual)
    {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {τ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup} (h : IsUnitaryEquivalent σ τ) :
    IsUnitaryEquivalent (P.normalizedInduction σ ν) (P.normalizedInduction τ ν) := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ m x, e.symm (τ.action m x) = σ.action m (e.symm x) := by
    intro m x
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  let J := P.normalizedInductionMap ν e.toLinearIsometry.toContinuousLinearMap he
  let K := P.normalizedInductionMap ν e.symm.toLinearIsometry.toContinuousLinearMap he'
  have hJ (f : P.normalizedInductionSpace σ ν) :=
    P.coeFn_normalizedInductionMap ν e.toLinearIsometry.toContinuousLinearMap he f
  have hK (g : P.normalizedInductionSpace τ ν) :=
    P.coeFn_normalizedInductionMap ν e.symm.toLinearIsometry.toContinuousLinearMap he' g
  have hsurj : Function.Surjective J := by
    intro g
    refine ⟨K g, Subtype.ext (Lp.ext ?_)⟩
    filter_upwards [hJ (K g), hK g] with k hj hk
    change (J (K g)).val k = e ((K g).val k) at hj
    change (K g).val k = e.symm (g.val k) at hk
    exact hj.trans ((congrArg e hk).trans (e.apply_symm_apply _))
  let I : P.normalizedInductionSpace σ ν →ₗᵢ[ℂ] P.normalizedInductionSpace τ ν :=
    J.toLinearMap.isometryOfInner (by
      intro f g
      change ⟪(J f).val, (J g).val⟫_ℂ = ⟪f.val, g.val⟫_ℂ
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ f, hJ g] with k hf hg
      rw [hf, hg]
      exact e.inner_map_map _ _)
  exact ⟨LinearIsometryEquiv.ofSurjective I hsurj,
    P.normalizedInductionMap_intertwines ν e.toLinearIsometry.toContinuousLinearMap he⟩

end Induction

section Coefficients

variable {N : ℕ} [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (B : FlagPair R (borelLabel N))

/-- Agreement of the split exponent and the zero Levi representation with the two
parts of a principal series through the flag. -/
def MatchesFlag (π : HilbertRepresentation.{0, w} P.pair.leviSubgroup)
    (ξ : P.pair.ComplexDual) (ρ : HilbertRepresentation B.pair.zeroLeviSubgroup)
    (ν : B.pair.ComplexDual) : Prop :=
  ξ = P.pair.zeroLeviParabolicOuterParameter B.pair (splitPart_le_borel P B) ν ∧
    IsUnitaryEquivalent (onZero (P := P.pair) π) (flagLeviSeries P B ρ ν)

theorem MatchesFlag.induce {π : HilbertRepresentation.{0, w} P.pair.leviSubgroup}
    {ξ : P.pair.ComplexDual} {ρ : HilbertRepresentation B.pair.zeroLeviSubgroup}
    {ν : B.pair.ComplexDual} (h : MatchesFlag P B π ξ ρ ν) :
    IsUnitaryEquivalent (P.pair.normalizedInduction (onZero (P := P.pair) π) ξ)
      (flagInduction P B ρ ν) := by
  obtain ⟨rfl, he⟩ := h
  exact he.normalizedInduction P.pair _

end Coefficients

/-- Concatenate the actual complex character data, retaining the exponents and weights. -/
theorem exists_assembledData {n : ℕ} (c : EvenOrthogonal.Cuts n)
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, w}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)}
    {χ : ∀ k : c.ends, TorusCharacter (c.width k)}
    (hτ : ∀ k, IsGLCharacterParameter (τ k) (χ k))
    (δ : Fin (n - c.last) → ComplexCharacterData) :
    ∃ d, dataCharacter d = assembleCharacter c χ (dataCharacter δ) := by
  have hblock (k : c.ends) : ∃ ds, dataCharacter ds = χ k := by
    obtain ⟨ds, h, _, _, he⟩ := hτ k
    exact ⟨_, he.symm⟩
  choose ds hds using hblock
  refine ⟨fun x => if hx : (x : ℕ) < c.last then ds (cellOf c x hx).1 (cellOf c x hx).2
    else δ ⟨x - c.last, by have := x.2; omega⟩, ?_⟩
  funext x
  dsimp only [assembleCharacter, dataCharacter]
  split
  · exact congrFun (hds _) _
  · rfl

section BC

/-- Identification of the coefficient of a Hilbert tensor product of complex
principal series along a symplectic or odd orthogonal flag. -/
def BCLeviCoefficientStatement (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n) : Prop :=
  ∀ (π : HilbertRepresentation.{0, w} (bcCutPair b c).pair.leviSubgroup)
    (ξ : (bcCutPair b c).pair.ComplexDual)
    (τ : ∀ k : c.ends, HilbertRepresentation.{0, w}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ))
    (σ : HilbertRepresentation.{0, w} (points b (n - c.last) ℂ))
    (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    (δ : Fin (n - c.last) → ComplexCharacterData) (d : Fin n → ComplexCharacterData),
    π.IsUnitary → π.IsIrreducible → SplitAction π ξ →
    IsHilbertBlockModel _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) π τ σ →
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.width k)) (τ k) ∧
      IsGLCharacterParameter (τ k) (χ k)) →
    IsIrreducibleUnitaryTempered (bcComplex b (n - c.last)) σ →
    IsUnitary (dataCharacter δ) → IsUnitaryEquivalent σ (bcPrincipalSeries b δ) →
    dataCharacter d = assembleCharacter c χ (dataCharacter δ) →
    MatchesFlag (bcCutPair b c) (bcBorel b n) π ξ
      (HilbertRepresentation.ofCharacter (bcInducing b (dataCharacter d))
        (continuous_bcInducing b _)) (bcExponent b d)

theorem IsBCLeviParameter.normalizedInduction {b : Family} {n : ℕ} {c : EvenOrthogonal.Cuts n}
    {π : HilbertRepresentation.{0, w} (bcCutPair b c).pair.leviSubgroup}
    {φ : ComplexWeil →* BCDualLevi c b} (h : IsBCLeviParameter c b π φ)
    (hC : BCLeviCoefficientStatement.{w} b c) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    {ξ : (bcCutPair b c).pair.ComplexDual} (hξ : SplitAction π ξ) :
    IsBCParameter b ((bcCutPair b c).pair.normalizedInduction
      (onZero (P := (bcCutPair b c).pair) π) ξ) ((leviEmbedding c (dualFamily b)).comp φ) := by
  obtain ⟨τ, σ, χ, ψ, hB, hτ, hσ, ⟨δ, hδ, he, hψ⟩, rfl⟩ := h
  obtain ⟨d, hd⟩ := exists_assembledData c (fun k => (hτ k).2) δ
  have hM := hC π ξ τ σ χ δ d hu hi hξ hB hτ hσ hδ he hd
  refine ⟨d, ?_, hM.induce.trans (bcCutInduction_equivalent b c d), ?_⟩
  · rw [hd]
    exact isUnitary_assembleCharacter c (fun k => (hτ k).2.unitary) hδ
  · rw [hd]
    exact bcLeviWeil_conjugate c b χ hψ

end BC

section Even

open EvenOrthogonal.MatrixModel

/-- Identification of the corresponding coefficient for a split even special orthogonal
flag with a positive rank residual group. -/
def EvenLeviCoefficientStatement {m : ℕ} (c : EvenOrthogonal.Cuts m) : Prop :=
  ∀ (π : HilbertRepresentation.{0, w} (evenCutPair c.widen).pair.leviSubgroup)
    (ξ : (evenCutPair c.widen).pair.ComplexDual)
    (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
    (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ))
    (χ : ∀ k : c.widen.ends, TorusCharacter (c.widen.width k))
    (δ : Fin (m - c.last + 1) → ComplexCharacterData) (d : Fin (m + 1) → ComplexCharacterData),
    π.IsUnitary → π.IsIrreducible → SplitAction π ξ →
    IsHilbertBlockModel _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
      (fun h => absurd h (by decide))) π τ σ →
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.widen.width k)) (τ k) ∧
      IsGLCharacterParameter (τ k) (χ k)) →
    IsIrreducibleUnitaryTempered (specialComplex (m - c.last)) σ →
    IsUnitary (dataCharacter δ) → IsUnitaryEquivalent σ (evenPrincipalSeries (m - c.last) δ) →
    dataCharacter d = assembleCharacter c.widen χ (middleCharacter c (dataCharacter δ)) →
    MatchesFlag (evenCutPair c.widen) (evenBorel m) π ξ
      (HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d))
        (continuous_evenInducing m _)) (evenExponent m d)

set_option maxHeartbeats 500000 in
theorem IsEvenLeviParameter.normalizedInduction {m : ℕ} {c : EvenOrthogonal.Cuts m}
    {π : HilbertRepresentation.{0, w} (evenCutPair c.widen).pair.leviSubgroup}
    {φ : ComplexWeil →* EvenDualLevi c} (h : IsEvenLeviParameter c π φ)
    (hC : EvenLeviCoefficientStatement.{w} c) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    {ξ : (evenCutPair c.widen).pair.ComplexDual} (hξ : SplitAction π ξ) :
    IsEvenParameter m ((evenCutPair c.widen).pair.normalizedInduction
      (onZero (P := (evenCutPair c.widen).pair) π) ξ) ((widenedEvenLeviEmbedding c).comp φ) := by
  obtain ⟨τ, σ, χ, ψ, hB, hτ, hσ, ⟨δ, hδ, he, hψ⟩, rfl⟩ := h
  obtain ⟨d, hd⟩ := exists_assembledData c.widen (fun k => (hτ k).2)
    (fun i => δ (Fin.cast (even_residual_rank c).symm i))
  change dataCharacter d = assembleCharacter c.widen χ (middleCharacter c (dataCharacter δ)) at hd
  have hM := hC π ξ τ σ χ δ d hu hi hξ hB hτ hσ hδ he hd
  refine ⟨d, ?_, hM.induce.trans (evenCutInduction_equivalent c.widen d), ?_⟩
  · rw [hd]
    exact isUnitary_assembleCharacter c.widen (fun k => (hτ k).2.unitary) (fun i z => hδ _ z)
  · rw [hd]
    exact evenLeviWeil_conjugate c χ (δ := dataCharacter δ) hψ

end Even

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
