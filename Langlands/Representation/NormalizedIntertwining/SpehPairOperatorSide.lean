import Langlands.Representation.Classification.SpehPairIrreducible
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport

/-!
# Isomorphisms of induced representations from holomorphic normalized operators

If `N(σ, π, ·)` is holomorphic at `s` and `N(σ⁻¹, σπ, ·)` is holomorphic at `σs`, then
the cocycle relation makes the values of `N(σ, π, s)` bijective, so that `I(π, s)` and
`I(σπ, σs)` are isomorphic. The module also compares normalized products over block
shapes that agree after a cast.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.SpehPairAssembly

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis PadicField.TopologicalData

universe uF uV

section Shapes

/-- Block shapes with the same sizes are equal. -/
theorem blockShape_eq_of_size {N : ℕ} {B B' : BlockShape N} (hl : B.length = B'.length)
    (hs : ∀ i, B.size i = B'.size (Fin.cast hl i)) : B = B' := by
  cases B with
  | mk l size pos sum =>
    cases B' with
    | mk l' size' pos' sum' =>
      simp only at hl
      subst hl
      have : size = size' := funext fun i => by simpa using hs i
      subst this
      rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Normalized products over block shapes of equal ranks with the same sizes, of
families with the same blocks, are heterogeneously equal. -/
theorem functor_obj_heq {N N' : ℕ} (h : N = N') {B : BlockShape N} {B' : BlockShape N'}
    (hl : B.length = B'.length) (hs : ∀ i, B.size i = B'.size (Fin.cast hl i))
    (ρ : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (ρ' : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B'.size i) F.Carrier))
    (hρ : ∀ i, HEq (ρ i) (ρ' (Fin.cast hl i))) :
    HEq ((T.normalizedProductInductionFunctor B).obj ρ)
      ((T.normalizedProductInductionFunctor B').obj ρ') := by
  subst h
  cases B with
  | mk l size pos sum =>
    cases B' with
    | mk l' size' pos' sum' =>
      simp only at hl
      subst hl
      have : size = size' := funext fun i => by simpa using hs i
      subst this
      have : ρ = ρ' := funext fun i => eq_of_heq (by simpa using hρ i)
      subst this
      rfl

/-- Equivalences transport along heterogeneous equalities over equal ranks. -/
theorem nonempty_equiv_of_heq {m n : ℕ} (h : m = n)
    {A A' : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier)}
    {C C' : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)}
    (hA : HEq A C) (hA' : HEq A' C')
    (e : letI := T.topology; A.representation.Equiv A'.representation) :
    letI := T.topology
    Nonempty (C.representation.Equiv C'.representation) := by
  subst h
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hA'
  exact ⟨e⟩

/-- Irreducibility transports along heterogeneous equalities over equal ranks. -/
theorem isIrreducible_of_heq {m n : ℕ} (h : m = n)
    {A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier)}
    {C : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier)}
    (hA : HEq A C) (hirr : letI := T.topology; A.IsIrreducible) :
    letI := T.topology
    C.IsIrreducible := by
  subst h
  obtain rfl := eq_of_heq hA
  exact hirr

end Shapes

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Permuting by `σ` and then by `σ⁻¹` returns the original shape. -/
theorem permutedShape_permutedShape_inv {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) :
    B = permutedShape (permutedShape B σ) σ⁻¹ :=
  blockShape_eq_of_size rfl fun i => by
    change B.size (Fin.cast rfl i) = B.size (σ⁻¹ (σ⁻¹⁻¹ i))
    simp

set_option maxHeartbeats 1000000 in
/-- If `N(σ, π, ·)` is holomorphic at `s` and `N(σ⁻¹, σπ, ·)` at `σs`, the cocycle
relation gives an isomorphism `I(π, s) ≅ I(σπ, σs)`. -/
theorem nonempty_inducedEquiv_of_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (h₀ : IsNormalizedHolomorphicAt F ψ ν σ π s)
    (h₁ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ s)) :
    letI := F.canonicalTopologicalData.topology
    Nonempty ((induced F.canonicalTopologicalData B π s).representation.Equiv
      (induced F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ s)).representation) := by
  obtain ⟨P, hP, hreg⟩ := h₀
  have hA : IsNormalizedValue F ψ ν σ π s (P.value s) := ⟨P, hP, hreg, rfl⟩
  have hB := permutedShape_permutedShape_inv B σ
  have hπ' : HEq π (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) :=
    heq_blocks_of_heq _ hB _ _ fun i => by
      change HEq (π i) (π (σ⁻¹ (σ⁻¹⁻¹ (Fin.cast _ i))))
      have key : ∀ j : Fin B.length, j = i → HEq (π i) (π j) := fun j hj => by
        subst hj
        rfl
      exact key _ (by simp)
  have hs' : HEq s (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s)) :=
    heq_parameter_of_eq (congrArg BlockShape.length hB) _ _ fun i => by
      change s (σ⁻¹ (σ⁻¹⁻¹ (Fin.cast _ i))) = s i
      simp
  have hσ' : HEq σ (σ : Equiv.Perm (Fin (permutedShape (permutedShape B σ) σ⁻¹).length)) :=
    HEq.rfl
  obtain ⟨-, -, hiff, -⟩ := normalized_transport.{uF, uV} ψ ν hB hπ' hs' hσ'
  have h₂ := hiff.mp ⟨P, hP, hreg⟩
  have hbij := normalizedValue_bijective_of_inverse_holomorphic hcoc ψ ν π hπ σ s h₁ h₂
    (P.value s) hA
  exact ⟨(P.value s).ofBijective hbij⟩

end Langlands.NormalizedIntertwining.SpehPairAssembly
