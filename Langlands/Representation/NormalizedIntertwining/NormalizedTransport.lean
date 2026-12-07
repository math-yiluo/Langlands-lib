import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.Smooth.FixedVectors.Definitions
import Langlands.Representation.Parabolic.NormalizedAdmissibilityProof

/-!
# Transport of normalized operators and comparison of ranges

Normalized operators on equal block shapes, with heterogeneously equal blocks,
parameters and permutations, correspond under equivalences of the induced
representations. A subrepresentation of an admissible representation that is
contained in an equivalent subrepresentation is equal to it.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- Permutations of `Fin n` and `Fin n'` with `n = n'` that agree after the cast are
heterogeneously equal. -/
theorem heq_perm_of_val {n n' : ℕ} (hn : n = n') (σ : Equiv.Perm (Fin n))
    (σ' : Equiv.Perm (Fin n')) (h : ∀ i, (σ' (Fin.cast hn i) : ℕ) = σ i) : HEq σ σ' := by
  subst hn
  exact heq_of_eq (Equiv.ext fun i => Fin.ext (by simpa using (h i).symm))

/-- Parameters on `Fin n` and `Fin n'` with `n = n'` that agree after the cast are
heterogeneously equal. -/
theorem heq_parameter_of_eq {n n' : ℕ} (hn : n = n') (s : Fin n → ℂ) (s' : Fin n' → ℂ)
    (h : ∀ i, s' (Fin.cast hn i) = s i) : HEq s s' := by
  subst hn
  exact heq_of_eq (funext fun i => by simpa using (h i).symm)

section Blocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Block families on equal shapes are heterogeneously equal when their blocks are. -/
theorem heq_blocks_of_heq {N : ℕ} {B B' : BlockShape N} (h : B = B')
    (π : Blocks.{uF, uV} T B) (π' : Blocks.{uF, uV} T B')
    (hπ : ∀ i, HEq (π i) (π' (Fin.cast (congrArg BlockShape.length h) i))) : HEq π π' := by
  subst h
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

end Blocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Transport of `N(σ, π, s)` along an equality of block shapes: holomorphy is
preserved, and the values correspond under equivalences of the source and target
induced representations. -/
theorem normalized_transport {N : ℕ} {B B' : BlockShape N} (h : B = B')
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hπ : HEq π π')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)} (hσ : HEq σ σ') :
    letI := F.canonicalTopologicalData.topology
    ∃ (Φ : (induced F.canonicalTopologicalData B π s).representation.Equiv
        (induced F.canonicalTopologicalData B' π' s').representation)
      (Ψ : (induced F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
          (permutedParameter σ s)).representation.Equiv
        (induced F.canonicalTopologicalData (permutedShape B' σ') (permutedBlocks σ' π')
          (permutedParameter σ' s')).representation),
      (IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s ↔
        IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ' π' s') ∧
      ∀ A A', IsNormalizedValue.{uF, uV} F ψ ν σ π s A →
        IsNormalizedValue.{uF, uV} F ψ ν σ' π' s' A' → ∀ f, A' (Φ f) = Ψ (A f) := by
  subst h
  cases hπ
  cases hs
  cases hσ
  refine ⟨Representation.Equiv.refl _, Representation.Equiv.refl _, Iff.rfl, ?_⟩
  intro A A' hA hA' f
  obtain rfl := hA.unique hA'
  rfl

/-- A commuting square with equivalences on its vertical sides identifies the ranges. -/
theorem nonempty_rangeEquiv_of_commuting
    {G : Type*} [Monoid G] {U U' W W' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ G U} {ρ' : Representation ℂ G U'}
    {σ : Representation ℂ G W} {σ' : Representation ℂ G W'}
    (A : ρ.IntertwiningMap σ) (A' : ρ'.IntertwiningMap σ')
    (src : ρ.Equiv ρ') (dst : σ.Equiv σ')
    (h : ∀ x, A' (src x) = dst (A x)) :
    Nonempty (A.range.toRepresentation.Equiv A'.range.toRepresentation) := by
  have hmem (z : A.range.toSubmodule) : dst (z : W) ∈ A'.range.toSubmodule := by
    obtain ⟨x, hx⟩ : ∃ x, A x = (z : W) := z.property
    exact ⟨src x, (h x).trans (congrArg dst hx)⟩
  let e : A.range.toRepresentation.IntertwiningMap A'.range.toRepresentation :=
    { toLinearMap := LinearMap.codRestrict A'.range.toSubmodule
        (dst.toLinearEquiv.toLinearMap.comp A.range.toSubmodule.subtype) hmem
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining σ σ' dst.toIntertwiningMap g
          (z : W) }
  refine ⟨e.ofBijective ⟨?_, ?_⟩⟩
  · intro x y hxy
    exact Subtype.ext (dst.injective (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨z, hz⟩ : ∃ z, A' z = (y : W') := y.property
    obtain ⟨x, rfl⟩ := src.surjective z
    exact ⟨⟨A x, ⟨x, rfl⟩⟩, Subtype.ext ((h x).symm.trans hz)⟩

/-- The inclusion of a smaller subrepresentation into a larger one. -/
def subrepresentationInclusion {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ} (hle : W₁ ≤ W₂) :
    W₁.toRepresentation.IntertwiningMap W₂.toRepresentation where
  toLinearMap := Submodule.inclusion (fun _ hx => hle hx)
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    rfl

/-- The inclusion of a subrepresentation into the ambient representation. -/
def subrepresentationSubtype {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} (W : Subrepresentation ρ) :
    W.toRepresentation.IntertwiningMap ρ where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    rfl

/-- In an admissible representation, a subrepresentation contained in an equivalent
subrepresentation is equal to it: both have the same finite-dimensional space of
vectors fixed by each open subgroup. -/
theorem Subrepresentation.eq_of_le_of_equiv_of_isAdmissible {G : Type*} [Group G]
    [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) {W₁ W₂ : Subrepresentation ρ}
    (hle : W₁ ≤ W₂) (e : W₁.toRepresentation.Equiv W₂.toRepresentation) : W₁ = W₂ := by
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨K, hK⟩ := hρ.1 x
  let K₀ := K.toSubgroup
  let ι := fixedVectorsMap (subrepresentationInclusion hle) K₀
  have hι : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : fixedVectors W₂.toRepresentation K₀ => ((z : W₂.toSubmodule) : V))
      hab
  have hfin₂ : FiniteDimensional ℂ (fixedVectors W₂.toRepresentation K₀) := by
    have : Module.Finite ℂ (fixedVectors ρ K₀) := hρ.2 K
    refine Module.Finite.of_injective (fixedVectorsMap (subrepresentationSubtype W₂) K₀) ?_
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : fixedVectors ρ K₀ => (z : V)) hab
  have hfin₁ : FiniteDimensional ℂ (fixedVectors W₁.toRepresentation K₀) :=
    Module.Finite.of_injective ι hι
  have hrank := (fixedVectorsEquiv e K₀).finrank_eq
  have hsurj : Function.Surjective ι :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hι
  have hfix : (⟨x, hx⟩ : W₂.toSubmodule) ∈ fixedVectors W₂.toRepresentation K₀ := by
    rw [fixedVectors, Representation.mem_invariants]
    intro k
    apply Subtype.ext
    have hk := (Representation.mem_invariants _ x).mp hK k
    exact hk
  obtain ⟨z, hz⟩ := hsurj ⟨⟨x, hx⟩, hfix⟩
  have hzx : ((z : W₁.toSubmodule) : V) = x :=
    congrArg (fun y : fixedVectors W₂.toRepresentation K₀ => ((y : W₂.toSubmodule) : V)) hz
  rw [← hzx]
  exact (z : W₁.toSubmodule).property

/-- If `A'` reaches the image under an injective intertwining map `dst` of every value of `A`,
then `dst` restricts to an injective intertwining map from the image of `A` to the image of
`A'`. -/
theorem exists_injective_rangeMap_of_commuting
    {G : Type*} [Monoid G] {U U' W W' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ G U} {ρ' : Representation ℂ G U'}
    {σ : Representation ℂ G W} {σ' : Representation ℂ G W'}
    (A : ρ.IntertwiningMap σ) (A' : ρ'.IntertwiningMap σ')
    (dst : σ.IntertwiningMap σ') (hdst : Function.Injective dst)
    (h : ∀ x, ∃ y, A' y = dst (A x)) :
    ∃ j : A.range.toRepresentation.IntertwiningMap A'.range.toRepresentation,
      Function.Injective j := by
  have hmem (z : A.range.toSubmodule) : dst (z : W) ∈ A'.range.toSubmodule := by
    obtain ⟨x, hx⟩ : ∃ x, A x = (z : W) := z.property
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy.trans (congrArg dst hx)⟩
  let e : A.range.toRepresentation.IntertwiningMap A'.range.toRepresentation :=
    { toLinearMap := LinearMap.codRestrict A'.range.toSubmodule
        (dst.toLinearMap.comp A.range.toSubmodule.subtype) hmem
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining σ σ' dst g (z : W) }
  refine ⟨e, ?_⟩
  intro x y hxy
  exact Subtype.ext (hdst (congrArg Subtype.val hxy))

/-- In an admissible representation, a subrepresentation `W₁ ≤ W₂` into which `W₂` maps
injectively by an intertwining map equals `W₂`. -/
theorem Subrepresentation.eq_of_le_of_injective_of_isAdmissible {G : Type*} [Group G]
    [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) {W₁ W₂ : Subrepresentation ρ}
    (hle : W₁ ≤ W₂) (j : W₂.toRepresentation.IntertwiningMap W₁.toRepresentation)
    (hj : Function.Injective j) : W₁ = W₂ := by
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨K, hK⟩ := hρ.1 x
  let K₀ := K.toSubgroup
  let ι := fixedVectorsMap (subrepresentationInclusion hle) K₀
  have hι : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : fixedVectors W₂.toRepresentation K₀ => ((z : W₂.toSubmodule) : V))
      hab
  have hjK : Function.Injective (fixedVectorsMap j K₀) := by
    intro a b hab
    apply Subtype.ext
    exact hj (congrArg Subtype.val hab)
  have hfin₂ : FiniteDimensional ℂ (fixedVectors W₂.toRepresentation K₀) := by
    have : Module.Finite ℂ (fixedVectors ρ K₀) := hρ.2 K
    refine Module.Finite.of_injective (fixedVectorsMap (subrepresentationSubtype W₂) K₀) ?_
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : fixedVectors ρ K₀ => (z : V)) hab
  have hfin₁ : FiniteDimensional ℂ (fixedVectors W₁.toRepresentation K₀) :=
    Module.Finite.of_injective ι hι
  have hrank : Module.finrank ℂ (fixedVectors W₁.toRepresentation K₀) =
      Module.finrank ℂ (fixedVectors W₂.toRepresentation K₀) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hι)
      (LinearMap.finrank_le_finrank_of_injective hjK)
  have hsurj : Function.Surjective ι :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hι
  have hfix : (⟨x, hx⟩ : W₂.toSubmodule) ∈ fixedVectors W₂.toRepresentation K₀ := by
    rw [fixedVectors, Representation.mem_invariants]
    intro k
    apply Subtype.ext
    have hk := (Representation.mem_invariants _ x).mp hK k
    exact hk
  obtain ⟨z, hz⟩ := hsurj ⟨⟨x, hx⟩, hfix⟩
  have hzx : ((z : W₁.toSubmodule) : V) = x :=
    congrArg (fun y : fixedVectors W₂.toRepresentation K₀ => ((y : W₂.toSubmodule) : V)) hz
  rw [← hzx]
  exact (z : W₁.toSubmodule).property

/-- `I(π, s)` is admissible when every block of `π` is admissible. -/
theorem induced_isAdmissible {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData) {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B}
    (hπ : ∀ i, letI := T.topology; (π i).IsAdmissible) (s : Fin B.length → ℂ) :
    letI := T.topology
    IsAdmissible (induced T B π s).representation := by
  let _ := T.topology
  exact Parabolic.normalizedInductionAdmissibility F T B _
    (B.blockTensor fun i => (twistedBlocks T B π s i).representation)
    (FiniteTensor.isAdmissible_external _ fun i =>
      (isAdmissible_twist_iff _ _ (T.isOpen_ker_determinantComplexPower (B.size i) (s i))).mpr
        (hπ i))

end Langlands.NormalizedIntertwining
