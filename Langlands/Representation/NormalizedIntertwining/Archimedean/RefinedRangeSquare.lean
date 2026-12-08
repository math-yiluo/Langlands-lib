import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRangeComparison

/-! # Range transport under pointwise refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ}

section Compact

variable {B B' B₂ B₃ : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
  {π₂ : Blocks F B₂} {π₃ : Blocks F B₃} {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
  {s₂ : Fin B₂.length → ℂ} {s₃ : Fin B₃.length → ℂ}

/-- The compact intertwiner of an induced `(𝔤,K)`-map has the same underlying linear map. -/
abbrev InducedMap.toCompact (A : InducedMap π s π' s') :
    (inducedRep π s).IntertwiningMap (inducedRep π' s') :=
  A.1.intertwiningMap_of_isIntertwiningMap _ _
    (HarishChandraPair.mem_coefficientIntertwiners.mp A.2).1

/-- Opposite inclusions before and after refinement give the required equality of
values as functions, even when the compact identifications are chosen independently. -/
theorem exists_apply_eq_of_refined_range_le (hπ : ∀ i, IsAdmissibleGKModule (π i).gkRep)
    (A₂ : InducedMap π₂ s₂ π s) (A₃ : InducedMap π₃ s₃ π s)
    (T₂ T₃ : (inducedRep π s).IntertwiningMap (inducedRep π' s'))
    (hT₂ : Function.Injective T₂) (hT₃ : Function.Bijective T₃)
    (hle : LinearMap.range A₃.1 ≤ LinearMap.range A₂.1)
    {U₂ U₃ : Submodule ℂ (inducedKFinite π' s')}
    (h₂ : (LinearMap.range A₂.1).map T₂.toLinearMap = U₂)
    (h₃ : (LinearMap.range A₃.1).map T₃.toLinearMap = U₃)
    (href : U₂ ≤ U₃) (g : inducedKFinite π₂ s₂) :
    ∃ f, (A₂.1 g : Langlands.GeneralLinear N F → ℂ) = A₃.1 f := by
  have hstab : ∀ k ∈ unitaryCompact F N, ∀ f ∈ inducedSpace π s,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ inducedSpace π s :=
    fun k _ f hf => rightTranslation_mem_inducedSpace hf k
  have hrange : LinearMap.range A₂.1 ≤ LinearMap.range A₃.1 :=
    subrepresentation_le_of_map_le (inducedRep_isAdmissibleGKModule B hπ s)
    (kFiniteRep_isFiniteVector (inducedSpace π s) hstab)
    (kFiniteRep_continuous (inducedSpace π s) (fun _ hf => hf.1) hstab)
    A₂.toCompact.range (LinearMap.range A₃.1) hle T₂ T₃ hT₂ hT₃
    (h₂.le.trans (href.trans h₃.ge))
  obtain ⟨f, hf⟩ := hrange (show A₂.1 g ∈ LinearMap.range A₂.1 from ⟨g, rfl⟩)
  exact ⟨f, congrArg Subtype.val hf.symm⟩

end Compact

variable [MeasurableSpace F] {S : ParameterSystem F}

/-- The coarse arrow is regular, and each pair of coarse and refined values admits
a bijective compact intertwiner identifying their ranges. -/
def RefinementRangeSquare (S : ParameterSystem F) (a : Fˣ) {B E : BlockShape N}
    (π : Blocks F B) (D : Blocks F E) (s : Fin B.length → ℂ) (t : Fin E.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin E.length)) : Prop :=
  IsNormalizedHolomorphicAt S a σ π s ∧
    ∀ A A', IsNormalizedValue S a σ π s A → IsNormalizedValue S a τ D t A' →
      ∃ T : (inducedRep (permutedBlocks σ π) (permutedParameter σ s)).IntertwiningMap
          (inducedRep (permutedBlocks τ D) (permutedParameter τ t)),
        Function.Bijective T ∧ Submodule.map T.toLinearMap (LinearMap.range A.1) = LinearMap.range A'.1

set_option maxHeartbeats 2400000 in
/-- Pointwise compatibility with refinement gives a bijective compact intertwiner
identifying the two ranges. The refined inducing data may be written using an equal
shape and different enumerations of the same entries. -/
theorem refinedRangeSquare_of_data_eq (hR : RefinedIntertwiningAtPointFor F S) (a : Fˣ)
    {B : BlockShape N} (π : Blocks F B) (C : BlockRefinement B)
    (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hδ : ∀ i j, (δ i j).IsIrreducibleAdmissible)
    (hprod : ∀ i, IsProductPresentation (π i) (C i) (δ i) (v i))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    {E : BlockShape N} {D : Blocks F E} {t : Fin E.length → ℂ} {τ : Equiv.Perm (Fin E.length)} :
    let e := B.flattenBlockEquiv C
    let D₀ : Blocks F (B.flatten C) := fun j => δ (e.symm j).1 (e.symm j).2
    let t₀ : Fin (B.flatten C).length → ℂ := fun j => s (e.symm j).1 + (v (e.symm j).1 (e.symm j).2 : ℂ)
    HEq (B.flatten C) E → HEq D₀ D → HEq t₀ t → HEq (refinedPermutation B C σ) τ →
    IsNormalizedHolomorphicAt S a τ D t → RefinementRangeSquare S a π D s t σ τ := by
  intro e D₀ t₀ hE hD ht hτ hhol
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hτ
  obtain ⟨hh, hh'⟩ := hR a N B π C δ v hπ hδ hprod σ s hhol
  refine ⟨hh, ?_⟩
  intro A A' hA hA'
  obtain ⟨T₁, T₂, -, hT₁, hT₂K, hT₂, hsq⟩ := hh' A A' hA hA'
  refine ⟨T₂.intertwiningMap_of_isIntertwiningMap _ _
    (HarishChandraPair.mem_coefficientIntertwiners.mp hT₂K).1, hT₂, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨T₁ f, hsq f⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := hT₁.2 g
    exact ⟨A.1 f, ⟨f, rfl⟩, (hsq f).symm⟩

end Langlands.NormalizedIntertwining.Archimedean
