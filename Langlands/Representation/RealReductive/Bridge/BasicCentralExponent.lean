import Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter
import Langlands.Representation.RealReductive.BasicCentralCharacterStatement
import Langlands.Representation.RealReductive.InducedTraceHolomorphyStatement
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionStatementProof

/-! # The central exponent of a basic representation

On the central split Lie algebra `𝔞_G`, the continuous parameter `ν` of a nonzero basic
representation `π_{δ,ν}` is determined by its central character: if the centre acts on
`π_{δ,ν}` by `ωZ` and `ωZ` restricts to `χ⁻¹` on the split component, then
`exp ν(H) = χ(exp H)⁻¹` for `H ∈ 𝔞_G`. This follows from the formula
`ω(m exp H) = ω_δ(m) exp ν(H)` for the central character of a basic representation, applied to
`exp H = 1 · exp H`. This is the covariance condition under which covariant traces of basic
representations are holomorphic in the parameter. -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Two central characters of a representation on a nonzero space agree. -/
theorem HasCentralCharacter.eq_of_nontrivial {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] [NoZeroSMulDivisors ℂ V] {π : Representation ℂ G V}
    {ω ω' : Subgroup.center G →* ℂˣ} (h : HasCentralCharacter R π ω)
    (h' : HasCentralCharacter R π ω') : ω = ω' := by
  ext z
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact smul_left_injective ℂ hx ((h z x).symm.trans (h' z x))

/-- **Central exponent of a basic representation.** For basic data `(P, δ, ν)` of a group of
inner type whose split component is central, if the nonzero representation `π_{δ,ν}` has a
central character `ωZ` restricting to `χ⁻¹` on the split component, then
`exp ν(H) = χ(exp H)⁻¹` for every `H` in the central split Lie algebra. -/
theorem ParabolicPair.exp_centralSplit_eq (hR : R.IsInnerType)
    (hS84 : BasicCentralCharacterStatement.{u, v, w} R)
    (hcen : R.splitComponent ≤ Subgroup.center G) (P : ParabolicPair R)
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hδ : P.IsBasicData δ ν) [Nontrivial (P.normalizedInduction δ ν).Space]
    (ωZ : Subgroup.center G →* ℂˣ)
    (hωZ : HasCentralCharacter R (linearRepresentation (P.normalizedInduction δ ν).action) ωZ)
    (χ : R.splitComponent →* ℂˣ)
    (hχ : ∀ (z : Subgroup.center G) (hz : z.val ∈ R.splitComponent),
      ωZ z = (χ ⟨z.val, hz⟩)⁻¹)
    (H : R.lieSplitComponent) :
    Complex.exp (ν (P.centralSplitInclusion H)) =
      (χ ⟨R.exp H.val, ⟨H.val, H.property, rfl⟩⟩ : ℂ)⁻¹ := by
  have h84 := hS84 hR P
  dsimp only at h84
  obtain ⟨-, -, h3⟩ := h84
  obtain ⟨ωδ, hωδ⟩ := hδ.exists_centralCharacter
  obtain ⟨ω, hfac, hω, -⟩ := h3 δ ν ωδ hωδ
  have hzs : R.exp H.val ∈ R.splitComponent := ⟨H.val, H.property, rfl⟩
  let z : Subgroup.center G := ⟨R.exp H.val, hcen hzs⟩
  have hp := hfac z (1, P.centralSplitInclusion H) ⟨H.property, by
    show R.exp H.val = (1 : G) * R.exp ⟨(H.val : 𝔸), _⟩
    rw [one_mul]⟩
  have : Nontrivial (P.normalizedInductionSpace δ ν) :=
    ‹Nontrivial (P.normalizedInduction δ ν).Space›
  have hωω : ω = ωZ := HasCentralCharacter.eq_of_nontrivial (R := R) hω hωZ
  rw [map_one, Units.val_one, one_mul, hωω, hχ z hzs] at hp
  rw [← hp, Units.val_inv_eq_inv_val]

/-- The space of `π_{δ,ν}` is zero for one parameter exactly when it is zero for every parameter:
it is the compact picture, which does not depend on `ν`. -/
theorem ParabolicPair.subsingleton_normalizedInduction (P : ParabolicPair R)
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν ν' : P.ComplexDual)
    [Subsingleton (P.normalizedInduction δ ν).Space] :
    Subsingleton (P.normalizedInduction δ ν').Space := by
  refine ⟨fun x y => ?_⟩
  have hmem : ∀ z : (P.normalizedInduction δ ν').Space,
      z.val ∈ P.normalizedInductionSpace δ ν := fun z => by
    have hz : z.val ∈ P.normalizedInductionSpace δ ν' := z.property
    generalize z.val = v at hz ⊢
    rw [P.normalizedInductionSpace_eq_compact δ ν]
    rw [P.normalizedInductionSpace_eq_compact δ ν'] at hz
    exact hz
  have hs : Subsingleton (P.normalizedInductionSpace δ ν) :=
    ‹Subsingleton (P.normalizedInduction δ ν).Space›
  have hx := Subsingleton.elim (⟨x.val, hmem x⟩ : P.normalizedInductionSpace δ ν)
    ⟨y.val, hmem y⟩
  have hxy : x.val = y.val := by
    have h := congrArg Subtype.val hx
    exact h
  exact Subtype.val_injective hxy

/-- **The central character is constant along directions vanishing on `𝔞_G`.** For basic data
`(P, δ, ν)` of a group of inner type, if `π_{δ,ν}` has central character `ω` and `α` vanishes on
the central split Lie algebra, then `π_{δ,ν+α}` has central character `ω`: by the formula
`ω(m exp H) = ω_δ(m) exp ν(H)`, the central character only sees `ν` on `𝔞_G`. -/
theorem ParabolicPair.hasCentralCharacter_add (hR : R.IsInnerType)
    (hS84 : BasicCentralCharacterStatement.{u, v, w} R) (P : ParabolicPair R)
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hδ : P.IsBasicData δ ν) (ω : Subgroup.center G →* ℂˣ)
    (hω : HasCentralCharacter R (linearRepresentation (P.normalizedInduction δ ν).action) ω)
    (α : P.ComplexDual) (hα : ∀ H, α (P.centralSplitInclusion H) = 0) :
    HasCentralCharacter R (linearRepresentation (P.normalizedInduction δ (ν + α)).action) ω := by
  rcases subsingleton_or_nontrivial (P.normalizedInduction δ ν).Space with hsub | hnt
  · have := P.subsingleton_normalizedInduction δ ν (ν + α)
    intro z x
    exact Subsingleton.elim _ _
  · have h84 := hS84 hR P
    dsimp only at h84
    obtain ⟨-, huniq, h3⟩ := h84
    obtain ⟨ωδ, hωδ⟩ := hδ.exists_centralCharacter
    obtain ⟨ω₁, hfac₁, hω₁, -⟩ := h3 δ ν ωδ hωδ
    obtain ⟨ω₂, hfac₂, hω₂, -⟩ := h3 δ (ν + α) ωδ hωδ
    have : Nontrivial (P.normalizedInductionSpace δ ν) := hnt
    have h₁ : ω₁ = ω := HasCentralCharacter.eq_of_nontrivial (R := R) hω₁ hω
    have h₂ : ω₂ = ω₁ := by
      ext z
      obtain ⟨p, hp, -⟩ := huniq z
      rw [hfac₂ z p hp, hfac₁ z p hp]
      have hp2 : α p.2 = 0 := by
        have h := hα ⟨⟨p.2.val, P.splitPart_le p.2.property⟩, hp.1⟩
        have he : P.centralSplitInclusion ⟨⟨p.2.val, P.splitPart_le p.2.property⟩, hp.1⟩ =
            p.2 := Subtype.ext rfl
        rwa [he] at h
      change _ * Complex.exp (ν p.2 + α p.2) = _
      rw [hp2, add_zero]
    rw [← h₁, ← h₂]
    exact hω₂

end Langlands.RealReductive
