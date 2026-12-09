import Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitude
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions

/-! # Restricted compact equivalences from the compact part of `K∞`

For families of Harris real representations with one central character, an equivalence of
the sums of finite parts that commutes with `K∞ ∩ K` commutes with all of `K∞`, as soon as
every element of `K∞` is a central element times an element of `K∞ ∩ K`. For the maximal
compact subgroup `K` of `harrisSimilitude D C` this decomposition is the group clause of
`HarrisSimilitudeGroupBridge`. -/

open Algebra

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C

/-- A central element of `K∞` acts on the finite part of a representation with central
character `χ` by the scalar `χ z`. -/
theorem compactAction_central_of_hasCentralCharacter
    (P : RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hP : HasCentralCharacter σ P.linearAction χ) (z : Subgroup.center G)
    (hz : (z : G) ∈ K∞) (x : P.finitePart.toSubmodule) :
    P.compactAction ⟨z, hz⟩ x = (χ z : ℂ) • x :=
  Subtype.ext (hP z x)

/-- Let `K'` be a subgroup of `G` such that every element of `K∞` is a central element times
an element of `K∞ ∩ K'`. For two families with one central character `χ`, an equivalence of
the sums of finite parts that commutes with the elements of `K∞` lying in `K'` makes the
families `K∞`-equivalent. -/
theorem harrisCompactFamilyEquivalent_of_central_decomposition {K' : Subgroup G}
    (hdec : ∀ k ∈ K∞, ∃ z : Subgroup.center G, ∃ c ∈ K∞ ⊓ K', k = (z : G) * c)
    {ι κ : Type*} (P : ι → RealRepresentation.{u,v,w,h} D C)
    (Q : κ → RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hP : ∀ i, HasCentralCharacter σ (P i).linearAction χ)
    (hQ : ∀ j, HasCentralCharacter σ (Q j).linearAction χ)
    (e : (∀ i, (P i).finitePart.toSubmodule) ≃ₗ[ℂ] (∀ j, (Q j).finitePart.toSubmodule))
    (he : ∀ k : K∞, (k : G) ∈ K' → ∀ v,
      e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j)) :
    HarrisCompactFamilyEquivalent D C P Q := by
  refine ⟨e, fun k v => ?_⟩
  obtain ⟨z, c, ⟨hcK, hcK'⟩, hk⟩ := hdec k k.2
  have hzK : (z : G) ∈ K∞ := by
    have hz : (z : G) = (k : G) * c⁻¹ := by rw [hk, mul_inv_cancel_right]
    rw [hz]
    exact mul_mem k.2 (inv_mem hcK)
  have hkeq : k = ⟨z, hzK⟩ * ⟨c, hcK⟩ := Subtype.ext hk
  have hPk : (fun i => (P i).compactAction k (v i)) =
      (χ z : ℂ) • fun i => (P i).compactAction ⟨c, hcK⟩ (v i) := by
    funext i
    rw [hkeq, map_mul, Module.End.mul_apply, Pi.smul_apply]
    exact compactAction_central_of_hasCentralCharacter D C (P i) (hP i) z hzK _
  rw [hPk, map_smul, he ⟨c, hcK⟩ hcK' v]
  funext j
  rw [hkeq, map_mul, Module.End.mul_apply, Pi.smul_apply]
  exact (compactAction_central_of_hasCentralCharacter D C (Q j) (hQ j) z hzK _).symm

/-- Every element of `K∞` is a central element times an element of `K∞ ∩ K`, for the maximal
compact subgroup `K` of `harrisSimilitude D C`, by the group clause of
`HarrisSimilitudeGroupBridge` and the centrality of the split component. -/
theorem harrisStabilizer_central_decomposition
    (hG : Langlands.RealReductive.Bridge.HarrisSimilitudeGroupBridge D C) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ k ∈ K∞, ∃ z : Subgroup.center G,
      ∃ c ∈ K∞ ⊓ (Langlands.RealReductive.harrisSimilitude D C).maximalCompact,
        k = (z : G) * c := by
  intro k hk
  obtain ⟨a, ha, c, hc, rfl⟩ := hG.2.1 k hk
  exact ⟨⟨a, Langlands.RealReductive.Bridge.harrisSimilitude_splitComponent_le_center D C ha⟩,
    c, hc, rfl⟩

/-- Two families with one central character are `K∞`-equivalent when an equivalence of the
sums of their finite parts commutes with `K∞ ∩ K`, for the maximal compact subgroup `K` of
`harrisSimilitude D C`, given the group clause of the similitude bridge. -/
theorem harrisCompactFamilyEquivalent_of_maximalCompact
    (hG : Langlands.RealReductive.Bridge.HarrisSimilitudeGroupBridge D C)
    {ι κ : Type*} (P : ι → RealRepresentation.{u,v,w,h} D C)
    (Q : κ → RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hP : ∀ i, HasCentralCharacter σ (P i).linearAction χ)
    (hQ : ∀ j, HasCentralCharacter σ (Q j).linearAction χ)
    (e : (∀ i, (P i).finitePart.toSubmodule) ≃ₗ[ℂ] (∀ j, (Q j).finitePart.toSubmodule))
    (he : letI : Module.Finite ℚ A := D.finite_rat
      ∀ k : K∞, (k : G) ∈ (Langlands.RealReductive.harrisSimilitude D C).maximalCompact →
        ∀ v, e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j)) :
    HarrisCompactFamilyEquivalent D C P Q :=
  harrisCompactFamilyEquivalent_of_central_decomposition D C
    (harrisStabilizer_central_decomposition D C hG) P Q hP hQ e he

/-- The virtual form: if all terms of a family have one central character, an equivalence of
the sums of the positive and of the negative terms, with their multiplicities, that commutes
with `K∞ ∩ K` gives `HarrisCompactVirtualZero`. -/
theorem harrisCompactVirtualZero_of_maximalCompact
    (hG : Langlands.RealReductive.Bridge.HarrisSimilitudeGroupBridge D C)
    {ι : Type*} (P : ι → RealRepresentation.{u,v,w,h} D C) (a : ι → ℤ)
    {χ : Subgroup.center G →* ℂˣ} (hP : ∀ i, HasCentralCharacter σ (P i).linearAction χ)
    (e : (∀ i : Σ j, Fin (a j).toNat, (P i.1).finitePart.toSubmodule) ≃ₗ[ℂ]
      (∀ i : Σ j, Fin (-a j).toNat, (P i.1).finitePart.toSubmodule))
    (he : letI : Module.Finite ℚ A := D.finite_rat
      ∀ k : K∞, (k : G) ∈ (Langlands.RealReductive.harrisSimilitude D C).maximalCompact →
        ∀ v, e (fun i => (P i.1).compactAction k (v i)) =
          fun j => (P j.1).compactAction k (e v j)) :
    HarrisCompactVirtualZero D C P a :=
  harrisCompactFamilyEquivalent_of_maximalCompact D C hG
    (fun i : Σ j, Fin (a j).toNat => P i.1) (fun i : Σ j, Fin (-a j).toNat => P i.1)
    (fun i => hP i.1) (fun i => hP i.1) e he

/-- The transfer of compact equivalences from `K∞ ∩ K` to `K∞`: given the group clause of the
similitude bridge, two families of Harris real representations with one central character
whose sums of finite parts are equivalent under `K∞ ∩ K`, for the maximal compact subgroup `K`
of `harrisSimilitude D C`, are equivalent under `K∞`. -/
def HarrisCompactFamilyCentralTransferStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  Langlands.RealReductive.Bridge.HarrisSimilitudeGroupBridge D C →
  ∀ {ι κ : Type} (P : ι → RealRepresentation.{u,v,w,h} D C)
    (Q : κ → RealRepresentation.{u,v,w,h} D C) (χ : Subgroup.center G →* ℂˣ),
    (∀ i, HasCentralCharacter σ (P i).linearAction χ) →
    (∀ j, HasCentralCharacter σ (Q j).linearAction χ) →
    ∀ e : (∀ i, (P i).finitePart.toSubmodule) ≃ₗ[ℂ] (∀ j, (Q j).finitePart.toSubmodule),
      (∀ k : K∞, (k : G) ∈ (Langlands.RealReductive.harrisSimilitude D C).maximalCompact →
        ∀ v, e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j)) →
      HarrisCompactFamilyEquivalent D C P Q

theorem harrisCompactFamilyCentralTransferStatement :
    HarrisCompactFamilyCentralTransferStatement.{u,v,w,h} D C :=
  fun hG _ _ P Q _ hP hQ e he =>
    harrisCompactFamilyEquivalent_of_maximalCompact D C hG P Q hP hQ e he

end Langlands.Shimura.KottwitzReal
