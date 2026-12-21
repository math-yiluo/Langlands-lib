import Langlands.Representation.RealReductive.SmoothInductionHilbertEquiv
import Langlands.Representation.RealReductive.TemperedInductionDecompositionProof
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof

/-! # Admissibility and finite length of smooth normalized induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Langlands.Archimedean Function
open scoped TensorProduct Matrix

namespace Langlands.RealReductive

open private intertwinersLC from Langlands.Representation.RealReductive.Representation
open private characterOfScalarAction from Langlands.Representation.RealReductive.TemperedInductionDecompositionProof

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace FrechetRepresentation

variable (π : FrechetRepresentation.{v,b} G) (τ : FrechetRepresentation.{v,c} G)

/-- Closed invariant complex subspaces with the inclusion order. -/
abbrev ClosedInvariantSubspaces := {W : Submodule ℂ π.Space // IsClosed (W : Set π.Space) ∧
  ∀ g : G, ∀ x ∈ W, π.action g x ∈ W}

omit [IsTopologicalGroup G] in
theorem isAdmissibleLC_of_injective (K : Subgroup G) (T : π.Space →ₗ[ℂ] τ.Space)
    (hi : Injective T) (hT : ∀ g x, T (π.action g x) = τ.action g (T x))
    (ha : IsAdmissibleLC τ.action K) : IsAdmissibleLC π.action K := by
  intro d ρ hρ
  let f : intertwinersLC π.action K d ρ →ₗ[ℂ] intertwinersLC τ.action K d ρ :=
    { toFun := fun A => ⟨T.comp A.val, fun k x => by
        change T (A.val (ρ k *ᵥ x)) = τ.action k (T (A.val x))
        rw [A.property k x, hT]⟩
      map_add' := fun A B => Subtype.ext (LinearMap.ext fun x => map_add T (A.val x) (B.val x))
      map_smul' := fun a A => Subtype.ext (LinearMap.ext fun x => map_smul T a (A.val x)) }
  have := ha d ρ hρ
  exact FiniteDimensional.of_injective f fun A B h =>
    Subtype.ext (LinearMap.ext fun x => hi (DFunLike.congr_fun (congrArg Subtype.val h) x))

theorem hasInfinitesimalCharacter_of_injective (T : π.Space →L[ℂ] τ.Space)
    (hi : Injective T) (hT : ∀ g x, T (π.action g x) = τ.action g (T x))
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hc : HasInfinitesimalCharacterOnHarishChandraModule R τ χ) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π) χ := by
  obtain ⟨ρ, d, h, hχ⟩ := hc
  let f : harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R τ :=
    T.toLinearMap.restrict fun _ hx => map_mem_harishChandraSpace R (π₁ := π) (π₂ := τ) T hT hx
  have hf (x : harishChandraSpace R π) : (f x).val = T x.val := rfl
  have hfi : Injective f := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  refine HasSpecifiedInfinitesimalCharacter.of_injective R f ?_ hfi hχ
  intro Y x
  induction Y using TensorProduct.inductionOn with
  | add Y Z hY hZ => simp only [map_add, LinearMap.add_apply, hY, hZ]
  | tmul a X =>
    have he : a ⊗ₜ[ℝ] X = a • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    apply Subtype.ext
    rw [hf, (isHarishChandraModuleOf_harishChandra R π).2.1 X x, h.2.1 X, hf]
    exact (iteratedLieDerivativeFrechet_map R (π₁ := π) (π₂ := τ) T hT x.2.2 [X]).symm

theorem finiteLength_closedInvariantSubspaces
    (ha : IsAdmissibleLC π.action R.maximalCompact)
    (hlen : WellFoundedLT (GKStableSubspaces (harishChandraKAction R π) (harishChandraLieAction R π)) ∧
      WellFoundedGT (GKStableSubspaces (harishChandraKAction R π) (harishChandraLieAction R π))) :
    WellFoundedLT π.ClosedInvariantSubspaces ∧ WellFoundedGT π.ClosedInvariantSubspaces := by
  let ι := (harishChandraSpace R π).subtype
  let f (W : π.ClosedInvariantSubspaces) : GKStableSubspaces (harishChandraKAction R π)
      (harishChandraLieAction R π) := ⟨W.val.comap ι, harishChandra_comap_invariant R π
        (isHarishChandraModuleOf_harishChandra R π) W.val W.property.1 W.property.2⟩
  have hrec (W : π.ClosedInvariantSubspaces) : ((f W).val.map ι).topologicalClosure = W.val :=
    topologicalClosure_map_comap_harishChandraSpace ha W.val W.property.1 W.property.2
  have hs : StrictMono f := by
    intro U W h
    refine lt_of_le_not_ge (Submodule.comap_mono h.le) fun hw => h.not_ge ?_
    change W.val ≤ U.val
    rw [← hrec W, ← hrec U]
    exact Submodule.topologicalClosure_mono (Submodule.map_mono hw)
  exact ⟨(InvImage.wf f hlen.1).mono fun _ _ h => hs h,
    (InvImage.wf f hlen.2).mono fun _ _ h => hs h⟩

end FrechetRepresentation

namespace ParabolicPair

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (hσ : σ.IsUnitary) (hirr : σ.IsIrreducible)

local notation "π" => P.smoothInductionFrechet σ ν hσ
local notation "τ" => HilbertRepresentation.toFrechet (P.normalizedInduction σ ν)

include hirr in
theorem isAdmissible_smoothInductionFrechet : IsAdmissibleLC (π).action R.maximalCompact :=
  FrechetRepresentation.isAdmissibleLC_of_injective π τ R.maximalCompact
    (P.normalizedInductionEmbed σ ν) (P.injective_normalizedInductionEmbed σ ν)
    (fun g F => (P.normalizedInductionRep_embed σ ν g F).symm)
    (P.isAdmissible_normalizedInduction_of_isIrreducible σ ν hσ hirr)

attribute [local instance 100] LieRing.ofAssociativeRing

include hirr hσ in
theorem exists_character_normalizedInduction (hR : R.IsInnerType) :
    ∃ χ, HasInfinitesimalCharacterOnHarishChandraModule R τ χ := by
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition 𝔸 G R P hR).2.2.1
  have ha : IsAdmissibleLC σ.toFrechet.action P.zeroLevi.maximalCompact :=
    P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hirr hσ
  have hc := irreducibleAdmissibleCharacters 𝔸 P.zeroLeviSubgroup P.zeroLevi σ.toFrechet hirr ha
  have hHC := isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet
  have : Nontrivial σ.toFrechet.Space := hirr.1
  have : Nontrivial (harishChandraSpace P.zeroLevi σ.toFrechet) :=
    Submodule.nontrivial_iff_ne_bot.mpr fun hbot => by
      have hclosed : IsClosed ((⊥ : Submodule ℂ σ.toFrechet.Space) : Set σ.toFrechet.Space) := by
        rw [Submodule.bot_coe]
        exact isClosed_singleton
      have hd := topologicalClosure_harishChandraSpace P.zeroLevi σ.toFrechet
      rw [hbot, hclosed.submodule_topologicalClosure_eq] at hd
      exact bot_ne_top hd
  obtain ⟨χ, hχ⟩ := characterOfScalarAction P.zeroLevi _ ((hc.2 _ _ hHC).1 hM)
  obtain ⟨_, hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ) (L := P.zeroLevi.lieAlgebra)
  obtain ⟨_, hT⟩ := P.zeroLevi.exists_thetaStableCartan_conj hM hX
  obtain ⟨_, _, _, _, hTC, _, _, _, _, hInf⟩ := inducedInfinitesimalCharacter 𝔸 G R P hR _ hT
  obtain ⟨Λ, hΛ⟩ := harishChandraParameterExistence _ _ hTC χ
  obtain ⟨_, ξ, _, _, hξ⟩ := (hInf σ Λ χ hΛ ⟨_, _, hHC, hχ⟩).1 ν
  exact ⟨ξ, hξ⟩

include hirr in
theorem finiteLength_smoothInduction_harishChandra (hR : R.IsInnerType) :
    let A := GKStableSubspaces (harishChandraKAction R π) (harishChandraLieAction R π)
    WellFoundedLT A ∧ WellFoundedGT A := by
  obtain ⟨χ, hχ⟩ := P.exists_character_normalizedInduction σ ν hσ hirr hR
  have hHC := isHarishChandraModuleOf_harishChandra R π
  have ha := P.isAdmissible_smoothInductionFrechet σ ν hσ hirr
  let T : (π).Space →L[ℂ] (τ).Space :=
    ⟨P.normalizedInductionEmbed σ ν, P.continuous_normalizedInductionEmbed σ ν⟩
  have hc := FrechetRepresentation.hasInfinitesimalCharacter_of_injective π τ T
    (P.injective_normalizedInductionEmbed σ ν)
    (fun g F => (P.normalizedInductionRep_embed σ ν g F).symm) hχ
  exact (infinitesimalCharacterFiniteLength 𝔸 G R hR χ).2 _ _ _ hHC.2.2
    (fun d η hη => finiteDimensional_gkIntertwiners R π ha hHC.1 d η hη) hc

include hirr in
theorem finiteLength_smoothInductionFrechet (hR : R.IsInnerType) :
    WellFoundedLT (π).ClosedInvariantSubspaces ∧ WellFoundedGT (π).ClosedInvariantSubspaces :=
  FrechetRepresentation.finiteLength_closedInvariantSubspaces π
    (P.isAdmissible_smoothInductionFrechet σ ν hσ hirr)
    (P.finiteLength_smoothInduction_harishChandra σ ν hσ hirr hR)

end ParabolicPair
end Langlands.RealReductive
