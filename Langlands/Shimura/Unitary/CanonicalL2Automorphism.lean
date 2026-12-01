import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Analysis.Local.PeriodicQuotientAutomorphism
import Langlands.Global.AdelicGroupPolish

/-! # Pulling back `L²([G])` along a periodic automorphism

A continuous automorphism `θ` of `G(𝔸_F)` of finite order that preserves `A_G G(F)` induces a
measure-preserving homeomorphism of `[G]`, hence a linear isometric equivalence `U` of
`L²([G])`, `(U f)(x) = f(θ x)`. It intertwines the right regular representation composed with
`θ` with the right regular representation, so it carries a closed irreducible summand `T` to a
closed irreducible summand `U(T)` isometrically equivalent to `T ∘ θ`. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.Global.RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

section Automorphism

variable (θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
  (hθ : ∀ x, θ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)

/-- The homeomorphism of `[G] = A_G G(F) \ G(𝔸_F)` induced by an automorphism preserving
`A_G G(F)`: the class of `x` goes to the class of `θ x`. -/
abbrev canonicalQuotientAutomorphism : CanonicalQuotient F G ≃ₜ CanonicalQuotient F G :=
  quotientAutomorphism (canonicalRationalSubgroup F G) θ hθ

theorem canonicalQuotientAutomorphism_mk (x : AdelicGroupPoints F G) :
    canonicalQuotientAutomorphism θ hθ (LeftCosetSpace.mk _ x) =
      LeftCosetSpace.mk _ (θ x) := rfl

theorem canonicalQuotientAutomorphism_rightTranslate (g : AdelicGroupPoints F G)
    (q : CanonicalQuotient F G) :
    canonicalQuotientAutomorphism θ hθ (LeftCosetSpace.rightTranslate _ g q) =
      LeftCosetSpace.rightTranslate _ (θ g) (canonicalQuotientAutomorphism θ hθ q) := by
  induction q using Quotient.inductionOn with
  | _ x =>
    change LeftCosetSpace.mk _ (θ (x * g)) = LeftCosetSpace.mk _ (θ x * θ g)
    rw [map_mul]

variable (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)

include hCST hG in
/-- A periodic automorphism preserving `A_G G(F)` preserves the canonical measure on `[G]`. -/
theorem measurePreserving_canonicalQuotientAutomorphism {d : ℕ} (hd : d ≠ 0)
    (hper : ∀ x, (⇑θ)^[d] x = x) :
    MeasurePreserving (canonicalQuotientAutomorphism θ hθ) (canonicalMeasure F G)
      (canonicalMeasure F G) := by
  have := canonicalQuotient_borelSpace F G hCST hG
  have := canonicalSubgroupHaarMeasure_isHaarMeasure F G hCST hG
  have hClosed := isClosed_canonicalRationalSubgroup F G hCST hG
  have : LocallyCompactSpace (canonicalRationalSubgroup F G) := hClosed.locallyCompactSpace
  have : TopologicalSpace.PseudoMetrizableSpace (canonicalRationalSubgroup F G) := by
    have h := TopologicalSpace.PseudoMetrizableSpace.subtype (X := AdelicGroupPoints F G)
      (canonicalRationalSubgroup F G : Set (AdelicGroupPoints F G))
    exact h
  have : (canonicalSubgroupHaarMeasure F G hCST hG).Regular :=
    Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact (periodicQuotientAutomorphismPreservation (canonicalRationalSubgroup F G) hClosed
    (canonicalMeasure_isCompatible F G hCST hG) θ hθ hd hper).1

/-- The homeomorphism `canonicalQuotientAutomorphism` as a measurable equivalence of the
quotient σ-algebra (which is Borel). -/
def canonicalQuotientMeasurableEquiv : CanonicalQuotient F G ≃ᵐ CanonicalQuotient F G :=
  haveI := canonicalQuotient_borelSpace F G hCST hG
  (canonicalQuotientAutomorphism θ hθ).toMeasurableEquiv

@[simp] theorem coe_canonicalQuotientMeasurableEquiv :
    ⇑(canonicalQuotientMeasurableEquiv θ hθ hCST hG) = canonicalQuotientAutomorphism θ hθ :=
  rfl

theorem measurePreserving_canonicalQuotientMeasurableEquiv {d : ℕ} (hd : d ≠ 0)
    (hper : ∀ x, (⇑θ)^[d] x = x) :
    MeasurePreserving (canonicalQuotientMeasurableEquiv θ hθ hCST hG) (canonicalMeasure F G)
      (canonicalMeasure F G) :=
  measurePreserving_canonicalQuotientAutomorphism θ hθ hCST hG hd hper

set_option maxRecDepth 20000 in
/-- Pullback along `θ` as a linear isometric equivalence of `L²([G])`. -/
def canonicalL2Automorphism {d : ℕ} (hd : d ≠ 0) (hper : ∀ x, (⇑θ)^[d] x = x) :
    Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G) :=
  let e := canonicalQuotientMeasurableEquiv θ hθ hCST hG
  let hm : MeasurePreserving e (canonicalMeasure F G) (canonicalMeasure F G) :=
    measurePreserving_canonicalQuotientMeasurableEquiv θ hθ hCST hG hd hper
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ e hm)
    (Lp.compMeasurePreservingₗᵢ ℂ e.symm (MeasurePreserving.symm e hm)).toLinearMap
    (LinearMap.ext fun f => by
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
      rw [← Lp.compMeasurePreserving_comp_apply,
        compMeasurePreserving_congr _ (MeasurePreserving.id _) e.symm_comp_self]
      exact Lp.compMeasurePreserving_id_apply f)
    (LinearMap.ext fun f => by
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
      rw [← Lp.compMeasurePreserving_comp_apply,
        compMeasurePreserving_congr _ (MeasurePreserving.id _) e.self_comp_symm]
      exact Lp.compMeasurePreserving_id_apply f)

set_option maxRecDepth 20000 in
theorem canonicalL2Automorphism_apply {d : ℕ} (hd : d ≠ 0) (hper : ∀ x, (⇑θ)^[d] x = x)
    (f : Lp ℂ 2 (canonicalMeasure F G)) :
    canonicalL2Automorphism θ hθ hCST hG hd hper f =
      Lp.compMeasurePreserving (canonicalQuotientMeasurableEquiv θ hθ hCST hG)
        (measurePreserving_canonicalQuotientMeasurableEquiv θ hθ hCST hG hd hper) f :=
  rfl

theorem coeFn_canonicalL2Automorphism {d : ℕ} (hd : d ≠ 0) (hper : ∀ x, (⇑θ)^[d] x = x)
    (f : Lp ℂ 2 (canonicalMeasure F G)) :
    canonicalL2Automorphism θ hθ hCST hG hd hper f =ᵐ[canonicalMeasure F G]
      fun q => f (canonicalQuotientAutomorphism θ hθ q) := by
  rw [canonicalL2Automorphism_apply]
  exact Lp.coeFn_compMeasurePreserving f _

set_option maxRecDepth 20000 in
/-- Pullback along `θ` intertwines the right action of `θ g` with that of `g`. -/
theorem canonicalL2Automorphism_rightAction {d : ℕ} (hd : d ≠ 0) (hper : ∀ x, (⇑θ)^[d] x = x)
    (g : AdelicGroupPoints F G) (f : Lp ℂ 2 (canonicalMeasure F G)) :
    canonicalL2Automorphism θ hθ hCST hG hd hper (canonicalL2RightAction F G hCST hG (θ g) f) =
      canonicalL2RightAction F G hCST hG g (canonicalL2Automorphism θ hθ hCST hG hd hper f) := by
  change Lp.compMeasurePreserving (canonicalQuotientMeasurableEquiv θ hθ hCST hG) _
      (Lp.compMeasurePreserving
        (LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F G) (θ g)) _ f) =
    Lp.compMeasurePreserving
      (LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F G) g) _
      (Lp.compMeasurePreserving (canonicalQuotientMeasurableEquiv θ hθ hCST hG) _ f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply compMeasurePreserving_congr
  funext q
  exact (canonicalQuotientAutomorphism_rightTranslate θ hθ g q).symm

end Automorphism

end Langlands.Global.RestrictionSplitCentre

namespace Langlands.Shimura.HarrisClozel

section Transport

variable {Γ H : Type} [Group Γ] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {ρ : Representation ℂ Γ H}

/-- The image of a subrepresentation under a linear isometric equivalence `U` satisfying
`U ∘ ρ (θ g) = ρ g ∘ U`. -/
def Subrepresentation.mapIsometry (θ : Γ ≃* Γ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ g f, U (ρ (θ g) f) = ρ g (U f)) (T : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := T.toSubmodule.map U.toLinearEquiv.toLinearMap
  apply_mem_toSubmodule g := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨ρ (θ g) f, T.apply_mem_toSubmodule _ hf, ?_⟩
    exact hU g f

theorem Subrepresentation.mem_mapIsometry (θ : Γ ≃* Γ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ g f, U (ρ (θ g) f) = ρ g (U f)) (T : Subrepresentation ρ) (f : H) :
    f ∈ (Subrepresentation.mapIsometry θ U hU T).toSubmodule ↔ U.symm f ∈ T.toSubmodule := by
  change f ∈ T.toSubmodule.map U.toLinearEquiv.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  rfl

theorem symm_intertwine (θ : Γ ≃* Γ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ g f, U (ρ (θ g) f) = ρ g (U f)) (g : Γ) (f : H) :
    U.symm (ρ g f) = ρ (θ g) (U.symm f) := by
  apply U.injective
  rw [hU, U.apply_symm_apply, U.apply_symm_apply]

/-- The image of a closed irreducible summand under such a `U` is closed irreducible. -/
theorem isClosedIrreducible_mapIsometry (θ : Γ ≃* Γ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ g f, U (ρ (θ g) f) = ρ g (U f)) {T : Subrepresentation ρ}
    (hT : IsClosedIrreducible T) :
    IsClosedIrreducible (Subrepresentation.mapIsometry θ U hU T) := by
  obtain ⟨hne, hcl, hirr⟩ := hT
  have hset : ((Subrepresentation.mapIsometry θ U hU T).toSubmodule : Set H) =
      U.symm ⁻¹' (T.toSubmodule : Set H) := by
    ext f
    exact Subrepresentation.mem_mapIsometry θ U hU T f
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hne
    rw [eq_bot_iff]
    intro f hf
    have : U f ∈ (Subrepresentation.mapIsometry θ U hU T).toSubmodule := by
      rw [Subrepresentation.mem_mapIsometry, U.symm_apply_apply]
      exact hf
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    simpa using this
  · rw [hset]
    exact hcl.preimage U.symm.continuous
  · intro W hW hWcl
    -- pull `W` back to a closed invariant subspace of `T`
    let W' : Subrepresentation ρ :=
      { toSubmodule := W.toSubmodule.map U.symm.toLinearEquiv.toLinearMap
        apply_mem_toSubmodule := by
          intro g
          rintro _ ⟨f, hf, rfl⟩
          refine ⟨ρ (θ.symm g) f, W.apply_mem_toSubmodule _ hf, ?_⟩
          change U.symm (ρ (θ.symm g) f) = ρ g (U.symm f)
          rw [symm_intertwine θ U hU, MulEquiv.apply_symm_apply] }
    have hW'set : (W'.toSubmodule : Set H) = U ⁻¹' (W.toSubmodule : Set H) := by
      ext f
      change f ∈ W.toSubmodule.map U.symm.toLinearEquiv.toLinearMap ↔ _
      rw [Submodule.mem_map_equiv]
      rfl
    have hle : W'.toSubmodule ≤ T.toSubmodule := by
      rintro _ ⟨f, hf, rfl⟩
      have := hW hf
      rw [Subrepresentation.mem_mapIsometry] at this
      exact this
    have hW'cl : IsClosed (W'.toSubmodule : Set H) := by
      rw [hW'set]
      exact hWcl.preimage U.continuous
    rcases hirr W' hle hW'cl with h | h
    · left
      rw [eq_bot_iff]
      intro f hf
      have : U.symm f ∈ W'.toSubmodule := ⟨f, hf, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [Submodule.mem_bot]
      simpa using this
    · right
      apply le_antisymm hW
      intro f hf
      rw [Subrepresentation.mem_mapIsometry] at hf
      rw [← h] at hf
      obtain ⟨f', hf', hff'⟩ := hf
      have : f' = f := by
        apply U.symm.injective
        exact hff'
      rw [← this]
      exact hf'

/-- `U` restricts to an isometric equivalence from `T ∘ θ` to `U(T)`. -/
def mapIsometryEquiv (θ : Γ ≃* Γ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ g f, U (ρ (θ g) f) = ρ g (U f)) (T : Subrepresentation ρ) :
    Representation.Equiv (T.toRepresentation.comp θ.toMonoidHom)
      (Subrepresentation.mapIsometry θ U hU T).toRepresentation :=
  Representation.Equiv.mk
    (U.toLinearEquiv.submoduleMap T.toSubmodule)
    (fun g => by
      ext f
      change U (ρ (θ g) f) = ρ g (U f)
      exact hU g f)

theorem isometry_mapIsometryEquiv (θ : Γ ≃* Γ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ g f, U (ρ (θ g) f) = ρ g (U f)) (T : Subrepresentation ρ) :
    Isometry (mapIsometryEquiv θ U hU T) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  change ‖U (f : H)‖ = ‖(f : H)‖
  exact U.norm_map f

end Transport

end Langlands.Shimura.HarrisClozel
