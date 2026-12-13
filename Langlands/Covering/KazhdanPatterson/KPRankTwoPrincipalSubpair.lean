import Langlands.Covering.KazhdanPatterson.KPRankTwoSourceDichotomy
import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalParameters
import Langlands.Covering.KazhdanPatterson.KPCuspidalHeadCriterion
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof

/-! # Subrepresentations of matched rank-two principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Two embeddings into the inductions attached to a common covered torus datum. -/
def IsRankTwoPrincipalSubpair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
    (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (D : LocalSplitData (projection σ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P : KPPrincipalSeriesCharacter σ D ε)
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε) {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear 2 F) W) : Prop :=
  letI := D.topology
  SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj ∧
    ∃ f : π.IntertwiningMap (rankTwoLinearPrincipal (P.rankTwoParameter H hσ hA)), Function.Injective f

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {hn : (n : F) ≠ 0} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {P : KPPrincipalSeriesCharacter σ D ε} {L : KPGenuineSmoothRep.{0,0} σ D.topology ε}
  {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear 2 F) W}

private theorem borel_proper (F : Type) [Field F] : (singletons 2).parabolic F ≠ ⊤ := by
  intro he
  have hs : Subsingleton (Fin 2) := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top _ he
  exact not_subsingleton (Fin 2) hs

/-- A nonzero irreducible subrepresentation has nonzero normalized Jacquet module. -/
theorem KPPrincipalSeriesCharacter.rankTwo_sub_not_quasicuspidal
    (hi : letI := D.topology; L.obj.IsIrreducible)
    (hs : letI := D.topology; SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj) :
    letI := D.topology
    ¬ IsKPQuasicuspidal σ D hn L.obj.representation := by
  let := D.topology
  intro h
  obtain ⟨f, hf⟩ := hs
  have : L.obj.representation.IsIrreducible := hi
  have : Nontrivial L.obj := CuspidalSupport.nontrivial_of_isIrreducible L.obj.representation
  obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
  have hj := subsingleton_kpNormalizedJacquet_of_isKPQuasicuspidal σ D hn ε L h _ (borel_proper F)
  let e := kpNormalizedFrobenius σ D hn (singletons 2) ε L P.torusRepresentation
  have hz : e (SmoothRep.hom f) = 0 := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  have he : SmoothRep.hom f = 0 := e.map_eq_zero_iff.mp hz
  exact hv (hf (by rw [he]; rfl))

local notation "B₂" => (singletons 2)
local notation "U₂" => (GeneralLinear.BlockShape.unipotentSubgroup B₂ F)

set_option maxHeartbeats 900000 in
/-- Evaluation on translates detects a nonzero vector even inside a proper subrepresentation. -/
theorem rankTwo_not_supercuspidal_of_embedding {χ : Fin 2 → Fˣ →* ℂˣ} (hi : π.IsIrreducible)
    (f : π.IntertwiningMap (rankTwoLinearPrincipal χ)) (hf : Function.Injective f) :
    ¬ GeneralLinear.IsSupercuspidal π := by
  intro h
  have hs := h.2 B₂ (borel_proper F) 1
  rw [CuspidalSupport.conjugateUnipotent_one] at hs
  have : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible π
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  apply hv
  apply hf
  refine Subtype.ext (Subtype.ext (funext fun g => ?_))
  let τ := (B₂).blockTensor (V := fun _ => ℂ) (rankTwoLines χ)
  rw [← rankTwoBorelEvaluation_translate τ g (f v), ← rankTwoBorelEvaluation_translate τ g (f 0)]
  erw [← f.isIntertwining, ← f.isIntertwining]
  exact congrArg (rankTwoBorelEvaluation τ) (congrArg (Jacquet.map U₂ ⊥ bot_le f)
    (Subsingleton.elim (Jacquet.mk π U₂ (π g v)) (Jacquet.mk π U₂ (π g 0))))

namespace IsRankTwoPrincipalSubpair

variable {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  {hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {ω : Fˣ →* ℂˣ}
  {ωt : Subgroup.center σ.Extension →* ℂˣ}
  (h : IsRankTwoPrincipalSubpair hn H hσ hA D P L π)
  (hp : ∀ z : Fˣ, ωt ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ = ω z)

include h hp

/-- A prescribed genuine central character determines the scalar action on the ordinary side. -/
theorem linear_scalar (hi : letI := D.topology; L.obj.IsIrreducible)
    (hw : letI := D.topology; HasScalarCharacter L.obj.representation (Subgroup.center σ.Extension).subtype ωt) :
    HasScalarCharacter π scalar ω := by
  let := D.topology
  obtain ⟨⟨j, hj⟩, f, hf⟩ := h
  have ht := eq_of_hasScalarCharacter hi hw ((P.rankTwoAmbientCharacter_action hn).of_injective
    (SmoothRep.hom j) hj)
  have he : ω = P.rankTwoParameter H hσ hA 0 * P.rankTwoParameter H hσ hA 1 := by
    apply MonoidHom.ext
    intro z
    rw [← hp, ht, P.rankTwoAmbientCharacter_power H hσ hA]
  rw [he]
  exact (rankTwoLinearPrincipal_scalar _).of_injective f hf

/-- The converse uses the description of the centre by scalar powers and coefficients. -/
theorem genuine_scalar (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (he : ∀ a, ωt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
    (hi : π.IsIrreducible) (hw : HasScalarCharacter π scalar ω) :
    letI := D.topology
    HasScalarCharacter L.obj.representation (Subgroup.center σ.Extension).subtype ωt := by
  let := D.topology
  obtain ⟨⟨j, hj⟩, f, hf⟩ := h
  have hs := rankTwo_scalar_of_embedding hi hw f hf
  have ht := P.rankTwoAmbientCharacter_eq hn H hσ hA hskew hrad ωt he (by intro z; rw [hp, hs])
  rw [← ht]
  exact (P.rankTwoAmbientCharacter_action hn).of_injective (SmoothRep.hom j) hj

end IsRankTwoPrincipalSubpair
end Langlands.KazhdanPatterson
