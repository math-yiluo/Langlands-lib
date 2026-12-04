import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof

/-! # The central character on genuine ordered products and their constituents -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "σ" => (CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))
local notation "G" => (NormalizedTwoCocycle.Extension σ)

/-- A central character of the inducing representation acts through the same
character on any realization of its normalized induction. -/
theorem kpInduced_hasCentralCharacter {B : BlockShape r} (ω : Subgroup.center G →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} σ (D r).topology ε)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B)
    (hτ : letI : TopologicalSpace G := (D r).topology;
      ∀ (z : Subgroup.center G) (v : τ.obj),
        τ.obj.representation ⟨z.val, center_le_leviPreimage B σ z.property⟩ v = (ω z : ℂ) • v)
    (hP : letI : TopologicalSpace G := (D r).topology;
      Nonempty (P ≅ (kpNormalizedInduction σ (D r) hn ε B).obj τ)) :
    letI : TopologicalSpace G := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω := by
  let : TopologicalSpace G := (D r).topology
  have hω : HasScalarCharacter ((kpNormalizedInduction σ (D r) hn ε B).obj τ).obj.representation
      (Subgroup.center G).subtype ω :=
    kpNormalizedInduction_hasCentralCharacter σ (D r) hn ε B ω τ hτ
  obtain ⟨i⟩ := hP
  let e := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso i)
  exact hω.of_injective e.toIntertwiningMap e.injective

variable {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
  {ω : Subgroup.center (NormalizedTwoCocycle.Extension
    ((K r).pointwiseMul (determinantTwist H c))) →* ℂˣ}
  {P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}

/-- The ordered socle product acts by its prescribed ambient central character. -/
theorem KPMultisegmentOrdering.IsSocleProduct.hasCentralCharacter (h : d.IsSocleProduct ω P) :
    letI : TopologicalSpace G := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω := by
  let : TopologicalSpace G := (D r).topology
  rcases h with ⟨_, _, _, _, τ, hτ, hi⟩ | ⟨_, _, hω⟩
  · exact kpInduced_hasCentralCharacter (hn := hn) ω P τ hτ.2.1 hi
  · exact hω

/-- The ordered cosocle product acts by its prescribed ambient central character. -/
theorem KPMultisegmentOrdering.IsCosocleProduct.hasCentralCharacter (h : d.IsCosocleProduct ω P) :
    letI : TopologicalSpace G := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω := by
  let : TopologicalSpace G := (D r).topology
  rcases h with ⟨_, _, _, _, τ, hτ, hi⟩ | ⟨_, _, hω⟩
  · exact kpInduced_hasCentralCharacter (hn := hn) ω P τ hτ.2.1 hi
  · exact hω

/-- The central character passes to the Zelevinsky socle by its injection. -/
theorem KPMultisegmentOrdering.IsZelevinskySocle.hasCentralCharacter
    (h : d.IsZelevinskySocle ω P) :
    letI : TopologicalSpace G := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω := by
  let : TopologicalSpace G := (D r).topology
  obtain ⟨_, Q, hQ, _, j, hj, _⟩ := h
  exact hQ.hasCentralCharacter.of_injective j hj

/-- The central character passes to the Langlands cosocle by its quotient map. -/
theorem KPMultisegmentOrdering.IsLanglandsHead.hasCentralCharacter
    (h : d.IsLanglandsHead ω P) :
    letI : TopologicalSpace G := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω := by
  let : TopologicalSpace G := (D r).topology
  obtain ⟨_, Q, hQ, _, q, hq, _⟩ := h
  exact hQ.hasCentralCharacter.of_surjective q hq

private theorem centralCharacter_eq_of_iso_of_isIrreducible {ω' : Subgroup.center G →* ℂˣ}
    {P' : KPGenuineSmoothRep.{u, u} σ (D r).topology ε}
    (hP : letI := (D r).topology; P.obj.IsIrreducible)
    (hω : letI := (D r).topology;
      HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω)
    (hω' : letI := (D r).topology;
      HasScalarCharacter P'.obj.representation (Subgroup.center G).subtype ω')
    (hi : letI := (D r).topology; Nonempty (P ≅ P')) : ω = ω' := by
  let : TopologicalSpace G := (D r).topology
  let := hP
  let : Nontrivial P.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) P.obj.representation.asModule
  obtain ⟨i⟩ := hi
  let e := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso i)
  have h : HasScalarCharacter P.obj.representation (Subgroup.center G).subtype ω' :=
    hω'.of_injective e.toIntertwiningMap e.injective
  obtain ⟨v, hv⟩ := exists_ne (0 : P.obj)
  apply MonoidHom.ext
  intro z
  exact Units.ext (smul_left_injective ℂ hv ((hω z v).symm.trans (h z v)))

/-- Isomorphic Zelevinsky realizations have the same ambient central character. -/
theorem KPMultisegmentOrdering.IsZelevinskySocle.centralCharacter_eq_of_iso
    {d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r} {ω' : Subgroup.center G →* ℂˣ}
    {P' : KPGenuineSmoothRep.{u, u} σ (D r).topology ε}
    (h : d.IsZelevinskySocle ω P) (h' : d'.IsZelevinskySocle ω' P')
    (hi : letI := (D r).topology; Nonempty (P ≅ P')) : ω = ω' := by
  have hirr : letI := (D r).topology; P.obj.IsIrreducible := by
    obtain ⟨_, _, _, hP, _⟩ := h
    exact hP
  exact centralCharacter_eq_of_iso_of_isIrreducible hirr h.hasCentralCharacter
    h'.hasCentralCharacter hi

/-- Isomorphic Langlands realizations have the same ambient central character. -/
theorem KPMultisegmentOrdering.IsLanglandsHead.centralCharacter_eq_of_iso
    {d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r} {ω' : Subgroup.center G →* ℂˣ}
    {P' : KPGenuineSmoothRep.{u, u} σ (D r).topology ε}
    (h : d.IsLanglandsHead ω P) (h' : d'.IsLanglandsHead ω' P')
    (hi : letI := (D r).topology; Nonempty (P ≅ P')) : ω = ω' := by
  have hirr : letI := (D r).topology; P.obj.IsIrreducible := by
    obtain ⟨_, _, _, hP, _⟩ := h
    exact hP
  exact centralCharacter_eq_of_iso_of_isIrreducible hirr h.hasCentralCharacter
    h'.hasCentralCharacter hi

end Langlands.KazhdanPatterson
