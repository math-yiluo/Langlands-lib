import Langlands.Covering.KazhdanPatterson.KPMultisegment
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation

/-! # The products of segment representations in the multisegment classification -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

namespace KPMultisegmentOrdering

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {n : ℕ} {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)

local notation "σ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

private abbrev BlockComparison {s : ℕ} (B : BlockShape s) :=
  NormalizedTwoCocycle.MapData
    (blockLeviCocycle B (fun i => K (B.size i)) H c) (σ s)
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)

/-- Compatibility of `ω` with the cuspidal members of the multisegment. In
positive degree the restricted block tensor for the cuspidal refinement acts by
`ω` on the intersection with the ambient centre. In degree zero compatibility
requires the prescribed action on the coefficient group. -/
def IsCompatible (ω : Subgroup.center (σ r).Extension →* ℂˣ) : Prop :=
  (∃ h : 0 < d.length,
    let B := d.cuspidalShape
    ∃ m : BlockComparison (K := K) (H := H) (c := c) B,
      letI := (D r).topology
      CentralCharacterCompatible (coveredLeviAmbientCenter B (σ r))
        (coveredLeviPowerSubgroup B n (σ r)) (coveredLeviCenterCharacter B (σ r) ω)
        (coveredLeviBlockPowerTensor B n (σ r) hn (D r) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i))
          (d.cuspidalShape_length_pos h) d.cuspidalFactors).obj.representation) ∨
  (d.length = 0 ∧ ∀ a, ω ⟨inl (σ r) a, (σ r).inl_mem_center a⟩ = ε.val a)

/-- The product predicate for a given relation selecting the representation
of each segment. The positive-length product uses normalized induction of a
metaplectic tensor product. The empty product is a line with character `ω`. -/
private def IsSegmentProduct (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε)
    (S : ∀ (i : Fin d.length), (Subgroup.center (σ (d.shape.size i)).Extension →* ℂˣ) →
      KPGenuineSmoothRep.{u, u} (σ (d.shape.size i)) (D (d.shape.size i)).topology ε → Prop) :
    Prop :=
  letI := (D r).topology
  (∃ (h : 0 < d.length)
     (π : ∀ i : Fin d.length,
       KPGenuineSmoothRep.{u, u} (σ (d.shape.size i)) (D (d.shape.size i)).topology ε),
      (∀ i, ∃ ωᵢ, S i ωᵢ (π i)) ∧
      ∃ (m : BlockComparison (K := K) (H := H) (c := c) d.shape)
        (τ : KPGenuineLeviSmoothRep.{u, u} (σ r) (D r).topology ε d.shape),
        IsGenuineMetaplecticTensorProduct d.shape n (σ r) hn (D r) ε
          (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) h π ω τ ∧
        Nonempty (P ≅ (kpNormalizedInduction (σ r) (D r) hn ε d.shape).obj τ)) ∨
  (d.length = 0 ∧ Module.rank ℂ P.obj = 1 ∧
    HasScalarCharacter P.obj.representation (Subgroup.center (σ r).Extension).subtype ω)

/-- The ordered product of the representations `Z(Δᵢ)` for `ω` along `d`.
For a permitted ordering, this is `ζ(m)_ω` in Theorem 7.5. -/
def IsSocleProduct (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε) : Prop :=
  d.IsSegmentProduct ω P (fun i => IsKPSegmentSocle hn hA K H c D ε (d.segments i).val)

/-- The ordered product of the representations `L(Δᵢ)` for `ω` along `d`.
For a permitted ordering, this is `λ(m)_ω` in Theorem 7.5. -/
def IsCosocleProduct (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε) : Prop :=
  d.IsSegmentProduct ω P (fun i => IsKPSegmentHead hn hA K H c D ε (d.segments i).val)

/-- `P` realizes `Z(m)_ω` using the permitted enumeration `d`. -/
def IsZelevinskySocle (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε) : Prop :=
  letI := (D r).topology
  d.IsPrecedenceOrdered ∧ ∃ Q : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε,
    d.IsSocleProduct ω Q ∧ IsIrreducibleSocle Q.obj.representation P.obj.representation

/-- `P` realizes `L(m)_ω` using the permitted enumeration `d`. -/
def IsLanglandsHead (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε) : Prop :=
  letI := (D r).topology
  d.IsPrecedenceOrdered ∧ ∃ Q : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε,
    d.IsCosocleProduct ω Q ∧ IsIrreducibleHead Q.obj.representation P.obj.representation

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
