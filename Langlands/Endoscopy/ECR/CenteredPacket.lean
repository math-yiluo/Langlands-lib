import Langlands.Endoscopy.ECR.CenteredLoss
import Langlands.Representation.Classification.SegmentHeadSupportStep

/-! # Trimming a centered Langlands parameter and comparing packet sums -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
open Packet GradedDerivative DirectSum OrdinarySelection DerivativeRank
open PadicField.TopologicalData SmoothRep.FiniteLengthGrothendieckGroup
open Langlands.Classification Langlands.Classification.SegmentCenter
open scoped Classical
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m n k p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
local notation "𝒟" => ({} : E.TopologicalData)

/-- The two multisegment labels differ by trimming all `k` copies of `Δ`.
Both actual representations are Langlands heads, with no chosen ordering. -/
structure CenteredTrimming (Δ : (𝒟).Segment.{max v w,v}) (k : ℕ)
    (V : Simple.{v,max v w} (GeneralLinear n E.Carrier))
    (Y : Simple.{v,max v w} (GeneralLinear m E.Carrier)) : Prop where
  center : HasCenter Δ 0
  length : 1 < Δ.length
  labels : ∃ a : (𝒟).Multisegment.{max v w,v}, CommonCenter a 0 ∧ a.count Δ = k ∧
    a.IsLanglandsHead V.obj ∧ (trimCopies a Δ length).IsLanglandsHead Y.obj

variable {V : Simple.{v,max v w} (GeneralLinear n E.Carrier)}
    {Y : Simple.{v,max v w} (GeneralLinear m E.Carrier)}
    {Δ : ({} : E.TopologicalData).Segment.{max v w,v}}

set_option maxHeartbeats 800000 in
theorem simpleClass_of_unlinked_head (B : (𝒟).SegmentProductDatum.{max v w,v} n)
    (h : B.IsLanglandsHead V.obj) (hu : B.multisegment.IsUnlinked) :
    simpleClass V = simpleClass (simpleHeadProduct B h.2.1 hu) := by
  have hi := (simpleHeadProduct.{v,w} B h.2.1 hu).property.1
  unfold simpleHeadProduct at hi
  change B.induced.IsIrreducible at hi
  obtain ⟨e⟩ := SegmentHeadSupport.IsIrreducibleHead.nonempty_equiv_of_quotient h.2.2 hi
    (Representation.IntertwiningMap.id B.induced.representation) Function.surjective_id
  rw [simpleHeadProduct_class]
  unfold simpleClass headProductClass
  exact ofRepresentation_eq_of_equiv (A := V.obj) (B := B.induced) _ _ e.symm

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hd : 0 < d)
    (he : Endpoints (E := E) σ τ Δ) (H : CenteredTrimming Δ k V Y)

include hσ hc ha hi he H

theorem CenteredTrimming.expansion :
    EndpointExpansion σ τ hd k (simpleClass V) (simpleClass Y) := by
  obtain ⟨a,hA,rfl,⟨B,hb,hB⟩,⟨C,ht,hC⟩⟩ := H.labels
  subst a
  have hu : C.multisegment.IsUnlinked := ht.symm ▸ (hA.trim H.center H.length).unlinked
  rw [simpleClass_of_unlinked_head B hB hA.unlinked,simpleClass_of_unlinked_head C hC hu]
  exact centered_expansion.{u,v,w,r} σ hσ hc τ ha hi hd he H.center H.length B hB.2.1 C hC.2.1 hA ht

variable [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ m, MeasurableSpace (Product d m E.Carrier)] [∀ m, BorelSpace (Product d m E.Carrier)]
    (T : TwistedExtension (glTwist σ n hσ) V.obj.representation)
    (U : TwistedExtension (glTwist σ m hσ) Y.obj.representation)
local notation "K" => totalDerivative σ hσ hc τ ha hi hd μ
local notation "source" => simpleCharacter σ hσ μ V T
local notation "target" => simpleCharacter σ hσ μ Y U

/-- Before comparing stable distributions the scalar is rational and unique. -/
theorem CenteredTrimming.twisted :
    (∃! q : ℚ, divided K k source = (q : ℂ) • target) ∧
    ∀ a, k < a → divided K a source = 0 := by
  have h := H.expansion σ hσ hc τ ha hi hd he
  refine ⟨totalCharacter_scalar σ hσ hc τ ha hi hd μ (B := V.obj) T
    (SmoothRep.hasFiniteLength_of_isIrreducible V.property.1) k Y U h.1 h.support, ?_⟩
  intro a ha'
  apply totalCharacter_vanish
  intro b _
  rw [show ofRepresentation V.obj (SmoothRep.hasFiniteLength_of_isIrreducible V.property.1) = simpleClass V from rfl,
    h.above ha' b,map_zero]

variable {A : Type*} {P Q : Module.End ℕ (A →₀ ℕ)}
    {S : Submodule ℂ (A →₀ ℂ)} (hs : ∀ v ∈ S, complexEnd P v ∈ S)
    (L : S →ₗ[ℂ] ⨁ i, Characters.{u,v,max v w} σ hσ μ i) (hinj : Function.Injective L)
    (hL : ∀ v, L ((complexEnd P).restrict hs v) = totalDerivative σ hσ hc τ ha hi hd μ (L v))
    {I J C D : Type*} [AddCommGroup C] [AddCommGroup D]
    {s : I ↪ A} {t : J ↪ A} {X : PairedPacket I C} {Z : PairedPacket J D}
    (hx : packet s X ∈ S) (hz : packet t Z ∈ S)
    (start : L ⟨packet s X,hx⟩ = simpleCharacter σ hσ μ V T)
    (finish : L ⟨packet t Z,hz⟩ = simpleCharacter σ hσ μ Y U)
    (hm : Z.MultiplicityFree) (j : Z.Occ)

include hs hinj hL start finish hm j

/-- Multiplicity one requires no factorial-divisibility or induction identities. -/
theorem CenteredTrimming.packet_one (hk : k = 1) :
    K source = target ∧ X.StableDerivative Z (coeff P 1 s t) 1 ∧
      ∀ i, (P ^ 2) (Finsupp.single (s (X.label i)) 1) = 0 := by
  subst k
  have h := H.expansion σ hσ hc τ ha hi hd he
  refine packet_comparison_one σ hσ hc τ ha hi hd μ hs L hinj hL hx hz (B := V.obj) T
    (SmoothRep.hasFiniteLength_of_isIrreducible V.property.1) Y U
    start finish hm j (by simpa using h.1) ?_ ?_
  · change ordinaryPower (E := E) σ τ hd 1 m n (simpleClass V) = _
    simpa using h.top
  · intro b _
    rw [show ofRepresentation V.obj (SmoothRep.hasFiniteLength_of_isIrreducible V.property.1) = simpleClass V from rfl,
      h.above (by decide : 1 < 2) b,map_zero]

/-- The stable and twisted scalar is binary and equals one for order zero or one.
Every higher ordinary power on an individual packet member vanishes. -/
theorem CenteredTrimming.packets (hl : X.MultiplicityFree) (hP : CuspidalDerivative P Q)
    (hint : ∀ i a, k.factorial ∣ (P ^ k) (Finsupp.single (s (X.label i)) 1) a) :
    ∃ ε : ℂ, (ε = 0 ∨ ε = 1) ∧ (k ≤ 1 → ε = 1) ∧ divided K k source = ε • target ∧
      (∀ a, k < a → divided K a source = 0) ∧ X.StableDerivative Z (coeff P k s t) ε ∧
      ∀ a, k < a → ∀ i, (P ^ a) (Finsupp.single (s (X.label i)) 1) = 0 := by
  have h := H.expansion σ hσ hc τ ha hi hd he
  obtain ⟨ε,hε,h1,ht,hv,hD,hn⟩ := packet_of_endpoints σ hσ hc τ ha hi hd μ hs L hinj hL
    hx hz (B := V.obj) T (SmoothRep.hasFiniteLength_of_isIrreducible V.property.1) Y U
    start finish hm j k h hl hP hint
  refine ⟨ε,hε,?_,ht,hv,hD,?_⟩
  · intro hle
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · apply hε.resolve_left
      intro hz'
      have hne : source ≠ 0 := totalCharacter_ne_zero σ hσ hc μ (B := V.obj) T
        (SmoothRep.hasFiniteLength_of_isIrreducible V.property.1) V.property.1
      rw [hz',zero_smul,divided_zero,Module.End.one_apply] at ht
      exact hne ht
    · exact h1 (by omega)
  · intro a ha' i
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha'
    rw [add_comm,pow_add,Module.End.mul_apply,hn,map_zero]

end Langlands.Endoscopy.ECR.SymmetricBlocks
