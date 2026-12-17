import Langlands.Endoscopy.ECR.EndpointPairs
import Langlands.Endoscopy.ECR.CharacterTransfer

/-! # Ordinary endpoint counts in stable packet comparison -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
open Packet GradedDerivative DirectSum
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m n : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)

open OrdinarySelection SmoothRep.FiniteLengthGrothendieckGroup

/-- The ordinary classes are joined by the one-step rule on two labelled sets
of size `k`, with the specified ranks at the ends. -/
def EndpointExpansion (k : ℕ) (c : Classes.{v,w} E n) (y : Classes.{v,w} E m) : Prop :=
  n = m + 2*d*k ∧ ∃ x : Finset (Fin k) → Finset (Fin k) → ∀ j, Classes.{v,w} E j,
    x Finset.univ Finset.univ n = c ∧ x ∅ ∅ m = y ∧
    PairRule (V := Classes.{v,w} E) (d := d) (ordinaryDerivative (E := E) σ τ hd)
      Finset.univ Finset.univ m x

namespace EndpointExpansion
variable {σ τ hd} {k : ℕ} {c : Classes.{v,w} E n} {y : Classes.{v,w} E m}

theorem top (h : EndpointExpansion σ τ hd k c y) :
    ordinaryPower (E := E) σ τ hd k m n c = (k.factorial ^ 2) • y := by
  obtain ⟨hn,x,rfl,rfl,H⟩ := h
  exact H.top (k := k) (by simp) (by simp) hn

theorem above (h : EndpointExpansion σ τ hd k c y) {a : ℕ} (ha : k < a) (b : ℕ) :
    ordinaryPower (E := E) σ τ hd a b n c = 0 := by
  obtain ⟨hn,x,rfl,rfl,H⟩ := h
  exact H.above (by simp) (by simp) hn ha b

theorem support {Y : Simple.{v,w} (GeneralLinear m E.Carrier)}
    (h : EndpointExpansion σ τ hd k c (simpleClass Y)) :
    let u := ordinaryPower (E := E) σ τ hd k m n c
    (specific Y.obj.representation).onK0 u = (total (GeneralLinear m E.Carrier)).onK0 u := by
  dsimp only
  rw [h.top,map_nsmul,map_nsmul,specific_simple,total_simple,
    ite_eq_left (show Nonempty (Y.obj.representation.Equiv Y.obj.representation) from
      ⟨Representation.Equiv.refl _⟩)]

end EndpointExpansion

variable
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
variable [∀ m, MeasurableSpace (Product d m E.Carrier)] [∀ m, BorelSpace (Product d m E.Carrier)]
open DerivativeRank

variable {A : Type*} {P Q : Module.End ℕ (A →₀ ℕ)}
    {S : Submodule ℂ (A →₀ ℂ)} (hs : ∀ v ∈ S, complexEnd P v ∈ S)
    (L : S →ₗ[ℂ] ⨁ i, Characters.{u,v,w} σ hσ μ i) (hinj : Function.Injective L)
    (hL : ∀ v, L ((complexEnd P).restrict hs v) = totalDerivative σ hσ hc τ ha hi hd μ (L v))
variable {I J C D : Type*} [AddCommGroup C] [AddCommGroup D]
    {s : I ↪ A} {t : J ↪ A} {X : PairedPacket I C} {Z : PairedPacket J D}
    (hx : packet s X ∈ S) (hz : packet t Z ∈ S)
    {B : SmoothRep.{0,v,w} ℂ (GeneralLinear n E.Carrier)}
    (T : TwistedExtension (glTwist σ n hσ) B.representation) (hf : B.HasFiniteLength)
    (Y : Simple.{v,w} (GeneralLinear m E.Carrier))
    (U : TwistedExtension (glTwist σ m hσ) Y.obj.representation)
    (start : L ⟨packet s X,hx⟩ = totalCharacter σ hσ μ (B := B) T hf)
    (finish : L ⟨packet t Z,hz⟩ = simpleCharacter σ hσ μ Y U)
    (hm : Z.MultiplicityFree) (j : Z.Occ)

local notation "K" => totalDerivative σ hσ hc τ ha hi hd μ
local notation "source" => totalCharacter σ hσ μ (B := B) T hf
local notation "target" => simpleCharacter σ hσ μ Y U

include hs hinj hL start finish hm j in
/-- Stable comparison from one-step ordinary calculations, with the positive sign
at order one. -/
theorem packet_of_endpoints (k : ℕ)
    (h : EndpointExpansion σ τ hd k (ofRepresentation B hf) (simpleClass Y))
    (hl : X.MultiplicityFree) (hP : CuspidalDerivative P Q)
    (hint : ∀ i a, k.factorial ∣ (P ^ k) (Finsupp.single (s (X.label i)) 1) a) :
    ∃ ε : ℂ, (ε = 0 ∨ ε = 1) ∧ (k = 1 → ε = 1) ∧ divided K k source = ε • target ∧
      (∀ a, k < a → divided K a source = 0) ∧ X.StableDerivative Z (coeff P k s t) ε ∧
      ∀ i, (P ^ (k+1)) (Finsupp.single (s (X.label i)) 1) = 0 := by
  have hv : ∀ a, k < a → divided K a source = 0 := by
    intro a ha
    apply totalCharacter_vanish
    intro b _
    rw [h.above ha b,map_zero]
  obtain ⟨ε,hε,hq,_,hsum,higher⟩ := packet_comparison σ hσ hc τ ha hi hd μ hs L hinj hL
    hx hz (B := B) T hf Y U start finish hm j k h.1 h.support
    (fun b _ => by rw [h.above (Nat.lt_succ_self k) b,map_zero]) hl hP hint
  refine ⟨ε,hε,?_,hq,hv,hsum,higher⟩
  rintro rfl
  obtain ⟨hsame,_⟩ := packet_comparison_one σ hσ hc τ ha hi hd μ hs L hinj hL
    hx hz (B := B) T hf Y U start finish hm j (by simpa using h.1)
    (by simpa using h.top) (fun b _ => by rw [h.above (by decide : 1 < 2) b,map_zero])
  have hu : target ≠ 0 := totalCharacter_ne_zero σ hσ hc μ (B := Y.obj) U _ Y.property.1
  apply smul_left_injective ℂ hu
  change ε • target = (1 : ℂ) • target
  rw [← hq,divided_one,hsame,one_smul]

end Langlands.Endoscopy.ECR.SymmetricBlocks
