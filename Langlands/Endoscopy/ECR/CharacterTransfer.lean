import Langlands.Endoscopy.ECR.TopCharacter
import Langlands.Endoscopy.ECR.PacketPowers
import Langlands.Endoscopy.ECR.SmallFactor

/-! # Stable transfer to the actual twisted derivative on general linear characters -/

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
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
open OrdinarySelection SmoothRep.FiniteLengthGrothendieckGroup
variable [∀ m, MeasurableSpace (Product d m E.Carrier)] [∀ m, BorelSpace (Product d m E.Carrier)]
open DerivativeRank

variable {A : Type*} {P Q : Module.End ℕ (A →₀ ℕ)}
    {S : Submodule ℂ (A →₀ ℂ)} (hs : ∀ v ∈ S, complexEnd P v ∈ S)
    (L : S →ₗ[ℂ] ⨁ i, Characters.{u,v,w} σ hσ μ i) (hinj : Function.Injective L)
    (hL : ∀ v, L ((complexEnd P).restrict hs v) = totalDerivative σ hσ hc τ ha hi hd μ (L v))

/-- The stable diagram associated to an injective one-step transfer into the
sum of the spaces of twisted general linear characters. -/
def ofCharacterTransfer : StableSubspace P where
  stable := S
  invariant := hs
  W := ⨁ i, Characters.{u,v,w} σ hσ μ i
  K := totalDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ
  T := L
  injective := hinj
  commutes := hL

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
local notation "Gm" => GeneralLinear m E.Carrier

include hs hinj hL start finish hm j in
/-- The stable sum, individual vanishing one order higher, and the binary scalar
follow from ordinary general linear support and the classical derivative hypotheses. -/
theorem packet_comparison (k : ℕ) (hn : n = m + 2*d*k)
    (hy : let b := ordinaryPower (E := E) σ τ hd k m n (ofRepresentation B hf)
          (specific Y.obj.representation).onK0 b = (total Gm).onK0 b)
    (hnext : ∀ a, n = a + 2*d*(k+1) → (total (GeneralLinear a E.Carrier)).onK0
      (ordinaryPower (E := E) σ τ hd (k+1) a n (ofRepresentation B hf)) = 0)
    (hl : X.MultiplicityFree) (hP : CuspidalDerivative P Q)
    (hint : ∀ i a, k.factorial ∣ (P ^ k) (Finsupp.single (s (X.label i)) 1) a) :
    ∃ ε : ℂ, (ε = 0 ∨ ε = 1) ∧ divided K k source = ε • target ∧
      divided K (k+1) source = 0 ∧ X.StableDerivative Z (coeff P k s t) ε ∧
      ∀ i, (P ^ (k+1)) (Finsupp.single (s (X.label i)) 1) = 0 := by
  obtain ⟨q,hq,_⟩ := totalCharacter_scalar σ hσ hc τ ha hi hd μ (B := B) T hf k Y U hn hy
  have hv := totalCharacter_vanish σ hσ hc τ ha hi hd μ (B := B) T hf (k+1) hnext
  let H := ofCharacterTransfer σ hσ hc τ ha hi hd μ hs L hinj hL
  let R := H.diagram (s := s) (L := X) (t := t) (M := Z) hx hz (Function.Embedding.refl A)
    k (q : ℂ) _ _ start finish hq hv
  have h := R.stable_integral hP hint hl
  exact ⟨q,h.scalar hm j,hq,hv,h,R.member_above⟩

include hs hinj hL start finish hm j in
/-- The order-one comparison needs no classical divisibility or cuspidal identities. -/
theorem packet_comparison_one (hn : n = m + 2*d)
    (hy : ordinaryPower (E := E) σ τ hd 1 m n (ofRepresentation B hf) = simpleClass Y)
    (hnext : ∀ a, n = a + 2*d*2 → (total (GeneralLinear a E.Carrier)).onK0
      (ordinaryPower (E := E) σ τ hd 2 a n (ofRepresentation B hf)) = 0) :
    K source = target ∧ X.StableDerivative Z (coeff P 1 s t) 1 ∧
      ∀ i, (P ^ 2) (Finsupp.single (s (X.label i)) 1) = 0 := by
  obtain ⟨e,he,hq⟩ := totalCharacter_sign σ hσ hc τ ha hi hd μ (B := B) T hf Y U hn hy
  have hv := totalCharacter_vanish σ hσ hc τ ha hi hd μ (B := B) T hf 2 hnext
  let H := ofCharacterTransfer σ hσ hc τ ha hi hd μ hs L hinj hL
  let R := H.diagram (s := s) (L := X) (t := t) (M := Z) hx hz (Function.Embedding.refl A)
    1 e _ _ start finish hq hv
  refine ⟨?_,R.stable_small le_rfl hm j he,R.member_above⟩
  rw [R.positive_sign le_rfl hm j he,one_smul,divided_one] at hq
  exact hq

end Langlands.Endoscopy.ECR.SymmetricBlocks
