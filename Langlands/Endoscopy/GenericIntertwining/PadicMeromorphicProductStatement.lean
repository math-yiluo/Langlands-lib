import Langlands.Endoscopy.GenericIntertwining.PadicTwistedProductStatement
import Langlands.Endoscopy.GenericIntertwining.MeromorphicWeylProductStatement

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned Aubert.General
open ArthurNormalization PadicClassical Filter _root_.Topology
open scoped Classical

universe u v l g d t w

/-- Analytic continuation of every flat-section evaluation through `z₀`, agreeing
with the quotient on a locally dense open set and with the chosen regular values
near `z₀` wherever they exist. -/
def Lift.HasNormalizedGerm {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D D' : Parabolic G} {V : Type d} [AddCommGroup V] [Module ℂ V]
    {ι : Type t} [Fintype ι] (x : Lift D D') (K : Subgroup G) (S : Set (LeviParabolic D.M))
    (σ : (ι → ℂ) → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (σ z))
    (r : (ι → ℂ) → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (κ : (ι → ℂ) → ℂ) (z₀ : ι → ℂ) : Prop :=
  ∀ (f : ∀ z, D.sections (σ z)), D.toLevi.Flat K σ f →
  ∀ (g : G) (ℓ : V →ₗ[ℂ] ℂ),
    let test := fun (z : ι → ℂ) (R : SameLeviFamily D.M (σ z)) =>
      ℓ (D'.eval (x.act (σ z)) (x.normalizedOperator (σ z) R (κ z) (f z)) g)
    ∃ F : (ι → ℂ) → ℂ, AnalyticAt ℂ F z₀ ∧
      (∃ O : Set (ι → ℂ), IsOpen O ∧ closure O ∈ 𝓝 z₀ ∧
        ∀ z ∈ O, F z = test z (fun Q Q' => (r z Q Q')⁻¹ • J z Q Q')) ∧
      ∀ᶠ z in 𝓝 z₀, (∃ R, SameLeviFamily.IsNormalizedValue K S σ J r z R) →
        F z = test z (SameLeviFamily.normalizedValue K S σ J r z)

/-- Given existence and the two indicated identities for normalized same-Levi
values on the imaginary axis, the three Weyl operators are regular there and
satisfy the product law both there and as meromorphic families. -/
def PadicMeromorphicProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ)
    {k : Kind} {n : ℕ} (L M N : Levi k n), L.Standard → M.Standard → Form L → Form M →
  ∀ (a b : Signed n), L.Relative M a →
  ∀ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ∀ (J : PadicClassical.Parameter.{u,v} ψ C.w L P)
    {K₀ : Type l} [Field K₀] [Algebra E.field K₀]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U : Frame k n K₀ G} {D D' D'' : Parabolic G} (h : U.Realizes L D E.field)
    {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''} (q : Correction h a b r s t)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    {ι : Type t} [Fintype ι] (H : D.M →* Multiplicative (ι → ℤ)) (q₀ : ℝ)
    (wt : ι → Lattice n),
    (∀ v : V,
      π (Frame.eval h x (-1)) v = ((J.torus x.val).toMul : ℂ) • v) →
  ∀ {η : Type w} (std : η → Parabolic G) (K : Subgroup G),
    let S := parabolicsWithLevi std D.M
    let T := parabolicsWithLevi std D'.M
    let σ := unramifiedTwist π H q₀
    let τ := fun z => r.act (σ z)
    let pair := J.pair ∘ (weightTransport a).symm
    let cont := fun β => J.cont ((weightTransport a).symm β)
    let wt' := fun i => a.act (wt i)
    let ρ := normalizingFactor std D.M C.conventions (frameWeightData U L wt J.pair J.cont)
    let ρ' := normalizingFactor std D'.M C.conventions (frameWeightData U M wt' pair cont)
    let κ₁ := fun z => (arrowAt C L M J.splitting J.pair J.cont a wt z : ℂ)
    let κ₂ := fun z => (arrowAt C M N J.splitting pair cont b wt' z : ℂ)
    let κ := fun z => (arrowAt C L N J.splitting J.pair J.cont (b.comp a) wt z : ℂ)
    ∀ (I : ∀ z, SameLeviFamily D.M (σ z)) (I' : ∀ z, SameLeviFamily D'.M (τ z)),
    D.toLevi ∈ S → r.pullback ∈ S → t.pullback ∈ S →
    r.rep ∈ K → s.rep ∈ K → t.rep ∈ K →
    (∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ Q ∈ S, Q.HasFlatExtensions K σ) →
    (separatingLevis std D.M D.toLevi r.pullback).Finite →
    (separatingLevis std D'.M D'.toLevi s.pullback).Finite →
    (separatingLevis std D.M D.toLevi t.pullback).Finite →
    SameLeviFamily.MeromorphicOn K S σ I → SameLeviFamily.MeromorphicOn K T τ I' →
    let R₀ := SameLeviFamily.normalizedValue K S σ I ρ
    let R₁ := SameLeviFamily.normalizedValue K T τ I' ρ'
    let product := fun z (B : SameLeviFamily D.M (σ z)) (B' : SameLeviFamily D'.M (τ z)) =>
      t.normalizedOperator (σ z) B (κ z) = (D''.map (q.p.cast (σ z))).comp
        ((s.normalizedOperator (τ z) B' (κ₂ z)).comp (r.normalizedOperator (σ z) B (κ₁ z)))
    (∀ z : ι → ℂ, (∀ i, (z i).re = 0) →
      (∃ B, SameLeviFamily.IsNormalizedValue K S σ I ρ z B) ∧
      (∃ B', SameLeviFamily.IsNormalizedValue K T τ I' ρ' z B') ∧
      (R₀ z r.pullback t.pullback).comp (R₀ z D.toLevi r.pullback) = R₀ z D.toLevi t.pullback ∧
      (q.p.transports_pullback.left (σ z) 1).comp (R₀ z r.pullback t.pullback) =
        (R₁ z D'.toLevi s.pullback).comp (r.transports_pullback.left (σ z) 1)) →
    (∀ z : ι → ℂ, (∀ i, (z i).re = 0) → product z (R₀ z) (R₁ z) ∧
      Lift.HasNormalizedGerm r K S σ I ρ κ₁ z ∧ Lift.HasNormalizedGerm s K T τ I' ρ' κ₂ z ∧
      Lift.HasNormalizedGerm t K S σ I ρ κ z) ∧
    (∃ O : Set (ι → ℂ), IsOpen O ∧ Dense O ∧ ∀ z ∈ O,
      product z (fun Q Q' => (ρ z Q Q')⁻¹ • I z Q Q') (fun Q Q' => (ρ' z Q Q')⁻¹ • I' z Q Q'))

end Langlands.Endoscopy.GenericIntertwining
