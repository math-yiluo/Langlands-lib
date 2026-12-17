import Langlands.Endoscopy.Generic.PrincipalRegular
import Langlands.Endoscopy.Generic.Strong
import Langlands.Endoscopy.ECR.TwistedExtension
import Langlands.Endoscopy.PinnedTwist
import Langlands.Representation.Classification.TemperedBlockStatement
import Langlands.LocalField.Canonical
import Langlands.Group.GL.LocalFieldTopology

/-! # A singleton packet and the principal twisted character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory ECR Whittaker
open scoped Classical

universe u v w i g r o t a h x y k j b q m l e f z

/-- A nonzero Whittaker space with scalar action of modulus one. -/
def UnitWhittakerAction {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {θ : MulAut G} {π : Representation ℂ G V} (W : Submodule ℂ (Module.Dual ℂ V))
    (A : TwistedExtension θ π) : Prop :=
  (∃ ℓ : W, ℓ.val ≠ 0) ∧ ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ (ℓ : W) v, ℓ.val (A.op v) = s * ℓ.val v

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The finite-place singleton step with analytic comparison hypotheses on
actual ordinary and twisted characters. -/
def SingletonStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (L : Principal.{u,v,w,i,g,r,t,a} S P)
    {Irr : Type q} {B : Type b} [AddCommGroup B] (Q : Packet.PairedPacket.{q,b,m} Irr B)
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (U : Subgroup H) (χ : U →* ℂˣ) {V : Irr → Type l}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ H (V a))
    (ha : ∀ i, IsAdmissible (π (Q.label i)))
    (_hi : ∀ i, (π (Q.label i)).IsIrreducible)
    (p : ℕ) [Fact p.Prime] (E : PadicField.{e} p),
    letI := E.canonicalNormedField
    letI := E.canonicalValuativeRel
    letI : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
    ∀ {F : Type f} [Field F] [Algebra F E.Carrier]
      (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ : UnitaryAdditiveCharacter E.Carrier) (_hψ : ∀ x, ψ.complex (σ x) = ψ.complex x)
      (n : ℕ),
      let G := GeneralLinear (n + 1) E.Carrier
      letI : MeasurableSpace G := borel G
      letI : BorelSpace G := ⟨rfl⟩
      ∀ (ν : Measure G) [ν.IsHaarMeasure] (ρ : SmoothRep.{0,e,max e z} ℂ G)
        (hadm : IsAdmissible ρ.representation) (_hirr : ρ.representation.IsIrreducible)
        (_ht : E.canonicalTopologicalData.IsTempered ρ.representation)
        (W : TwistedExtension (glTwist σ (n + 1) hσ) ρ.representation)
        (R : PrincipalTests L G H)
        {X : Type x} {Y : Type y} [TopologicalSpace X] [TopologicalSpace Y]
        {O : Type k} [Fintype O] {J : Type j} [Fintype J]
        (A : RegularChart G X O) (A' : RegularChart H Y J)
        (c : O → ℂ) (b : Q.Occ → J → ℂ) (d : ℝ) (z : ℂ) (a : O → ℂ) (r₀ : O) (j₀ : J),
        let D := BaseChange.twistedDistribution ν ρ.representation hadm W.op.toLinearMap
        let T := fun i => Character.distribution μ (π (Q.label i)) (ha i)
        Fintype.card Q.Occ = 1 → Function.Surjective Q.pairing →
        ECR1Statement packet L → R.Realizes packet D (∑ i, T i) →
        A.HasLimit D c → (∀ i, A'.HasLimit (T i) (b i)) →
        LinearIndependent ℂ A.regular → LinearIndependent ℂ A'.regular →
        A'.AdjointTests R.Matches → A.Transfers A' R.Matches d z a →
        (UnitWhittakerAction (glFunctionals ψ n ρ.representation) W → ‖c r₀‖ = d) →
        (∀ i, b i j₀ = if Nontrivial (functionals U χ (π (Q.label i))) then 1 else 0) →
        PacketStrong Q U χ π

end Langlands.Endoscopy.Generic
