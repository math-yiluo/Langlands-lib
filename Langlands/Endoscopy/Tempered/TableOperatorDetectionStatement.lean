import Langlands.Endoscopy.Tempered.OperatorNonvanishingStatement
import Langlands.Endoscopy.Tempered.ResidualTransferStatement
import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement
import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # The table's operator sum on connected tests -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis Whittaker

universe u v w i g r o a j y t l q m n

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)

/-- Restriction of the full induction indexed by a residual occurrence. -/
abbrev restrictedInd (b : (B.packet p.residual).Occ) :=
  (R.ind p ((B.packet p.residual).toSupport b)).comp (residualGroup B x).subtype

/-- The paired operator before restriction to any diagonal block. -/
abbrev occurrenceMap (z : p.Word) (b : (B.packet p.residual).Occ) :=
  (R.selfMap p z ((B.packet p.residual).toSupport b)).toLinearMap

end

section
variable {H : Type g} [Group H] [TopologicalSpace H] {F : Type m}
    {Z : F → Type n} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]

/-- Equivariant resolution of each restricted induction. Each diagonal block
vanishes or agrees, up to transport, with the operator indexed by its tag. -/
structure BlockResolution (ρ : ∀ b, Representation ℂ H (Z b)) (A : ∀ b, Module.End ℂ (Z b))
    {J : Type j} {V : J → Type y}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
    (Y : ∀ d, Representation ℂ H (V d))
    (T : ∀ d, (Y d).IntertwiningMap (Y d)) where
  adm : ∀ b, IsAdmissible (ρ b)
  I : F → Type t
  [fin : ∀ b, Fintype (I b)]
  X : ∀ b, I b → Type n
  [add : ∀ b k, AddCommGroup (X b k)]
  [mod : ∀ b k, Module ℂ (X b k)]
  σ : ∀ b k, Representation ℂ H (X b k)
  admissible : ∀ b k, IsAdmissible (σ b k)
  inc : ∀ b k, (σ b k).IntertwiningMap (ρ b)
  proj : ∀ b k, Representation.IntertwiningMap (ρ b) (σ b k)
  resolve : ∀ b, ∑ k, (inc b k).toLinearMap ∘ₗ (proj b k).toLinearMap = LinearMap.id
  tag : ∀ b, I b → Option J
  exchanged : ∀ b k, tag b k = none →
    (proj b k).toLinearMap ∘ₗ A b ∘ₗ (inc b k).toLinearMap = 0
  fixed : ∀ b k d, tag b k = some d → ∃ e : (σ b k).Equiv (Y d),
    e.toLinearEquiv.conj
      ((proj b k).toLinearMap ∘ₗ A b ∘ₗ (inc b k).toLinearMap) =
        (T d).toLinearMap

attribute [instance] BlockResolution.fin

/-- Count the fixed blocks, retaining every copy of a residual class. -/
def BlockResolution.count [Fintype F] {ρ : ∀ b, Representation ℂ H (Z b)}
    {A : ∀ b, Module.End ℂ (Z b)}
    {J : Type j} [DecidableEq J] {V : J → Type y}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
    {Y : ∀ d, Representation ℂ H (V d)}
    {T : ∀ d, (Y d).IntertwiningMap (Y d)} (S : BlockResolution ρ A Y T) (d : J) : ℕ :=
  ∑ b, ∑ k, if S.tag b k = some d then 1 else 0
end

/-- The normalized operator distribution is unchanged by averaging on the identity
component. One represented generic tag with surjective operator detects it. -/
def TableOperatorDetectionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (z : p.Word)
    [LocallyCompactSpace (residualGroup B x)] [MeasurableSpace (residualGroup B x)]
    [BorelSpace (residualGroup B x)] (ν : Measure (residualGroup B x)) [ν.IsHaarMeasure],
    ν = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) →
    ∀ (ε : (B.group x).X) (c : residualGroup B x ≃ₜ* residualGroup B x),
    (∀ h : residualGroup B x, (h : (B.group x).X) * ε = ε * (c h : (B.group x).X)) →
    MeasurePreserving c ν ν →
    ∀ {J : Type j} [Fintype J] [DecidableEq J] {V : J → Type y}
      [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (Y : ∀ d, Representation ℂ (residualGroup B x) (V d)) (hY : ∀ d, IsAdmissible (Y d))
      (T : ∀ d, (Y d).IntertwiningMap (Y d))
      (S : BlockResolution.{g,j,y,t,o,max g r} (restrictedInd R p) (occurrenceMap R p z) Y T),
      let extend := cosetTest (residualGroup B x) (B.group x).identity.isOpen 1
      (∀ f, R.value p z (extend (outerAverage c f)) = R.value p z (extend f) ∧
        R.value p z (extend f) = (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
          operatorSum ν Y hY (fun d => (S.count d : ℂ) • T d) f) ∧
      ∀ (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ)
        (_ : ∀ d, Splitting.{g,y,l,q} (Y d)) (d₀ : J),
        Module.finrank ℂ (functionals U χ (Y d₀)) = 1 →
        (∀ d, d ≠ d₀ → ¬ Nontrivial (functionals U χ (Y d))) →
        (∃ b k, S.tag b k = some d₀) → Function.Surjective (T d₀) →
        ∃ f, R.value p z (extend (outerAverage c f)) ≠ 0

end Langlands.Endoscopy.Tempered
