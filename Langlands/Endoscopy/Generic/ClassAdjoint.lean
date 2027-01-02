import Langlands.Endoscopy.Generic.PrincipalAdjoint
import Langlands.Endoscopy.Generic.PrincipalDescent
import Langlands.Endoscopy.Generic.OrdinaryRows

/-! # Adjoint tests from stability of measured group classes -/

namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula Tempered Hecke Filter
open HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

universe h i v o k l u b a s

/-- Class preservation, compatible centralizer measures and transport of the
regular Lie orbits suffice for adjoint tests on a projected chart. -/
def ClassAdjointStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {I : Type i} {χ : CharacterFamily.{h,i,v} H I} {O : Type o} [Fintype O]
    (A : GermModel.{h,i,v,o,k} ψ μ χ O) (t : ℕ → Fˣ)
    (U : ℕ → SchwartzBruhat A.Y → SchwartzBruhat H) (N : O → OrbitTerm μ A.Y)
    {G : Type l} [TopologicalSpace G] (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (π : Module.End ℂ (SchwartzBruhat H)) {P : Type u} (Z : P → Distribution H)
    {K : Type b} (R : TwistedTransferDatum.{h,b,s} H (MonoidHom.id H) K) (C : K → H → Prop)
    {J : Type a} [Fintype J] (z : P → J → K) (w : J → ℂ),
    A.Scaled t U → (∀ r, (N r).x = A.x r) → (∀ r, A.D.regular r = (N r).integral) →
    (∀ b, (∀ i, Z i b = 0) → M 0 (π b)) → (∀ i b, Z i b = ∑ a, w a * ordinarySum R (z i a) b) →
    IsClassSystem (MonoidHom.id H) C R.rep → R.IsNormalized μ → R.factor = (fun _ _ => 1) →
    (∀ r s : O, ∃ (c : H ≃ₜ* H) (E : A.Y ≃L[F] A.Y) (σ : Equiv.Perm O), σ r = s ∧
      (∀ᶠ g in 𝓝 (1 : H), E (A.e.symm g) = A.e.symm (c g)) ∧
      (∀ x y, A.β (E x) (E y) = A.β x y) ∧ (∀ (g : H) x, E (g • x) = c g • E x) ∧
      (∀ j, ∃ h : H, E (A.x j) = h⁻¹ • A.x (σ j) ∧ OrbitTransport (N j) (N (σ j)) c h) ∧
      (∀ k y, C k y → C k (c y)) ∧
      (∀ k j j' (h : H), let y := R.rep k j
        let y' := R.rep k j'
        c y = h⁻¹ * y' * h → (R.centralizerMeasure y).map (fun x => h * c x.val * h⁻¹) =
          (R.centralizerMeasure y').map Subtype.val)) →
    let B : RegularChart H A.Y O :=
      ⟨U, fun j => (A.D.regular j).comp (pairingFourierSB ψ A.symm A.nondeg A.dY)⟩
    (B.projected π).AdjointTests M

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.ClassAdjointStatement
