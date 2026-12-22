import Langlands.Stabilization.Local.MatrixParameter

/-! # Matching pairs and their characters over a splitting field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.MatchingPairs

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Parameter
open Endoscopy.Nonstandard DualTwist TwistedTerms WeilLocalization
open Global Global.AdelicFunctoriality Global.CompletionPadic ClassFieldTheory.Global
open PairFiniteness MatrixParameter

universe u i x y

variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
  {E : FiniteGaloisIntermediateField F Ω}
  {D : BasedDatum.{i,x,y}} {θ : basedAutomorphisms D.datum D.base}

/-- Local value in the presentation of the dual sharp centre in I.2.7. -/
def component (χ : IdeleClasses E →ₜ* U D θ)
    (v : FinitePlace E) (t : (FiniteCompletion E v)ˣ) : Sharp D θ :=
  sharp D θ (χ (finiteClassInclusion E v t))

/-- Test unramifiedness on units at every finite place outside the indicated set. -/
def unramified (V : Finset (FinitePlace F)) (χ : IdeleClasses E →ₜ* U D θ) : Prop :=
  ∀ v ∉ SplittingFiniteness.above E V,
    ∀ t ∈ (Submonoid.ofClass (v.adicCompletionIntegers E)).units, component χ v t = 1

/-- Construction, finiteness and separation of the matching pairs of X.7.5–X.7.6
in compatible coordinates. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (D : BasedDatum.{i,x,y}) (θ : basedAutomorphisms D.datum D.base)
    (σ : (E ≃ₐ[F] E) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val)
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] {α : M ≅ M}
    {L : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL L.n}
    (R : Frame D θ σ (projection S E) L) (A : EllipticCharts α L b) (g : Regular α)
    (B : Marking R A g) (C : ∀ p : XE A g, Coordinates R p.1.val.val (B.k p)),
    IsOfFinOrder θ.val → Compatible R →
    ∃ (P : XE A g → SplittingFiniteness.Parameter S E D θ σ hσ)
      (χ : XE A g → IdeleClasses E →ₜ* U D θ),
      (∀ p, ∃ z, Quotient.mk _ z = (P p).val ∧ z.f = (C p).f ∧
        z.b = QuotientGroup.mk' (dualCentre D) (C p).s) ∧
      (∀ p w, (χ p (WeilAbelianization.toClasses S E w)).val = (C p).f w.val ∧
        R.e (reduced D θ (character (P p).val w)) = b w.val) ∧
      (∀ p v t w, WeilAbelianization.toClasses S E w = finiteClassInclusion E v t →
        (component (χ p) v t = 1 ↔
          ((B.k p)⁻¹ * R.lift w.val * B.k p, w.val) ∈ p.1.val.val.group)) ∧
      (EllipticFiniteness.Elliptic D θ σ → ∀ V : Finset (FinitePlace F),
        {p | unramified V (χ p)}.Finite) ∧
      ∀ v : FinitePlace F, Subsingleton (FinitePlacesAbove E v) →
        ∀ j : Weil.Local.localWeilGroup (padicField v) →ₜ* S.WeilGroup, S.IsLocalWeilMap v j →
          ∀ p r, localize j (P p).val = localize j (P r).val →
            p = r ∨ ∀ V : Finset (FinitePlace F), ∃ w ∉ SplittingFiniteness.above E V,
              ∃ t : (FiniteCompletion E w)ˣ, component (χ p) w t ≠ component (χ r) w t

end Langlands.Stabilization.Local.MatchingPairs
