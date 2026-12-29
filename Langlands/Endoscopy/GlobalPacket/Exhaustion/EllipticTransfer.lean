import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAssembly
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticSupport

/-! # Elliptic transfer from stable coefficients before regrouping -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 5800
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.HarmonicAnalysis Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter FibreComparison
open Langlands.Endoscopy.Parameter.GlobalGL Packet
open Langlands.Stabilization
universe s v p r g d w m n k
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

/-- An indexing of stable parameters at the given radius. The class map
can identify different parameters. The lifts exhaust the fibre over `c`. -/
structure StableLabels {α β : Type} (q : α → β) (c : β) (L : Type n) where
  Index : Type k
  label : Index → α
  lift : L ≃ {i : Index // q (label i) = c}

namespace LocalPacket
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (M : LocalPacket.{v,p,r,g,d,w} X)
  {Q : Type} (q : ↥(X.U.CA X.D) → Q) (c : Q)
  {J : Type} (B : HeckeSystem X J) (Y : B.Classes)
  (σ : HeckeData.Symmetries F X.G)
  (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces M.S₀))
  (S : Finset (FinitePlace F))

/-- Expand each stable row on a matching test in its own parameter labels.
Only on the specified lifts require the product formula and the placewise
character identities. Tests for inactive data are zero. -/
def StableAt : Prop :=
  (∀ x : M.Γ, x + x = 0) ∧
  ∃ (data : Finset J) (R : EllipticOrbits.{m,n} (↥data) M.C M.Γ) (s₀ : M.Γ)
    (A : ∀ e : data, StableLabels.{n,k} (q ∘ (B.M e.val).T.transfer.val) c (R.Lift e)),
    B.active S ⊆ data ∧ (∀ e : data, B.iota e.val = R.weight e) ∧
    ∀ (l : X.Level S), l.val ∈ X.D.symmetric σ →
    ∀ (u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i))
      (v : ∀ p : FinitePlace F, X.D.localTests σ (.inr p)),
      SeparatedTest N (slicePlaces S) l.val (sliceFactors X σ S u v) →
    ∀ z : ∀ p ∈ S, SchwartzBruhat (PlaceGroupPoints F X.G (.inr p)),
      (∀ p hp, (z p hp).val = (v p).val) →
      ∀ e : data, ∃ y : (B.Y e.val).D.space,
        (e.val ∈ B.active S → (B.M e.val).Matches (includeLevel l) y) ∧
        (e.val ∉ B.active S → y = 0) ∧
        ∃ (coeff : (A e).Index →₀ ℂ) (sign : R.Lift e → ℂ)
          (value scalar : R.Lift e → Place F → ℂ),
          Y e.val y = coeff.mapDomain (A e).label ∧
          ∀ a : R.Lift e, let x := s₀ + R.element e a
            coeff ((A e).lift a).val = (R.parts e a : ℂ)⁻¹ *
              (sign a * ∏ i ∈ slicePlaces S, value a i) ∧
            sign a * (∏ i ∈ slicePlaces S, scalar a i) = M.ε x ∧
            ∀ i ∈ slicePlaces S, value a i = scalar a i *
              ∑ b : (M.P i).Occ, (M.P i).pairing b (M.loc i x) * (M.models.values N S u z i b)

end LocalPacket

/-- At an elliptic label the inducing rule rules out proper terms. Regroup
the stable coefficients and combine normalized local identities at that label. -/
def EllipticTransferStatement : Prop :=
  EllipticSupportStatement.{s} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {C : CuspidalData.{s}} {N : ℕ} {Z : HeckeStage F} (Φ : HeckeParameter Z K C N)
    (R : HeckeRanks F K C), R.Below N → Φ.Separates → Φ.Rigid →
    ∀ ψ : LinearParameters C N,
    ∀ {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
      (M : LocalPacket.{v,p,r,g,d,w} X) (D : HeckeDiscrete X) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
      {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
      [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
      {J : Type} (B : HeckeSystem X J) (Y : B.Classes) (σ : HeckeData.Symmetries F X.G)
      (measureData : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces M.S₀))
      {S : Finset (FinitePlace F)} (h : X.V ⊆ S), H.Inducing Φ R (D.level S h) q →
      (Elliptic C ψ.val.val ∨
        H.EmptyProper (D.level S h) ((D.level S h).fibre (q ∘ classOf) (Φ.t ψ) (Φ.c ψ))) →
      M.StableAt.{v,p,r,g,d,w,m,n,k} q (Φ.c ψ) B Y σ measureData S →
      M.EllipticAt.{v,p,r,g,d,w,m,n} D q (Φ.t ψ) (Φ.c ψ) H B Y σ measureData h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
