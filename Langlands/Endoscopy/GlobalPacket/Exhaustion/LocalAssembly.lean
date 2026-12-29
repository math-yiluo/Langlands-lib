import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAssembly

/-! # From local packet characters to the global discrete comparison -/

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
universe s v p r g d w m n
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

/-- A packet with local models and measure choices at the initial places.
Its copy type and sign are fixed before constructing any global action. -/
structure LocalPacket {F : Type} [Field F] [NumberField F] (X : HeckeStage F) where
  L : Place F → Type v
  [localGroup : ∀ v, AddCommGroup (L v)]
  Irr : Place F → Type p
  P : ∀ v, PairedPacket.{p,v,r} (Irr v) (L v)
  U : ∀ v, Set (P v).Occ
  Γ : Type g
  [globalGroup : AddCommGroup Γ]
  [finiteGroup : Fintype Γ]
  loc : ∀ v, Γ →+ L v
  ε : AddChar Γ ℂ
  C : Type d
  [copies : Fintype C]
  S₀ : Finset (FinitePlace F)
  models : LocalModels.{r,w} X S₀ U
  unique : ∀ p ∉ S₀, ∃! i, i ∈ U (.inr p)
  trivial : ∀ p ∉ S₀, ∀ i ∈ U (.inr p), (P (.inr p)).pairing i = 1
  measure : ∀ i, Measure (PlaceGroupPoints F X.G i)
  haar : ∀ i ∈ slicePlaces S₀, (measure i).IsHaarMeasure

attribute [instance] LocalPacket.localGroup LocalPacket.globalGroup
  LocalPacket.finiteGroup LocalPacket.copies

namespace LocalPacket
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {σ : HeckeData.Symmetries F X.G} (M : LocalPacket.{v,p,r,g,d,w} X)

abbrev Actions (σ : HeckeData.Symmetries F X.G) :=
  RestrictedOccurrences (P := M.P) M.U → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ)

def model (π : M.Actions σ) : OccurrenceModel.{v,p,r,g,d,w} X σ where
  L := M.L
  Irr := M.Irr
  P := M.P
  U := M.U
  Γ := M.Γ
  loc := M.loc
  ε := M.ε
  C := M.C
  π := π

/-- Record that the adelic actions realize these very local models. -/
def Realizes (π : M.Actions σ) : Prop :=
  ∃ (P : AdmissibleFactors.{r,w} X M.S₀ M.U) (T : SliceFamily X σ M.S₀),
    M.models.Completes P ∧ ∀ i : RestrictedOccurrences (P := M.P) M.U, P.Realizes i.val.occ T (π i)

variable (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {J : Type} (B : HeckeSystem X J) (Y : B.Classes)
  (σ : HeckeData.Symmetries F X.G)
  (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces M.S₀))
  {S : Finset (FinitePlace F)} (h : X.V ⊆ S)

/-- Elliptic transfer at a level. The stable components are evaluated on
lifts before summing over the outer orbits. -/
def EllipticAt : Prop :=
  let J₀ := D.level S h
  H.EmptyProper J₀ (J₀.fibre (q ∘ classOf) t c) ∧
  (∀ s : M.Γ, s + s = 0) ∧
  ∃ (data : Finset J) (R : EllipticOrbits.{m,n} (↥data) M.C M.Γ) (s₀ : M.Γ),
    B.active S ⊆ data ∧ (∀ e : data, B.iota e.val = R.weight e) ∧
    ∀ (l : X.Level S), l.val ∈ X.D.symmetric σ →
    ∀ (u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i))
      (v : ∀ p : FinitePlace F, X.D.localTests σ (.inr p)),
      SeparatedTest N (slicePlaces S) l.val (sliceFactors X σ S u v) →
    ∀ z : ∀ p ∈ S, SchwartzBruhat (PlaceGroupPoints F X.G (.inr p)),
      (∀ p hp, (z p hp).val = (v p).val) →
      ∃ y, B.Matching S l y ∧ (∀ e ∈ data, e ∉ B.active S → y e = 0) ∧
        ∀ e : data, (B.Y e.val).component (q ∘ (B.M e.val).T.transfer.val) (Y e.val) c (y e.val) =
          ∑ a : R.Lift e, (R.parts e a : ℂ)⁻¹ * (M.ε (s₀ + R.element e a) *
            ∏ i ∈ slicePlaces S, ∑ b : (M.P i).Occ,
              (M.P i).pairing b (M.loc i (s₀ + R.element e a)) * (M.models.values N S u z i b))

/-- A proper parameter has no ambient copies. Compare the actual regular
Weyl expansion and the stable expansion on symmetric level tests. -/
def ProperAt : Prop :=
  IsEmpty M.C ∧ Single ∧
  ∃ (W₀ : Type m) (_ : Group W₀) (P : Type n) (_ : Group P)
    (L₀ : MatrixLGroup W₀) (ψ : ParameterImage L₀ P) (p₀ : FinitePlace F)
    (R : ComponentForms ψ X.D σ p₀) (hs : FinitePlaceProductStatement)
    (ha : AdjointSignStatement.{m,n,0}) (hσ : SigmaStatement) (U : Fibres R) (k : ℝ),
    Descends R hs U ∧ OccurrenceModel.BalancedFactors R ∧
    ∀ l : X.Level S, l.val ∈ X.D.symmetric σ → ∃ y, B.Matching S l y ∧
      OccurrenceModel.ProperExpansions D q t c H B Y h R hs ha hσ U k l y

/-- Transfer for every admissible level above the initial finite set. -/
def Transfers : Prop :=
  ∀ N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces M.S₀),
    (∀ i ∈ slicePlaces M.S₀, N.localMeasure i = M.measure i) →
    ∀ (S : Finset (FinitePlace F)) (h : X.V ⊆ S), M.S₀ ⊆ S →
      M.EllipticAt.{v,p,r,g,d,w,m,n} D q t c H B Y σ N h ∨
      M.ProperAt.{v,p,r,g,d,w,m,n} D q t c H B Y σ h

end LocalPacket

/-- The construction of slices and restricted products, in addition to the
results for transfer and Hilbert space comparison. -/
structure LocalAssemblyTheorems : Prop where
  assembly : AssemblyTheorems.{s,v,p,r,g,d,w,m,n}
  onSlices : SliceAssemblyStatement.{s,v,p,r,g,d,w,m,n}
  models : AdelicModelsStatement.{v,p,r,w}
  smooth : SmoothFactorsStatement.{w}
  actions : SliceActionStatement.{r,w}
  hilbert : RestrictedHilbertStatement.{w}
  packet : PacketActionStatement.{w,0,0}
  uniform : UniformRangeStatement.{w,0}
  family : SliceFamilyStatement
  compact : CompactSlicesStatement
  norm : SliceL1Statement
  adelic : AdelicSlicesStatement
  tests : PlaceTestsStatement
  infinite : InfiniteSlicesStatement
  bounded : BoundedSlicesStatement
  level : LevelSlicesStatement
  finite : FiniteSlicesStatement
  product : FinitePlaceProductStatement
  restricted : RestrictedHeckeStatement

/-- Construct the integrated occurrence actions and the discrete comparison
from local representations and transfer at levels. -/
def LocalAssemblyStatement : Prop :=
  LocalAssemblyTheorems.{s,v,p,r,g,d,w,m,n} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {U : CuspidalData.{s}} {N : ℕ} (G : HeckeSimple F K U N)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D)
    {J : Type} (B : HeckeSystem G.X J) (Y : ℝ → B.Classes)
    (M : LinearParameters U N → LocalPacket.{v,p,r,g,d,w} G.X),
    AssemblyInputs G H I R B Y → HeckeData.Covers G.X.U.K → LocalInvolutions G.X.D G.σ G.X.U.K →
    (∀ i, G.X.D.CompactAt i) →
    (∀ ψ, let t := G.P.t ψ
          (M ψ).Transfers.{v,p,r,g,d,w,m,n} G.D G.T.transfer.val t (G.P.c ψ) H B (Y t) G.σ) →
    ∃ π : ∀ ψ, (M ψ).Actions G.σ,
      (∀ ψ, (M ψ).Realizes (π ψ)) ∧
      (∀ ψ, let t := G.P.t ψ
            ((M ψ).model (π ψ)).Matches G.D G.T.transfer.val t (G.P.c ψ) H (I t) B (Y t)) ∧
      Assembled G (fun ψ => (M ψ).model (π ψ))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
