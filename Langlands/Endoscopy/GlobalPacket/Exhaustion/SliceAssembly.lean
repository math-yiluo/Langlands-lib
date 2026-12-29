import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleInputs
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceTransfer

/-! # Assembling the discrete spectrum from local transfer on slices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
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
open Langlands.Endoscopy.Parameter.GlobalGL
universe s v p r g d w m n

-- The four comparison results use the maxima forced by the occurrence Hilbert sum.
set_option linter.checkUnivs false in
/-- The results used to pass from local transfer to the global comparison.
The spectral data and the local packet hypotheses are separate. -/
structure AssemblyTheorems : Prop where
  transfer : SliceTransferStatement.{0,0,0,v,p,r,g,d,w,m,n}
  matchesAt : SliceMatchesStatement.{0,0,0,v,p,r,g,d,w}
  assemble : GlobalAssemblyStatement.{s,0,0,0,0,v,p,r,g,d,w}
  products : SliceProductsStatement.{v,p,r,g,d,w}
  factors : SliceFactorsStatement
  operators : SliceOperatorsStatement.{r,w}
  action : LocalActionStatement.{w}
  range : LocalRangeStatement.{w}
  bounds : SliceBoundsStatement
  trace : SliceTraceStatement.{r}
  joint : JointMatchesStatement.{0,0,0,0,0,v,p,r,g,d,w}
  values : PacketValuesStatement.{v,p,r,g,d,w,0}
  pureFactors : PureFactorsStatement.{w}
  productTrace : ProductTraceStatement.{w}
  span : JointSpanStatement.{0,0,0,r}
  algebra : SymmetricAlgebraStatement.{r,w,0}
  levels : HeckeLevelsStatement
  kernels : HeckeKernelsStatement
  symmetric : SymmetricKernelsStatement
  tests : AdelicHeckeTestStatement
  partition : HeckePartitionStatement.{0}
  discrete : HeckeDiscreteStatement.{0}
  fixed : FixedRadiusStatement.{0,0,0}
  jointTrace : HeckeJointStatement.{0,0,0,0}
  ordinary : HeckeOrdinaryStatement.{0}
  split : HeckeSplitStatement.{0,0,0,0}
  packet : PacketComparisonStatement.{0,0,0,0,0,v,p,r,g,d,w}
  matching : TraceMatchStatement.{0,max d r w}
  equivalence : TraceEquivalenceStatement.{0,max d r w}
  sum : SumEquivalenceStatement.{0,max d r,w}
  hecke : HeckeEquivalenceStatement.{0,max d r,w,0}
  projection : PacketProjectionStatement.{0,v,p,r,g,d}
  exhaustion : HeckeExhaustionStatement.{s,0}
  multiplicity : HeckeMultiplicityStatement.{0}

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
  {U : CuspidalData.{s}} {N : ℕ} (G : HeckeSimple F K U N)
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D)
  {J : Type} (B : HeckeSystem G.X J) (Y : ℝ → B.Classes)
  (O : LinearParameters U N → OccurrenceModel.{v,p,r,g,d,w} G.X G.σ)

/-- Local models and their completions realize the specified actions. At each
slice there is either elliptic transfer or a proper expansion with no copies. -/
def SlicePresentations : Prop :=
  ∀ ψ, let M := O ψ
       let t := G.P.t ψ
       let c := G.P.c ψ
       ∃ (S₀ : Finset (FinitePlace F)) (L : LocalModels.{r,w} G.X S₀ M.U)
         (P : AdmissibleFactors.{r,w} G.X S₀ M.U)
         (haar : AdelicHaarFactors F G.X.G (sliceUnits G.X) (slicePlaces S₀))
         (T : SliceFamily G.X G.σ S₀),
         L.Completes P ∧ (∀ i : RestrictedOccurrences (P := M.P) M.U, P.Realizes i.val.occ T (M.π i)) ∧
         (∀ p ∉ S₀, ∃! i, i ∈ M.U (.inr p)) ∧
         (∀ p ∉ S₀, ∀ i ∈ M.U (.inr p), (M.P (.inr p)).pairing i = 1) ∧
         ∀ j, M.EllipticSlice.{0,0,0,v,p,r,g,d,w,m,n} G.D G.T.transfer.val t c H B (Y t) L haar T j ∨
           M.ProperSlice.{0,0,0,v,p,r,g,d,w,m,n} G.D G.T.transfer.val t c H B (Y t) T j

/-- The two trace expansions and the Hilbert sum, with the specified closed
fibres and equivariance for every locally symmetric test. -/
def Assembled : Prop :=
    G.Decomposition ∧
    (∀ ψ (f : G.X.D.symmetric G.σ),
      let a : G.X.D.space := ⟨f.val, f.property.1⟩
      let tr := operatorTrace (G.D.operator G.T.transfer.val (G.P.t ψ) (G.P.c ψ) a)
      HasSum (fun i => operatorTrace (((O ψ).rep i).act f)) tr ∧
      HasSum (fun b : G.selected ψ => (G.D.mult b.val : ℂ) * G.D.character b.val a) tr) ∧
    ∃ Ue : G.discrete ≃ₗᵢ[ℂ] lp (fun ψ => (O ψ).space) 2,
      (∀ ψ, Set.range (fun y : (O ψ).space => Ue.symm (lp.single 2 ψ y)) =
        (G.inside ψ : Set G.discrete)) ∧
      ∀ (f : G.X.D.symmetric G.σ) (x : G.discrete),
        let T := canonicalIntegratedAction F G.X.G G.D.reductive f.val
          (G.D.test ⟨f.val, f.property.1⟩)
        (summandCompression G.discrete T x).val = T x.val ∧
        ∀ ψ i, Ue (summandCompression G.discrete T x) ψ i =
          ((O ψ).rep i).act f (Ue x ψ i)

/-- Obtain matching on the same occurrence family used for the Hilbert sum. -/
def SliceAssemblyStatement : Prop :=
  AssemblyTheorems.{s,v,p,r,g,d,w,m,n} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {U : CuspidalData.{s}} {N : ℕ} (G : HeckeSimple F K U N)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D)
    {J : Type} (B : HeckeSystem G.X J) (Y : ℝ → B.Classes)
    (O : LinearParameters U N → OccurrenceModel.{v,p,r,g,d,w} G.X G.σ),
    AssemblyInputs G H I R B Y → HeckeData.Covers G.X.U.K → LocalInvolutions G.X.D G.σ G.X.U.K →
    SlicePresentations.{s,v,p,r,g,d,w,m,n} G H B Y O →
    (∀ ψ, let t := G.P.t ψ
          (O ψ).Matches G.D G.T.transfer.val t (G.P.c ψ) H (I t) B (Y t)) ∧ Assembled G O

end Langlands.Endoscopy.GlobalPacket.Exhaustion
