import Langlands.Endoscopy.Classification.TransferSquares
import Langlands.Endoscopy.Classification.LateStableValues

/-! # From ordinary stabilization and individual stable terms to positive transfer averages -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet
universe u v w i g r o a d b m n k l j t e p q z s₀ c₁ c₂ α β
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace PacketTable.Globalization
variable (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- Fixed-field realization, stabilization before taking the class, ordinary
Levi sources and discrete spectrum data for the globalized blocks. -/
structure HeckeSetup where
  F : Type
  [field : Field F]
  [number : NumberField F]
  [alg : Algebra F Γ.E]
  fixed : ∀ z, Γ.c z = z ↔ z ∈ Set.range (algebraMap F Γ.E)
  place : Option Γ.V → FinitePlace F
  injective : Function.Injective place
  above : ∀ v, (Γ.jointPlace v).asIdeal.LiesOver (place v).asIdeal
  X : HeckeStage F
  [affine : IsAffineHom X.G.X.hom]
  [finiteType : LocallyOfFiniteType X.G.X.hom]
  localPoints : ∀ v, PlaceGroupPoints F X.G (.inr (place v)) ≃ₜ* (Γ.jointGroup v).identity.toSubgroup
  Y : Type l
  [group : Group Y]
  [meas : MeasurableSpace Y]
  tensor : IdentityTensor X Γ.jointGroup Y
  local_eq : ∀ z v, (tensor.coordinates z).1 v =
    (localPoints v (Langlands.Global.AdelicGroupPoints.atPlace F X.G (.inr (place v)) z)).val
  regular : ∀ v, (Γ.jointGroup v).haar.Regular
  right : ∀ v, (Γ.jointGroup v).haar.IsMulRightInvariant
  sigma : ∀ v, SigmaFinite (Γ.jointGroup v).haar
  A : CuspidalData.{d}
  Z : HeckeStage F
  P : HeckeParameter Z Γ.E A x.G.degree
  embed : Late.CuspidalEmbedding Γ.c A
  ranks : HeckeRanks F Γ.E A
  below : ranks.Below x.G.degree
  separates : P.Separates
  injectiveClass : Function.Injective P.c
  J : Type b
  system : HeckeSystem X J
  transfer : HeckeTransfer X.U X.D Z.U Z.D
  I : ℝ → X.D.space →ₗ[ℂ] ℂ
  levels : ℝ → X.U.LevelParts X.D
  stable : ℝ → system.Forms
  stabilizes : system.Stabilizes I levels stable
  V : Type α
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [fin : FiniteDimensional ℝ V]
  [measV : MeasurableSpace V]
  [borelV : BorelSpace V]
  [zeroDim : Subsingleton V]
  κ : Type β
  levi : HeckeLevi X V κ
  [finite : Fintype κ]
  [classes : ∀ s, Fintype (RegularClass (levi.family.levi s))]
  ordinary : levi.Ordinary
  discrete : HeckeDiscrete X
  norms : discrete.CommonNorms
  characters : ∀ S h, (discrete.level S h).Characters discrete.reductive
  full : ∀ S h, (discrete.level S h).Full discrete.reductive
  dim : ℕ
  smooth : SmoothOfRelativeDimension dim X.G.X.hom
  counted : CountedDiscreteSpectrum smooth
    (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} discrete.reductive)
  sources : ∀ S (h : X.V ⊆ S),
    let ψ := embed.parameter Γ.blocks Γ.degree
    let M := discrete.level S h
    levi.AtRadius M (P.t ψ) (I (P.t ψ)) ∧ levi.Sources P ranks M transfer.transfer.val (P.t ψ) (P.c ψ)

attribute [instance] HeckeSetup.field HeckeSetup.number HeckeSetup.alg HeckeSetup.affine
  HeckeSetup.finiteType HeckeSetup.group HeckeSetup.meas HeckeSetup.normed HeckeSetup.inner
  HeckeSetup.fin HeckeSetup.measV HeckeSetup.borelV HeckeSetup.zeroDim HeckeSetup.finite HeckeSetup.classes

end PacketTable.Globalization

namespace PacketTable.SimpleLifts.Assembly
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places} (A : SimpleLifts.Assembly places)

/-- Matched level, principal comparison and lower-rank product dictionaries
for one adelic test and its individual unshifted terms. -/
def StableTest (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) (C' : ℝ → M.system.Classes)
    (f : M.X.D.space) (T : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  let ψ := M.embed.parameter Γ.blocks Γ.degree
  let V := M.system.contribution M.P M.transfer.transfer.val C' ψ
  ∃ (S : Finset (FinitePlace M.F)) (u₀ : M.X.Level S) (y : M.system.Tests)
      (L : Late.StableLifts.{b,m,n} Γ.blocks x.G.kind M.system S),
      M.X.V ⊆ S ∧ includeLevel u₀ = f ∧ M.system.Matching S u₀ y ∧
      (∀ d ∈ L.data, d ∉ M.system.active S → y d = 0) ∧
      (Late.IsolatedSimple.{d,j} M.P ψ (V L.original.val (y L.original.val))
        (Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
          (h.epsilon (Late.arthur Γ.blocks x.G.kind).val * T 0)) ∨
        Late.Supplement.Defect.{u,v,w,i,g,r,o,j,t,k,e,p,q,z,s₀} places h
          (Y₀ := M.system.Y L.original.val) (V L.original.val) (y L.original.val) (T 0)) ∧
      (∀ a : L.data, a ≠ L.original → ∃ Q : Late.ProductFibre M.P M.ranks ψ,
        Nonempty (Q.Dictionary.{d,c₁,c₂,n} (L.orbits.parts a)
          (fun r => parityCharacter (Late.splitParity R (L.vector a r)))
          (fun r => T (L.orbits.element a r))) ∧ HasSum Q.term (V a.val (y a.val)))

/-- A common class expansion and trace, evaluated on every such test. -/
structure OrdinaryAverage (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) where
  C : ℝ → M.X.U.ClassParts M.X.D
  U' : ℝ → M.system.Levels
  C' : ℝ → M.system.Classes
  expansions : M.system.Expansions M.I M.levels M.stable C U' C'
  trace : let ψ := M.embed.parameter A.globalization.blocks A.globalization.degree
          let q₀ := M.transfer.transfer.val
          M.discrete.IsTrace q₀ (M.P.t ψ) (M.P.c ψ) (M.P.form q₀ C ψ)
  evaluates : ∀ f T,
    A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h C' f T →
    let Γ := A.globalization
    letI := Fintype.ofFinite Γ.Cmp
    let ψ := M.embed.parameter Γ.blocks Γ.degree
    let q₀ := M.transfer.transfer.val
    let avg := Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
      ∑ z : Γ.Cmp, h.epsilon z.val * T (Late.arthur Γ.blocks x.G.kind + z)
    M.P.form q₀ C ψ f = avg ∧
      HasSum (fun a : M.discrete.parts q₀ (M.P.t ψ) (M.P.c ψ) =>
        (M.discrete.mult a.val : ℂ) * M.discrete.character a.val f) avg

/-- The local transfers factor the terms for each tuple of squares. -/
def SquareTests (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) : Prop :=
  let Γ := A.globalization
  ∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
    ∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
    (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
    ∃ (c : ℝ) (T : Γ.Cmp → ℂ), 0 < c ∧ Γ.TransferProduct E U c f t₀ T ∧
      A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h C'
        (M.tensor.test (Γ.jointTest f t₀)) T

end PacketTable.SimpleLifts.Assembly

/-- Only smaller ranks enter through `HeckeRanks.Below`. The matching,
supplementary comparison and ordinary analytic data are explicit. -/
def StableHeckeSquaresStatement : Prop :=
  LateHeckeFibreStatement.{α,β,b,d} →
  LateStableValuesStatement.{u,v,w,i,g,r,o,d,b,m,n,j,t,k,e,p,q,z,s₀,c₁,c₂} →
  LateStableEvaluationStatement.{u,v,w,i,g,r,o,d,b,m,n} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : PacketTable.SimpleLifts.Assembly places),
    let Γ := A.globalization
    ∀ (M : Γ.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β}) (R : PairFactors Γ.blocks) (h : R.Signs),
      Late.OddPairs R →
      Nonempty (A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h) ∧
      ∀ (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a}),
        A.SquareTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M E U h →
        Γ.TransferSquares E U h

end Langlands.Endoscopy.Classification
