import Langlands.Endoscopy.Generic.ProperOrdinary
import Langlands.Endoscopy.Generic.OrdinaryChartMatching

/-! # Induction using ordinary transfer data on the rational groups -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Tempered Parameter
open LieKernel LieTrace Tempered.KernelRows Hecke.TestFunction BaseChange TraceFormula Tempered.ChartRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe g i s v e h j t z d o p k l r b m n u v₀

set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 5000000

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] {w : WhittakerDatum F G}
    {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S] {C : P.Components S}

/-- Express both families of distributions in the original vector space. -/
def germIn {I : Type i} {O : Type o} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (a : Y ≃ₜ Z) (D : CharacterGerm.{i,0,o,k} I Z O) : CharacterGerm.{i,0,o,k} I Y O where
  K := D.K
  regular r := (D.regular r).comp (pullback a.symm).toLinearMap
  lower j := (D.lower j).comp (pullback a.symm).toLinearMap
  coeff := D.coeff
  lowerCoeff := D.lowerCoeff
  dim := D.dim
  lowerDim := D.lowerDim
  smaller := D.smaller

/-- Native Lie rows, normalized group fibers and changes of coordinates
at one proper endoscopic factorization. -/
inductive EndoscopicPacket.ChartInput [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (Q : SmoothPacket.{0,g,i,s,v,e} w C) {x : P.centralizer}
    (D : EndoscopicPacket.{g,h,j,t,z,d} w x) (du : Measure G) [du.IsHaarMeasure] : Prop where
  | mk (_ : NonarchimedeanGroup D.H) (_ : SigmaCompactSpace D.H)
    (_ : D.ν.Regular) (_ : D.ν.IsMulRightInvariant)
    (ψ : UnitaryAdditiveCharacter F) (O : Type o) (_ : Fintype O) (R : Type p) (_ : Fintype R)
    (w' : R → WhittakerDatum F D.H)
    (A : GermModel.{g,i,v,o,k} ψ du Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.ν D.packet.characters R)
    (_ : ContinuousSMul G A.Y) (_ : SMulCommClass G F A.Y)
    (_ : ContinuousSMul D.H B.Y) (_ : SMulCommClass D.H F B.Y)
    (a₀ : O) (E : WeilData ψ A.β B.β) (pair : O → ℂ)
    (m m' : ℕ) (f : A.Y → Fin m → F) (f' : B.Y → Fin m' → F)
    (K : Type) (_ : Field K) (_ : Algebra F K) (_ : IsAlgClosure F K)
    (M N H : GroupScheme (Spec (CommRingCat.of F)))
    (_ : IsAffineHom M.X.hom) (_ : IsAffineHom N.X.hom) (_ : IsAffineHom H.X.hom)
    (_ : LocallyOfFiniteType M.X.hom) (_ : LocallyOfFiniteType N.X.hom)
    (_ : LocallyOfFiniteType H.X.hom)
    (ctx : OrdinaryContext K M N H) (L : OrdinaryData M H)
    (U : Kernel M ψ) (V : Kernel N ψ) (W : Kernel H ψ)
    (a : Space M ≃L[F] A.Y) (b' : Space H ≃L[F] B.Y)
    (bG : rationalPoints M ≃ₜ* G) (bH : rationalPoints H ≃ₜ* D.H)
    (eG : OpenPartialHomeomorph (Space M) (rationalPoints M))
    (eH : OpenPartialHomeomorph (Space H) (rationalPoints H))
    (I : Type m) (T : TwistedTransferDatum.{0,m,n} (rationalPoints M) (MonoidHom.id _) I)
    (R' : TwistedTransferDatum.{0,m,u} (rationalPoints H) (MonoidHom.id _) I)
    (V₀ : Type v₀) (_ : TopologicalSpace V₀) (inv : I → V₀)
    (vG : rationalPoints M → V₀) (vH : rationalPoints H → V₀) (Ω : Set V₀)
    (regG : ∀ q j, Regular M ((ordinarySource K L).point q j))
    (regH : ∀ q j, Regular H ((ordinaryTarget K L).point q j))
    (rank : ℕ) (q₀ : OrdinaryRow K L) (c : Fˣ) (hc : ctx.Compatible U V W) :
    ctx.CarriesRoots → OrdinaryGeometry ctx L →
    OrdinaryComparison K L U W → OrdinaryComparison K (identityLieData K H) W W →
    KernelRows.Homogeneous L →
    (∀ y z, A.β (a y) (a z) = U.pairing.form y z) →
    (∀ y z, B.β (b' y) (b' z) = W.pairing.form y z) →
    U.dx.map a = A.dY.measure → W.dx.map b' = B.dY.measure →
    U.dg.val.map bG = du → W.dg.val.map bH = D.ν →
    (∀ g y, bG g • a y = a (g • y)) → (∀ g y, bH g • b' y = b' (g • y)) →
    (∀ y, a y ∈ A.e.source ↔ y ∈ eG.source) → (∀ y ∈ eG.source, A.e (a y) = bG (eG y)) →
    (∀ y, b' y ∈ B.e.source ↔ y ∈ eH.source) → (∀ y ∈ eH.source, B.e (b' y) = bH (eH y)) →
    (∀ y, Regular M y → orbitDim M y = A.D.dim) →
    (∀ y, Regular H y → orbitDim H y = B.D.dim) →
    Module.finrank F A.Y = A.D.dim + rank → Module.finrank F B.Y = B.D.dim + rank →
    A.OrbitFiber f → B.OrbitFiber f' →
    GermModel.Lattices.{g,i,v,o,k,r} A a₀ w.U w.χ →
    (∀ a, GermModel.Lattices.{h,j,z,p,l,b} B a (w' a).U (w' a).χ) →
    E.Kottwitz → pair a₀ = 1 →
    T.IsNormalized U.dg.val → R'.IsNormalized W.dg.val → ConjugacyChart eG → ConjugacyChart eH →
    ContinuousAt vG 1 → ContinuousAt vH 1 → vH 1 = vG 1 → Ω ∈ 𝓝 (vG 1) →
    (∀ idx j g, vG (g⁻¹ * T.rep idx j * g) = inv idx) →
    (∀ idx j h, vH (h⁻¹ * R'.rep idx j * h) = inv idx) →
    (∀ idx, inv idx ∈ Ω → ∃ q,
      Fiber T eG idx (rows U hc.1.converges (ordinarySource K L) regG q) ∧
      Fiber R' eH idx (rows W hc.2.2.1.converges (ordinaryTarget K L) regH q)) →
    (∀ f h, D.matching f h ↔ ∀ idx,
      ordinarySum T idx (pullback bG.toHomeomorph f) =
      ordinarySum R' idx (pullback bH.toHomeomorph h)) →
    Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (rows U hc.1.converges (ordinarySource K L) regG q₀).RegularSlices (germIn a.toHomeomorph A.D)
      c (fun r => normalizedNilpotentFactor E.Δw E.Δopp (pair r)) →
    (rows W hc.2.2.1.converges (ordinaryTarget K L) regH q₀).RegularSlices
      (germIn b'.toHomeomorph B.D) c (fun _ => 1) →
    EndoscopicPacket.ChartInput Q D du

/-- Proper induction with transfer on rational groups specified in local charts. -/
def ProperChartsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (du : Measure G) [du.IsHaarMeasure]
    [du.Regular] [du.IsMulRightInvariant]
    (w : WhittakerDatum F G) {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S]
    (C : P.Components S) (Q : SmoothPacket.{0,g,i,s,v,e} w C)
    (A : ProperPackets.{g,h,j,t,z,d} w P), P.L.Algebraic →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x,
      EndoscopicPacket.ChartInput.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b,m,n,u,v₀} Q D du) →
    1 < Fintype.card Q.I →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.ECR2 Q du) →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.LowerStrong) →
    SmoothConjecture w Q

end Langlands.Endoscopy.Generic
