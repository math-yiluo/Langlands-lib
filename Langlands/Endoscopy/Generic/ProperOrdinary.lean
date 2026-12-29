import Langlands.Endoscopy.Generic.OrdinaryTests
import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.ProperInduction

/-! # Ordinary geometric comparison in proper packet induction -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Tempered Parameter
open LieKernel LieTrace Tempered.KernelRows Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe g i s v e h j t z d o p k l r b

set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] {w : WhittakerDatum F G}
    {P : FiniteParameter F} {S : Type s} [Group S] [Fintype S] {C : P.Components S}

/-- The geometric inputs at one proper factorization. The Lie datum
governs the rows at all scales in the two character expansions. -/
inductive EndoscopicPacket.OrdinaryInput [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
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
    (X : OrdinaryRow K L → OrbitRow du A.Y) (Y : OrdinaryRow K L → OrbitRow D.ν B.Y)
    (rank : ℕ) (q₀ : OrdinaryRow K L) (c : Fˣ) :
    ctx.CarriesRoots → OrdinaryGeometry ctx L → ctx.Compatible U V W →
    OrdinaryComparison K L U W → OrdinaryComparison K (identityLieData K H) W W →
    KernelRows.Homogeneous L →
    (∀ y z, A.β (a y) (a z) = U.pairing.form y z) →
    (∀ y z, B.β (b' y) (b' z) = W.pairing.form y z) →
    U.dx.map a = A.dY.measure → W.dx.map b' = B.dY.measure →
    (∀ q φ, (X q).value φ = (ordinarySource K L).values U (pullback a.toHomeomorph φ) q) →
    (∀ q φ, (Y q).value φ = (ordinaryTarget K L).values W (pullback b'.toHomeomorph φ) q) →
    (∀ y, Regular M y → orbitDim M y = A.D.dim) →
    (∀ y, Regular H y → orbitDim H y = B.D.dim) →
    Module.finrank F A.Y = A.D.dim + rank → Module.finrank F B.Y = B.D.dim + rank →
    A.OrbitFiber f → B.OrbitFiber f' →
    GermModel.Lattices.{g,i,v,o,k,r} A a₀ w.U w.χ →
    (∀ a, GermModel.Lattices.{h,j,z,p,l,b} B a (w' a).U (w' a).χ) →
    E.Kottwitz → pair a₀ = 1 →
    OrbitalNeighborhoods X Y F A.e B.e A.D.dim B.D.dim D.matching →
    Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (X q₀).RegularSlices A.D c (fun a => normalizedNilpotentFactor E.Δw E.Δopp (pair a)) →
    (Y q₀).RegularSlices B.D c (fun _ => 1) →
    EndoscopicPacket.OrdinaryInput Q D du

/-- The nonarchimedean packet implication with ordinary comparison,
orbital estimates and local geometric data on proper factorizations. -/
def ProperOrdinaryStatement : Prop :=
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
      EndoscopicPacket.OrdinaryInput.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b} Q D du) →
    1 < Fintype.card Q.I →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.ECR2 Q du) →
    (∀ x : P.centralizer, P.Proper x → ∀ D ∈ A.packets x, D.LowerStrong) →
    SmoothConjecture w Q

end Langlands.Endoscopy.Generic
