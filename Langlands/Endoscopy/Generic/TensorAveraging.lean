import Langlands.Endoscopy.Generic.TensorComparison
import Langlands.Endoscopy.Generic.CoupledRows

/-! # Independent outer averages via transport on each factor -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p q k l d n

/-- All three transports have the same destination index. The two multipliers
on the endoscopic side multiply to the source multiplier. -/
def TripleTransport {G H K : Type h}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [MulAction G Y] [MulAction H Z] [MulAction K W] {Q : Type n}
    (A : Q → OrbitRow μ Y) (B : Q → OrbitRow ν Z) (D : Q → OrbitRow ρ W)
    (c : G ≃ₜ* G) (b : H ≃ₜ* H) (d : K ≃ₜ* K) (E : Y → Y) (J : Z → Z) (L : W → W) : Prop :=
  ∀ i, ∃ j z w, RowTransport (A i) (A j) c E (z*w) ∧
    RowTransport (B i) (B j) b J z ∧ RowTransport (D i) (D j) d L w

/-- Individual transports and product row normalization suffice for passage
from matching in connected coordinates to separately averaged matching. -/
def TensorAveragingStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P) (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀)
    (ψ : UnitaryAdditiveCharacter F)
    {O : Type m} {R : Type p} {R' : Type q} [Fintype O] [Fintype R] [Fintype R']
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
    (B' : GermModel.{h,j,z,q,d} ψ D.neg.μ D.neg.Q.characters R')
    (T : TensorExpansion D.tensor.adm D.tensor.irr B B')
    (E : A.Y ≃L[F] A.Y) (J : B.Y ≃L[F] B.Y) (J' : B'.Y ≃L[F] B'.Y)
    {Q : Type n} (Y : Q → OrbitRow X.μ A.Y) (Z : Q → OrbitRow D.pos.μ B.Y)
    (Z' : Q → OrbitRow D.neg.μ B'.Y)
    (W : Q → OrbitRow (D.pos.μ.prod D.neg.μ) T.model.Y) (t : ℕ → Fˣ) (Δ : O → ℂ),
    letI := t2Space_of_finiteDimensional F B.Y
    letI := t2Space_of_finiteDimensional F B'.Y
    let M := fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)
    A.OuterLift U.c E → B.OuterLift V.c J → B'.OuterLift N.c J' →
    (∀ i, (W i).value = Distribution.tensor (Z i).value (Z' i).value) →
    TripleTransport Y Z Z' U.c V.c (.refl _) E J id →
    TripleTransport Y Z Z' U.c (.refl _) N.c E id J' →
    A.TransfersTo T.model t M (LieMatches Y W) Δ →
    A.TransfersTo T.model t (averagedMatching D U V N) (LieMatches Y W) Δ

end Langlands.Endoscopy.Generic
