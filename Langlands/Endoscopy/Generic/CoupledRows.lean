import Langlands.Endoscopy.Generic.TableComparison
import Langlands.Endoscopy.Generic.PrincipalAdjoint
import Langlands.Endoscopy.Generic.OrbitSymmetry

/-! # Outer actions on the two sides of an endoscopic transfer -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR MulAction Filter ClassicalPacket
universe u v w i g r o j b h z e a m p k l n q s

/-- The linear action realizes the automorphism on the chart, is isometric
and fixes each regular class used in the character expansion. -/
def GermModel.OuterLift {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G) (E : A.Y ≃L[F] A.Y) : Prop :=
  Function.Involutive E ∧
  (∀ᶠ x in 𝓝 (1 : G), E.symm (A.e.symm x) = A.e.symm (c.symm x)) ∧
  (∀ x y, A.β (E x) (E y) = A.β x y) ∧
  (∀ (g : G) x, E (g • x) = c g • E x) ∧ ∀ r, E (A.x r) ∈ orbit G (A.x r)

/-- Under an action, the terms of one Lie row correspond to those of
another, with a common factor on the weights. -/
def RowTransport {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (A B : OrbitRow μ Y) (c : G ≃ₜ* G) (E : Y → Y) (z : ℂ) : Prop :=
  ∃ σ : Fin A.count ≃ Fin B.count, ∀ i,
    (A.term i).weight = z * (B.term (σ i)).weight ∧
    ∃ h : G, E (A.term i).x = h⁻¹ • (B.term (σ i)).x ∧
      OrbitTransport (A.term i) (B.term (σ i)) c h

/-- The two transports refer to the same equation with the same scalar. -/
def CoupledRows {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y Z : Type} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction H Z]
    {Q : Type s} (A : Q → OrbitRow μ Y) (B : Q → OrbitRow ν Z)
    (c : G ≃ₜ* G) (d : H ≃ₜ* H) (E : Y → Y) (E' : Z → Z) : Prop :=
  ∀ i, ∃ j z, RowTransport (A i) (A j) c E z ∧ RowTransport (B i) (B j) d E' z

/-- Start with matching in the connected coordinates before averaging.
Paired row actions suffice to average the two factors independently. -/
def CoupledRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P) (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀)
    [NonarchimedeanGroup X.G] [NonarchimedeanGroup (D.pos.G × D.neg.G)]
    (ψ : UnitaryAdditiveCharacter F) (O : Type m) [Fintype O] (R : Type p) [Fintype R]
    (plus : R → WhittakerDatum F D.pos.G) (minus : R → WhittakerDatum F D.neg.G),
    let M := fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)
    ∀ (J : GermComparison.{h,h,j,j,z,z,m,p,k,l,n,q} ψ X.μ (D.pos.μ.prod D.neg.μ)
        X.Q.characters (D.tensor.characters D.pos D.neg) M w'.U w'.χ O
        (fun r => (plus r).U.prod (minus r).U)
        (fun r => prodCharacter (plus r).χ (minus r).χ))
      (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
      (B : GermModel.{h,j,z,p,l} ψ (D.pos.μ.prod D.neg.μ) (D.tensor.characters D.pos D.neg) R)
      [ContinuousSMul X.G A.Y] [ContinuousSMul (D.pos.G × D.neg.G) B.Y]
      {Q : Type s} (Y : Q → OrbitRow X.μ A.Y) (Z : Q → OrbitRow (D.pos.μ.prod D.neg.μ) B.Y)
      (E : A.Y ≃L[F] A.Y) (E₁ E₂ : B.Y ≃L[F] B.Y),
      let c₁ := productAut V.c (.refl _)
      let c₂ := productAut (.refl _) N.c
      J.A = A → J.B = B → HEq J.L (LieMatches Y Z) →
      (∀ a, InvariantOrbital X.G (A.x a) (A.D.regular a)) →
      (∀ a, InvariantOrbital (D.pos.G × D.neg.G) (B.x a) (B.D.regular a)) →
      A.OuterLift U.c E → B.OuterLift c₁ E₁ → B.OuterLift c₂ E₂ →
      CoupledRows Y Z U.c c₁ E E₁ → CoupledRows Y Z U.c c₂ E E₂ →
      Nonempty (SplitGerms.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q} X w' D U V N)

end Langlands.Endoscopy.Generic
