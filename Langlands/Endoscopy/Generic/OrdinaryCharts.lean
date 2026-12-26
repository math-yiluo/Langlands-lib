import Langlands.Endoscopy.Generic.CartanDisintegration

/-! # Ordinary change of variables from the geometry of Cartan branches -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u o

/-- The inverse of a branch takes values in its domain, and both composites
are identities on their respective pieces. The parameter composite is part
of `CartanBranch`. -/
def CartanBranch.Inverts {X : Type u} {Ω : Type o} [MeasurableSpace X] [MeasurableSpace Ω]
    {dx : Measure X} {m : Measure Ω} (L : CartanBranch dx m) : Prop :=
  (∀ w ∈ L.domain, L.lift w ∈ L.region) ∧
    ∀ z ∈ L.region, L.param z ∈ L.domain ∧ L.lift (L.param z) = z

namespace WeylRows

/-- Each parameter labels one stable class. On the source a regular point
has one branch per related stable class. On the target the branches partition
the represented classes, which cover almost every point. -/
structure OrdinaryAtlas {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {D : OrdinaryData G H} {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {Q : Kernel H ψ}
    {C : Cartans G} {E : Cartans H} {Ω : Type o} [MeasurableSpace Ω] {m : Measure Ω}
    (p : Ω → OrdinaryRow K D) (A : Charts P C m) (B : Charts Q E m) : Prop where
  separates : ∀ v w, (p v).y ∈ LieKernel.stable H K (p w).y → v = w
  left : ∀ i j, (A.chart i j).Inverts
  right : ∀ i j, (B.chart i j).Inverts
  source : ∀ i j z, z ∈ (A.chart i j).region →
    D.image (p ((A.chart i j).param z)).y z.val ∧
    (A.chart i j).weight z = D.Δ (p ((A.chart i j).param z)).y z.val
  target : ∀ i j z, z ∈ (B.chart i j).region →
    z.val ∈ LieKernel.stable H K (p ((B.chart i j).param z)).y ∧ (B.chart i j).weight z = 1
  reverse : ∀ i (z : Cartan G (C.point i)), Regular G z.val → ∀ y, D.image y z.val →
    ∃! j, z ∈ (A.chart i j).region ∧ y ∈ LieKernel.stable H K (p ((A.chart i j).param z)).y
  unique : ∀ i (z : Cartan H (E.point i)) w, z.val ∈ LieKernel.stable H K (p w).y →
    ∃! j, z ∈ (B.chart i j).region
  full : ∀ i, ∀ᵐ z : Cartan H (E.point i) ∂Q.dZ (E.point i),
    ∃ w, z.val ∈ LieKernel.stable H K (p w).y

end WeylRows

/-- The geometric branch conditions, compact cutoffs and the two kernel
bounds give the ordinary integral identities for all reverse transversals. -/
def OrdinaryChartsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (C : Cartans G) (E : Cartans H)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (m : Measure Ω) (p : Ω → OrdinaryRow K D) (A : Charts P C m) (B : Charts Q E m),
    P.IsKernel → Q.IsKernel → CartanBound P C → CartanBound Q E →
    (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D) →
    (∀ y ∈ D.rows, ∀ x, D.image y x → Regular G x) →
    (∀ y ∈ D.rows, ∀ v ∈ LieKernel.stable H K y, Regular H v) →
    (∀ y ∈ D.rows, ∀ x, D.image y x → ∀ g : rationalPoints G, D.Δ y (g • x) = D.Δ y x) →
    (∀ y ∈ D.rows, ∀ x, D.image y x → ∀ v ∈ LieKernel.stable H K y, D.Δ v x = D.Δ y x) →
    Continuous (fun w => (p w).y) → OrdinaryAtlas p A B →
    ∀ V : ∀ x, Regular G x → Reverse K D x, Disintegration P Q C E V m p

end Langlands.Endoscopy.Generic
