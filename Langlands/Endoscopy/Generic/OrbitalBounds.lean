import Langlands.Endoscopy.Generic.RowFourier
import Langlands.Endoscopy.LieTrace.OrbitalHowe
import Langlands.Representation.Hecke.TestFunction

/-! # Bounded orbital families and local tests in additive coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u i o y z t

/-- A continuous invariant on the target orbits induces the parameter topology.
Each parameter has at least one regular representative. -/
def OrbitalParameters {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {I : Type i} (B : OrbitalRows H I)
    {Ω : Type o} [TopologicalSpace Ω] (p : Ω → I) : Prop :=
  (∀ w, ∃ j, Regular H (B.point (p w) j)) ∧
  ∃ (T : Type t) (_ : TopologicalSpace T) (r : Ω → T) (c : Space H → T),
    Topology.IsInducing r ∧ ∀ w j (g : rationalPoints H),
      ContinuousAt c (g • B.point (p w) j) ∧ c (g • B.point (p w) j) = r w

/-- Cutoffs and Howe finiteness for individual target orbits give the row bounds.
The invariant and the constant-weight Weyl integral give localized tests. -/
def OrbitalBoundsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ) (E : Cartans H)
    {I : Type i} (X : OrbitalRows G I) (R : OrbitalRows H I)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] (m : Measure Ω) (p : Ω → I)
    {Y : Type y} [TopologicalSpace Y] {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z]
    (a : Space G ≃ₜ Y) (b : Space H ≃ₜ+ Z) (A : I → Distribution Y) (B : I → Distribution Z),
    Q.IsKernel → X.AdmitsCutoffs R →
    (∀ C : Set (Space H), BoundedOrbits H C → ∀ D : C → Distribution (Space H),
      (∀ x f, D x f = Q.J x.val f) → HoweFinite D) →
    OrbitalParameters.{u,i,o,t} R p →
    (∀ (c : ℂ) (f : SchwartzBruhat (Space H)) s, Q.WeylSum E (fun v => Q.J v f * c) s →
      s = ∫ w, c * R.values Q f (p w) ∂m) →
    (∀ i f, A i f = X.values P (Hecke.TestFunction.pullback a f) i) →
    (∀ i g, B i g = R.values Q (Hecke.TestFunction.pullback b.toHomeomorph g) i) →
    RowBounds A B ∧ RowPatches A B m p

end Langlands.Endoscopy.Generic
