import Langlands.Endoscopy.CoTempered.ReflectionChambers
import Langlands.Endoscopy.CoTempered.ReflectionSpecialization
import Langlands.Endoscopy.CoTempered.LiteralInverse
import Langlands.Endoscopy.CoTempered.ReflectionAdjoint

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Filter _root_.Topology MeasureTheory MaximalReflection
open ReflectionAdjoint LiteralInverse Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g v x y i j

namespace LiteralInverse
section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K) (w : Lift A.D A.D)

set_option maxHeartbeats 1400000 in
/-- Point realization in direction `σ` and the continued Arthur entry on
open subsets arbitrarily far in that direction. -/
def OnChamber [MeasurableSpace w.domain]
    [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
    (ρ : Measure w.domain) (σ mA κ : ℂ → ℂ) (B : ∀ s, SameLeviFamily A.D.M (A.family s)) : Prop :=
  let ν := sameMeasure w ρ
  IsClosed (A.D.M : Set G) ∧ ReflectionMeasure A.D w ν ∧
  PointPresentation.{g,v,i,j} { A with χ := fun s => A.χ (σ s) } w ν ∧
  ∀ c : ℝ, Entry A w ν {s | c < (σ s).re} mA κ B

/-- The two product laws, diagonal identities and conjugations used by inversion. -/
def ArthurRelations (B : ∀ s, SameLeviFamily A.D.M (A.family s))
    (B' : ∀ s, SameLeviFamily A.D.M (w.act (A.family s)))
    (B'' : ∀ s, SameLeviFamily A.D.M ((back w).act (w.act (A.family s)))) : Prop :=
  let d := (unitLift A.D).pullback
  ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (B s w.pullback d).comp (B s A.D.toLevi w.pullback) = B s A.D.toLevi d ∧
    (∀ f : A.D.sections (A.family s), B s A.D.toLevi A.D.toLevi f = f) ∧
    (B' s (back w).pullback d).comp (B' s A.D.toLevi (back w).pullback) = B' s A.D.toLevi d ∧
    (∀ f : A.D.sections (w.act (A.family s)), B' s A.D.toLevi A.D.toLevi f = f) ∧
    SameLeviFamily.Conjugates w (B s) (B' s) ∧ SameLeviFamily.Conjugates (back w) (B' s) (B'' s)

set_option maxHeartbeats 1400000 in
/-- A meromorphically normalized integral with cleared compact coefficients
and holomorphic compact charts at zero. -/
def RegularIntegral [MeasurableSpace w.domain] (ρ : Measure w.domain) (m : ℂ → ℂ) (U : Set ℂ)
    (S : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s)))) : Prop :=
  A.ClearedValues (A.translate w) S ∧
  Normalized K.toSubgroup w A.family ρ (fun s => (m s)⁻¹) S Set.univ U ∧
  Charts.Holomorphic A.induced (A.translate w).induced (A.chart 0) ((A.translate w).chart 0) S

end
end LiteralInverse

set_option maxHeartbeats 5000000 in
/-- Regularity of the two graded maximal operators from the actual point
presentations, same-Levi relations, and the unitary inducing tensor. -/
def MaximalRegularityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K)
    (w : Lift A.D A.D) [MeasurableSpace A.D.M] [BorelSpace A.D.M]
    [MeasurableSpace A.D.N] [BorelSpace A.D.N]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [mb : MeasurableSpace (reverseDomain w)] [BorelSpace (reverseDomain w)]
    [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
    [BorelSpace (WeylQuotient A.D.N w.pullback.N 1)]
    [mr : MeasurableSpace (WeylQuotient A.D.N (back w).pullback.N 1)]
    [BorelSpace (WeylQuotient A.D.N (back w).pullback.N 1)]
    (ν : Measure G) [ν.IsHaarMeasure] (dm : Measure A.D.M) [dm.IsHaarMeasure] [SFinite dm]
    (dn : Measure A.D.N) [dn.IsHaarMeasure] (ρ : Measure w.domain) (ρ' : Measure (reverseDomain w))
    (a : A.D.M → ℝ) (β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ)
    (N : ℕ) (L : LeviTensor.{u,g,v,x,y} N (A.family 0) β)
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
    (blocks : LeviParabolic A.D.M → LeviParabolic A.D.M → ArthurBlock F)
    (fields : G → InversionFields ψ)
    (B : ∀ s, SameLeviFamily A.D.M (A.family s))
    (B' : ∀ s, SameLeviFamily A.D.M (w.act (A.family s)))
    (B'' : ∀ s, SameLeviFamily A.D.M ((back w).act (w.act (A.family s)))),
    let C := blocks A.D.toLevi w.pullback
    let C' := blocks w.pullback A.D.toLevi
    let I := fields w.rep
    let I' := fields w.rep⁻¹
    let ζ := reverseCorrection μ C C' I I'
    Geometry K.toSubgroup w dm dn ρ ρ' →
    IsLine A.family a → Continuous a → (∀ m n, a (m * n) = a m + a n) →
    IsInner β → L.UnitaryGL → L.UnitaryBelow →
    IsAdmissible (A.D.ind (A.family 0)) → IsAdmissible (A.D.ind (w.act (A.family 0))) →
    C.Opposite μ C' → ‖C.left μ I 0‖ = 1 →
    OnChamber.{g,v,i,j} A w ρ id (arthurSameLevi μ C.X C.Y C.T) (C.left μ I) B →
    @OnChamber.{g,v,i,j} G _ _ _ _ K (A.translate w) (back w) mb mr ρ' (fun s => -s)
      (fun s => arthurSameLevi μ C'.X C'.Y C'.T (-s)) (fun s => (ζ : ℂ) * C'.left μ I' (-s)) B' →
    ArthurRelations A w B B' B'' →
    ∃ c : ℝ, 0 < c ∧
      ∃ (S : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))
        (V : ∀ s, (A.D.ind (w.act (A.family s))).IntertwiningMap
          (A.D.ind ((back w).act (w.act (A.family s))))),
        RegularIntegral A w ρ (C.multiplier μ I) {s | c < s.re} S ∧
        @RegularIntegral G _ _ _ _ K (A.translate w) (back w) mb ρ'
          (fun s => (ζ : ℂ) * C'.multiplier μ I' (-s)) {s | c < (-s).re} V ∧
        SpecializedPair S (returnOperator (forthBack w) rfl A.family V) K.toSubgroup ν β

end Langlands.Endoscopy.CoTempered.MainDiagram
