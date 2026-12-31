import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetInputs
import Langlands.Stabilization.Local.WeightedPadic.InducedSections
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist
import Langlands.Representation.Geometric.RepresentedParabolicCoinvariants
import Langlands.Representation.Geometric.ClosedSubgroupDefinitions
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Fixed double cosets for twisted Jacquet traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  (C : SourceLevi M L) (D : SourceLevi M N)

abbrev parabolic := pointImage C.L.incl

abbrev Cosets := DoubleCoset.Quotient (parabolic D : Set (rationalPoints M.G))
  (parabolic C : Set (rationalPoints M.G))

abbrev project (x : rationalPoints M.G) : Cosets C D :=
  DoubleCoset.mk (parabolic D) (parabolic C) x

/-- The map on representatives takes `x` to `z_D α(x) z_C⁻¹`. -/
def Fixed (i : Cosets C D) : Prop :=
  ∃ x, project C D x = i ∧
    project C D (D.L.z * rationalPoints.mapEquiv M.α x * C.L.z⁻¹) = i

/-- The conjugation identifying both the embedded Levi groups and their twisted cosets. -/
structure Transport (x : rationalPoints M.G) where
  e : L.G ≅ N.G
  f : rationalPoints L.G ≃ₜ* rationalPoints N.G
  points : ∀ m, f m = rationalPoints.map e.hom m
  a : rationalPoints N.G
  conjugates : ∀ m, x * C.L.chart.i m = D.L.chart.i (f m) * x
  origin : x * C.L.z = D.L.chart.i a * D.L.z * rationalPoints.mapEquiv M.α x

/-- Leading is a property of the double coset, independent of the representative. -/
def Leading (i : Cosets C D) : Prop :=
  ∃ x, project C D x = i ∧ Nonempty (Transport C D x)

variable (x : rationalPoints M.G) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
  (A : Module.End ℂ π)

/-- Inflation with the positive half modulus of the ordinary parabolic. -/
abbrev coefficient := inducingRepresentation (InducedSections.decomp D)
  (InducedSections.radicalClosed D) (SmoothRep.pullback (InducedSections.leviEquiv D).symm π)

abbrev stabilizer := Geometric.orbitStabilizer (parabolic D) (parabolic C) x⁻¹

abbrev fiber := (coefficient D π).comp
  (Geometric.stabilizerToInducing (parabolic D) (parabolic C) x⁻¹)

abbrev Sections := Induction.CompactFunctions (stabilizer C D x) (fiber C D x π)

abbrev action := Induction.compactInduced (stabilizer C D x) (fiber C D x π)

def value (v : Sections C D x π) (q : parabolic C) : π :=
  Induction.eval (stabilizer C D x) (fiber C D x π) v.val q

/-- The operator over the ambient twisted point `z_C`, evaluated on the orbit of `x`.
The variable `u` belongs to the inducing radical. -/
def AtOrigin (T : Module.End ℂ (Sections C D x π)) : Prop :=
  ∀ v q m (u : D.L.chart.U) q',
    x * q.val * C.L.z = D.L.chart.i m * u.val * D.L.z * rationalPoints.mapEquiv M.α (x * q'.val) →
    value C D x π (T v) q = ((M.D.ω (x * q'.val) : ℂ) * (D.L.chart.root m : ℂ)) •
      π.representation m (A (value C D x π v q'))

/-- The normalized trace on the actual radical coinvariants of the compact orbit model. -/
def OrbitTrace (t : Dist L) : Prop :=
  let U := parabolicRadicalPoints C.L.incl C.L.radical
  let R := action C D x π
  let q := Jacquet.mk R U
  ∃ (T : Module.End ℂ (Sections C D x π))
    (σ : Representation ℂ (rationalPoints L.G) (Jacquet.Coinvariants R U))
    (hσ : IsAdmissible σ) (B : Module.End ℂ (Jacquet.Coinvariants R U)),
    AtOrigin C D x π A T ∧
    (∀ m v, σ m (q v) = ((C.L.chart.root 1 : ℂ) / (C.L.chart.root m : ℂ)) •
      q (R (leviToParabolicPoints C.L.incl C.L.levi m) v)) ∧
    (∀ v, B (q v) = (C.L.chart.root 1 : ℂ)⁻¹ • q (T v)) ∧
    (∀ m w, σ (rationalPoints.mapEquiv L.α m) (B w) = (L.D.ω m : ℂ) • B (σ m w)) ∧
    t = BaseChange.twistedDistribution L.D.dg σ hσ B

/-- Transport of an admissible twisted trace through the two changes of coordinates. -/
def transported (E : Transport C D x) (hπ : π.IsAdmissible) : Dist L :=
  BaseChange.twistedDistribution L.D.dg (π.representation.comp E.f.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv _ E.f hπ)
    ((M.D.ω x : ℂ) • (π.representation E.a).comp A)

/-- Intertwining at the chosen origin of an inducing source. -/
def Intertwines : Prop := ∀ m v, π.representation (rationalPoints.mapEquiv N.α m) (A v) =
  (N.D.ω m : ℂ) • A (π.representation m v)

/-- Normalized induction with arbitrary admissible inducing data in one compact model. -/
def Model {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (rationalPoints M.G) V) (B : Module.End ℂ V) : Prop :=
  ∃ E : V ≃ₗ[ℂ] Induction.CompactFunctions (parabolic D) (coefficient D π),
    (∀ g v, E (ρ g v) = Induction.compactInduced _ (coefficient D π) g (E v)) ∧
    ∀ v y y', y = D.L.z * rationalPoints.mapEquiv M.α y' →
      Induction.eval _ (coefficient D π) (E (B v)).val y =
        ((M.D.ω y' : ℂ) * (D.L.chart.root 1 : ℂ)) •
          A (Induction.eval _ (coefficient D π) (E v).val y')

/-- Only fixed double cosets appear in the trace on normalized coinvariants. -/
def Expansion : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F},
    AdmissibleCharacter M → ∀ (C : SourceLevi M L) (D : SourceLevi M N)
    (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) (A : Module.End ℂ π),
    π.IsAdmissible → π.HasFiniteLength → Intertwines (N := N) π A →
    ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (rationalPoints M.G) V) (B : Module.End ℂ V),
      IsAdmissible ρ → Model D π A ρ B →
      ∀ [Fintype {i // Fixed C D i}] (z : {i // Fixed C D i} → rationalPoints M.G),
      (∀ i, project C D (z i) = i.val) →
      ∃ t : {i // Fixed C D i} → Dist L,
        IsJacquetTrace C ρ B (∑ i, t i) ∧ ∀ i, OrbitTrace C D (z i) π A (t i)

/-- Normalized coinvariants of a full intersection carry the transported twisted trace. -/
def FullOrbit : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F},
    AdmissibleCharacter M → ∀ (C : SourceLevi M L) (D : SourceLevi M N)
    (x : rationalPoints M.G) (E : Transport C D x)
    (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) (A : Module.End ℂ π)
    (hπ : π.IsAdmissible), Intertwines (N := N) π A →
    ∀ t, OrbitTrace C D x π A t → t = transported C D x π A E hπ

/-- The trace from any other fixed cell is zero or a single proper induction. -/
def ProperOrbit : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter L → AdmissibleCharacter N →
    ∀ (C : SourceLevi M L) (D : SourceLevi M N), Lie.dimension N.G ≤ Lie.dimension L.G →
    ∀ x, Fixed C D (project C D x) → ¬Leading C D (project C D x) →
    ∀ (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) (A : Module.End ℂ π),
    π.IsAdmissible → π.HasFiniteLength → Intertwines (N := N) π A →
    ∀ t, OrbitTrace C D x π A t → t = 0 ∨
      ∃ (H : SourceSpace F) (Q : SourceLevi L H),
        Lie.dimension H.G < Lie.dimension L.G ∧ AdmissibleCharacter H ∧
        ∃ d : Dist H, (∀ a g, d (Hecke.TestFunction.pullback
          (BaseChange.twistedConjugationHomeomorph (rationalPoints.map H.α.hom) a) g) =
            (H.D.ω a : ℂ) * d g) ∧ t = induce Q d

/-- Conjugation and change of parabolic for the normalized induction of twisted traces. -/
def ParabolicConjugation : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M L N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter L → AdmissibleCharacter N →
    ∀ (C : SourceLevi M L) (D : SourceLevi M N) (x : rationalPoints M.G)
    (E : Transport C D x) (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
    (A : Module.End ℂ π) (hπ : π.IsAdmissible), Intertwines (N := N) π A →
    induce C (transported C D x π A E hπ) =
      induce D (BaseChange.twistedDistribution N.D.dg π.representation hπ A)

/-- Separation of the orbit computations from the dimension and parameter arguments. -/
def Reduction : Prop :=
  Expansion.{u} → FullOrbit.{u} → ProperOrbit.{u} → ParabolicConjugation.{u} → Mackey.{u}

#check Model
#check Expansion
#check FullOrbit
#check ProperOrbit
#check ParabolicConjugation
#check Reduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
