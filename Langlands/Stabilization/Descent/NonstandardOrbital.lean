import Langlands.Stabilization.Geometric.KGroupCentre
import Langlands.Endoscopy.Nonstandard.TripleTransfer
import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Global.FiniteCompletionLocalField
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Normalized nonstandard Lie orbital integrals at a place -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open scoped CategoryTheory.MonObj ContDiff

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global Langlands.Stabilization.Geometric Endoscopy Endoscopy.Weighted Endoscopy.Nonstandard
open Endoscopy.SimultaneousTransfer GroupScheme QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

variable {F : Type} [Field F] [NumberField F]

abbrev LocalPin (v : Place F) := DiagramPinned (AtPlace F v) (AlgebraicClosure (AtPlace F v))

/-- Normalized absolute value, including the square at a complex place. -/
def modulus : (v : Place F) → AtPlace F v → ℝ
  | .inl w, x => (fun y : w.Completion => ‖y‖ ^ w.mult) x
  | .inr v, x =>
    letI := FiniteCompletion.valuativeRel v
    letI := FiniteCompletion.isNonarchimedeanLocalField v
    LocalField.residueNormalizedAbsoluteValue (FiniteCompletion F v) x

section Instances

variable {k : Type} [Field k] [TopologicalSpace k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

scoped instance lieTopology : TopologicalSpace (Additive (lieKernel G k)) := moduleTopology k _

scoped instance pointTopology : TopologicalSpace (rationalPoints G) :=
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rationalPointTopology k G.X

scoped instance pointMeasurable : MeasurableSpace (rationalPoints G) := borel _
scoped instance pointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
scoped instance lieMeasurable : MeasurableSpace (Additive (lieKernel G k)) := borel _

scoped instance pointTopGroup [IsTopologicalRing k] [LocallyOfFiniteType G.X.hom] :
    IsTopologicalGroup (rationalPoints G) :=
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rationalPoint_isTopologicalGroup k G

scoped instance (priority := high) quotientMeasurable {H : Type*} [Group H]
    [TopologicalSpace H] (U : Subgroup H) : MeasurableSpace (LeftQuotient U) := borel _

scoped instance quotientBorel {H : Type*} [Group H] [TopologicalSpace H] (U : Subgroup H) :
    BorelSpace (LeftQuotient U) := ⟨rfl⟩

end Instances

/-- At infinity smoothness is tested on real plots in linear coordinates. -/
def smooth : (v : Place F) → (A : LocalPin v) → Submodule ℂ (A.lie → ℂ)
  | .inl w, A =>
    { carrier := {f | ∀ (n : ℕ) (p : (Fin n → ℝ) → A.lie),
        (∀ l : A.lie →ₗ[AtPlace F (.inl w)] AtPlace F (.inl w),
          ContDiff ℝ ∞ (fun x => NumberField.InfinitePlace.Completion.extensionEmbedding w (l (p x)))) →
        ContDiff ℝ ∞ (fun x => f (p x))}
      zero_mem' := fun _ _ _ => contDiff_const
      add_mem' := fun hf hg n p h => (hf n p h).add (hg n p h)
      smul_mem' := fun _ _ hf n p h => contDiff_const.smul (hf n p h) }
  | .inr _, _ =>
    { carrier := {f | IsLocallyConstant f}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun hf hg => IsLocallyConstant.comp₂ hf hg (· + ·)
      smul_mem' := fun c _ hf => IsLocallyConstant.comp hf (c • ·) }

variable {v : Place F} {A B : LocalPin v}

def tests (A : LocalPin v) : Submodule ℂ (A.lie → ℂ) where
  carrier := {f | f ∈ smooth v A ∧ HasCompactSupport f}
  zero_mem' := ⟨Submodule.zero_mem _, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, hf.2.smul_left⟩

/-- Measures on the Lie centralizer, its group, and the orbit. -/
structure Orbit (dg : AmbientHaar A) (Y : A.lie) where
  dV : Measure (centralizerLie A Y)
  additive : dV.IsAddHaarMeasure
  dt : Measure (stabilizer (rationalPoints A.group) Y)
  haar : dt.IsHaarMeasure
  [right : dt.IsMulRightInvariant]
  exponential : ExponentialMeasures A Y dV dt
  dq : Measure (LeftQuotient (stabilizer (rationalPoints A.group) Y))
  quotient : IsCompatible (stabilizer (rationalPoints A.group) Y) dg.val dt dq

variable {dg : AmbientHaar A} {dh : AmbientHaar B} {Y : A.lie}

def Orbit.Converges (O : Orbit dg Y) : Prop :=
  ∀ f : tests A, Integrable (ActionOrbital.orbitFunction (rationalPoints A.group) Y f.val) O.dq

def Orbit.value (O : Orbit dg Y) (f : tests A) : ℂ :=
  Real.sqrt (modulus v (lieDiscriminant (AtPlace F v) Y)) *
    ActionOrbital.orbitalIntegral (rationalPoints A.group) Y O.dq f.val

structure Family (dg : AmbientHaar A) (X : ToralPoint A.datum (AlgebraicClosure (AtPlace F v))) where
  n : ℕ
  point : Fin n → A.lie
  reps : LieOrbitRepresentatives (rationalPoints A.group) (stableToralClass A.pin X) point
  orbit : ∀ i, Orbit dg (point i)

variable {X : ToralPoint A.datum (AlgebraicClosure (AtPlace F v))}

def Family.sum (D : Family dg X) (f : tests A) : ℂ := ∑ i, (D.orbit i).value f

/-- Every pair of rational orbits uses the pushforward of Lie measures
through the centralizer comparison of the given triple. -/
structure Row (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B) where
  X : ToralPoint A.datum (AlgebraicClosure (AtPlace F v))
  regular : ToralRegular X
  source : (stableToralClass A.pin X).Nonempty
  target : (stableToralClass B.pin (T.lieMap X)).Nonempty
  left : Family dg X
  right : Family dh (T.lieMap X)
  compatible : ∀ i j, ∃ e, T.IdentifiesCentralizers X (left.point i) (right.point j) e ∧
    (left.orbit i).dV.map e = (right.orbit j).dV

def Orbit.form (O : Orbit dg Y) (h : O.Converges) : tests A →ₗ[ℂ] ℂ where
  toFun := O.value
  map_add' := by
    intro f g
    unfold Orbit.value ActionOrbital.orbitalIntegral
    rw [← mul_add, ← integral_add (h f) (h g)]
    congr 2
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  map_smul' := by
    intro c f
    change O.value (c • f) = c * O.value f
    unfold Orbit.value ActionOrbital.orbitalIntegral
    rw [mul_left_comm c, ← integral_const_mul c]
    congr 2
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl

def Family.form (D : Family dg X) (h : ∀ i, (D.orbit i).Converges) : tests A →ₗ[ℂ] ℂ :=
  ∑ i, (D.orbit i).form (h i)

variable {T : Triple A B}

/-- Require a measured row for every corresponding regular pair, coverage
of both regular loci and convergence for all compatible measures. -/
structure Data (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B) : Prop where
  rows : ∀ X, ToralRegular X → (stableToralClass A.pin X).Nonempty →
    (stableToralClass B.pin (T.lieMap X)).Nonempty → ∃ r : Row T dg dh, r.X = X
  coversLeft : ∀ C : RegularStableClass A, ∃ r : Row T dg dh, C.val = stableToralClass A.pin r.X
  coversRight : ∀ C : RegularStableClass B, ∃ r : Row T dg dh,
    C.val = stableToralClass B.pin (T.lieMap r.X)
  first : ∀ (r : Row T dg dh) i, (r.left.orbit i).Converges
  second : ∀ (r : Row T dg dh) i, (r.right.orbit i).Converges

def Matches (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B)
    (f : tests A) (g : tests B) : Prop :=
  ∀ r : Row T dg dh, r.left.sum f = r.right.sum g

def BothWays (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B) : Prop :=
  (∀ f, ∃ g, Matches T dg dh f g) ∧ (∀ g, ∃ f, Matches T dg dh f g)

namespace Data

variable (D : Data T dg dh)

def left : Tests.{0,0} where
  Test := tests A
  haar := { Line := ℂ, coord := LinearEquiv.refl _ _ }
  Index := Row T dg dh
  orbital r := r.left.form (D.first r)

def right : Tests.{0,0} where
  Test := tests B
  haar := { Line := ℂ, coord := LinearEquiv.refl _ _ }
  Index := Row T dg dh
  orbital r := r.right.form (D.second r)

def Identifies (e : D.left.Q ≃ₗ[ℂ] D.right.Q) : Prop :=
  ∀ (f : tests A) (g : tests B),
    e (D.left.classOf f) = D.right.classOf g ↔ Matches T dg dh f g

end Data

/-- Quotient descent in VI.5.6 (4) and its dual evaluation criterion. -/
def NonstandardOrbitalStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A B : LocalPin v)
    (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B) (D : Data T dg dh),
    (BothWays T dg dh ↔ ∃! e, D.Identifies e) ∧
    ∀ e, D.Identifies e → ∀ (d : Module.Dual ℂ D.left.Q) (d' : Module.Dual ℂ D.right.Q),
      d'.comp e.toLinearMap = d ↔
        ∀ (f : tests A) (g : tests B), Matches T dg dh f g →
          d (D.left.classOf f) = d' (D.right.classOf g)

end Langlands.Stabilization.Descent.Nonstandard.Local
