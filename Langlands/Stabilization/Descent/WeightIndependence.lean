import Langlands.Stabilization.Descent.StableGeometric
import Langlands.Stabilization.Local.Weighted.RootScaling
import Langlands.Stabilization.Local.Weighted.WeightedTransfer
import Langlands.Endoscopy.Weighted.FiniteExceptions

/-! # The system of root functions in MW VI.5.3 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme Local.Weighted Endoscopy.MW Endoscopy.Weighted.OrbitalGerm
open Endoscopy.SimultaneousTransfer

universe u

/-- Finite strata of the twisted torus with a fixed root system on each stratum.
The Weyl and Galois actions act on the strata and on the ambient root space. -/
structure RootStrata (F : Type) [Field F] where
  Ω : Type
  [finite : Fintype Ω]
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  roots : Ω → Finset E
  W : Type
  [weyl : Group W]
  [finiteW : Finite W]
  w : W →* Equiv.Perm Ω
  g : Gal(AlgebraicClosure F/F) →* Equiv.Perm Ω
  wRoot : W →* (E ≃ₗᵢ[ℝ] E)
  gRoot : Gal(AlgebraicClosure F/F) →* (E ≃ₗᵢ[ℝ] E)
  wMap : ∀ x t, Set.BijOn (wRoot x) (roots t) (roots (w x t))
  gMap : ∀ σ t, Set.BijOn (gRoot σ) (roots t) (roots (g σ t))

attribute [instance] RootStrata.finite RootStrata.normed RootStrata.inner
  RootStrata.weyl RootStrata.finiteW

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The system in VI.1.10 (1)–(3). Only values on the indicated roots matter. -/
structure RootStrata.Scale (R : RootStrata F) (V : Finset (Place F)) where
  B : R.Ω → R.E → ℚ
  admissible : ∀ t, AdmissibleB (R.roots t) (B t)
  weyl : ∀ x t, ∀ α ∈ R.roots t, B (R.w x t) (R.wRoot x α) = B t α
  galois : ∀ σ t, ∀ α ∈ R.roots t, B (R.g σ t) (R.gRoot σ α) = B t α
  unit : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    ∀ t, ∀ α ∈ R.roots t, Endoscopy.Weighted.IsScaleUnit v (B t α)

def RootStrata.unscaled (R : RootStrata F) (V : Finset (Place F)) : R.Scale V where
  B := fun _ _ => 1
  admissible := fun _ => ⟨fun _ _ => ⟨one_pos, rfl⟩, fun _ _ _ _ => rfl,
    fun _ _ => Or.inl fun _ _ _ => rfl⟩
  weyl := fun _ _ _ _ => rfl
  galois := fun _ _ _ _ => rfl
  unit := fun _ _ _ _ _ => ⟨1, by simp⟩

namespace System

variable (S : System.{u} F V)

/-- A proper Levi occurrence, with invariant and stable weighted forms in
fixed measure coordinates for each system of root functions. -/
structure WeightedPair (i : S.Inner) where
  ambient : S.Inner
  levi : LeviSpace (S.input ambient.val).X.twist
  proper : ¬ IsIso levi.m
  identify : (S.input i.val).X.group.G ≅ levi.M
  equivariant : (S.input i.val).X.twist.hom ≫ identify.hom = identify.hom ≫ levi.origin.actM.hom
  roots : RootStrata F
  I : roots.Scale V → Dist (S.input i.val).ordinary →ₗ[ℂ] Dist (S.input ambient.val).ordinary
  stable : roots.Scale V → Dist (S.input i.val).stable →ₗ[ℂ] Dist (S.input ambient.val).stable

/-- A collection of Levi occurrences with stable transfer-orbital subspaces
and orbital distributions indexed by rational points, including singular points. -/
structure WeightedFamily where
  K : S.Inner → Type u
  pair : ∀ i, K i → S.WeightedPair i
  allowed : ∀ i : S.Inner, Submodule ℂ (Dist (S.input i.val).ordinary)
  orbital : ∀ i : S.Inner, rationalPoints (S.input i.val).X.group.G → Dist (S.input i.val).ordinary

namespace WeightedFamily

variable {S} (X : S.WeightedFamily) {i : S.Inner}

abbrev top (k : X.K i) := S.input (X.pair i k).ambient.val
abbrev Scale (k : X.K i) := (X.pair i k).roots.Scale V

/-- One effective term of the smaller ambient expansion. -/
structure Step (k : X.K i) (l : S.Inner) where
  target : X.K l
  datum : (X.top k).X.Datum
  term : Term (X.top k) (X.top target) datum
  change : X.Scale k → X.Scale target

variable {X} {k : X.K i} {l : S.Inner}

def Step.row (e : X.Step k l) : WeightedTransfer (X.top k).ordinary (X.top k).X.base.W where
  dual := (X.top k).X.L
  cocycle := e.datum.cocycle
  datum := e.datum.datum
  target := (X.top e.target).stable
  rows := e.term.rows
  transfer := e.term.transfer
  isTransfer := (transferDescent _ _ e.term.rows e.term.hasMatches e.term.determines).exists.choose_spec

/-- Finite effective parameters, excluding the identity for the maximal Levi datum. -/
structure Series (X : S.WeightedFamily) {i : S.Inner} (k : X.K i) (l : S.Inner) where
  J : Type
  [finite : Fintype J]
  step : J → X.Step k l

attribute [instance] Series.finite

def Series.sum (Y : X.Series k l) (m : ℕ) (b : X.Scale k) :
    Dist (S.input l.val).stable →ₗ[ℂ] Dist (X.top k).ordinary :=
  endoscopicWeighted (fun j => (Y.step j).row) m
    (fun j => (X.pair l (Y.step j).target).stable ((Y.step j).change b))

variable (X)

/-- The VI.4.1 subtraction on the indicated stable distributions. -/
def StableRecursion : Prop :=
  ∀ (i : S.Inner) (k : X.K i), ∃ Y : X.Series k i,
    ∀ (b : X.Scale k) (d : Dist (S.input i.val).ordinary), d ∈ X.allowed i →
      (X.top k).stable.classOf.dualMap
          ((X.pair i k).stable b ((S.input i.val).lift.val.dualMap d)) =
        (X.pair i k).I b d - Y.sum 1 b ((S.input i.val).lift.val.dualMap d)

/-- The VI.4.8 comparison with the parameter sum of VI.4.5. -/
def TransferIdentity : Prop :=
  ∀ (i : S.Inner) (k : X.K i) (j : (S.family i.val).J),
    ∃ Y : X.Series k (S.child i.val j),
      ∀ (b : X.Scale k) (d : Dist (S.input (S.child i.val j).val).ordinary),
        d ∈ X.allowed (S.child i.val j) →
        let e := (S.family i.val).term j
        let δ := (S.input (S.child i.val j).val).lift.val.dualMap d
        (X.pair i k).I b (e.transfer.dualMap δ) =
          Y.sum (matrixCenterIndex ((S.family i.val).datum j).datum) b δ

/-- The rational orbital identity of VI.1.14. -/
def RationalIdentity : Prop :=
  ∀ (i : S.Inner) (k : X.K i) (b c : X.Scale k) (a : rationalPoints (S.input i.val).X.group.G),
    (X.pair i k).I b (X.orbital i a) = (X.pair i k).I c (X.orbital i a)

end WeightedFamily

/-- Independence in VI.5.3 under the rational identity, stable recursion,
weighted transfer and coefficient support assumptions. -/
def WeightIndependenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (X : S.WeightedFamily),
    (∀ i : S.Inner, ∀ d ∈ X.allowed i, (S.input i.val).IsStable d) →
    (∀ i : S.Inner, ∀ O, S.SA i O ∈ X.allowed i) →
    (∀ i : S.Inner, ∀ C, (S.input i.val).coeff C ∈ Submodule.span ℂ (Set.range (X.orbital i))) →
    X.RationalIdentity → X.StableRecursion → X.TransferIdentity →
    ∀ (i : S.Inner) (k : X.K i) (b c : X.Scale k) (O : (S.input i.val).Class),
      (X.pair i k).I b (S.SA i O) = (X.pair i k).I c (S.SA i O) ∧
      ∃ h : (S.input i.val).IsStable (S.SA i O),
        (X.pair i k).stable b ((S.input i.val).descend (S.SA i O) h) =
          (X.pair i k).stable c ((S.input i.val).descend (S.SA i O) h)

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
