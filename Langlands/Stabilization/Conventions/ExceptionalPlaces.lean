import Langlands.Stabilization.Conventions.Hyperspecial
import Langlands.Stabilization.Conventions.ResidueInflation
import Langlands.Stabilization.Conventions.PrimeBounds
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.GroupScheme.Rational.SplitTorusFiniteRank
import Langlands.GroupScheme.Rational.Characters

/-! # Ramification and admissible finite sets of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Conventions

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology Global Endoscopy Endoscopy.Weighted
open Endoscopy.Generic Endoscopy.Parameter Weil.Local.SepClosed

universe u

variable {k : Type u} [Field k] [NumberField k]

local instance finiteValuation (v : FinitePlace k) : ValuativeRel (FiniteCompletion k v) :=
  (CompletionPadic.topologicalData v).valuativeRel
local instance finiteLocal (v : FinitePlace k) : IsNonarchimedeanLocalField (FiniteCompletion k v) :=
  (CompletionPadic.topologicalData v).localField

variable (G : GroupScheme (Spec (CommRingCat.of k)))

/-- The group after scalar extension to the actual finite completion. -/
abbrev atFinite (v : FinitePlace k) := baseChanged k (FiniteCompletion k v) G

local instance finiteAffine [IsAffineHom G.X.hom] (v : FinitePlace k) :
    IsAffineHom (atFinite G v).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k (FiniteCompletion k v)))
  infer_instance

local instance finitePointTopology [IsAffineHom G.X.hom] (v : FinitePlace k) :
    TopologicalSpace (rationalPoints (atFinite G v)) :=
  letI := isAffine_of_isAffineHom (atFinite G v).X.hom
  rationalPointTopology (FiniteCompletion k v) (atFinite G v).X

/-- The absolute rank and Lie dimension used in the group bound. -/
def absoluteRank : ℕ := (splitRank (baseChanged k (AlgebraicClosure k) G)).toNat

def lieDimension [IsAffineHom G.X.hom] : ℕ := Module.finrank k (Additive (lieKernel G k))

/-- A central torus with the finite local components of the central character. -/
structure CentralData where
  Z : CommGroupScheme (Spec (CommRingCat.of k))
  torus : IsTorus Z.toGrp
  [affine : IsAffineHom Z.toGrp.X.hom]
  inclusion : Z.toGrp ⟶ G
  closed : IsClosedSubgroup inclusion
  central : IsCentral inclusion
  χ : ∀ v : FinitePlace k, rationalPoints (atFinite Z.toGrp v) →ₜ* ℂˣ

attribute [local instance] CentralData.affine

/-- The finite local twisting data needed at unramified group places, in a
rational chart with action `δ`. The residue L-group is used only at these places. -/
structure TwistingData where
  δ : G ≅ G
  L : ∀ (v : FinitePlace k), groupUnramified (atFinite G v) →
    MatrixLGroup (Field.absoluteGaloisGroup (localResidueField (FiniteCompletion k v)))
  a : ∀ (v : FinitePlace k) (h : groupUnramified (atFinite G v)),
    localWeilGroup (FiniteCompletion k v) (AlgebraicClosure (FiniteCompletion k v)) →
      ComplexGL (L v h).n
  cocycle : ∀ v h, Data.IsCocycle (residuePullback (weilResidue (FiniteCompletion k v))
    (L v h)) (a v h)

variable {G} (C : CentralData G) (D : TwistingData G)

/-- Unramifiedness of the central torus itself. -/
def CentralData.splitAt (v : FinitePlace k) : Prop :=
  IsSplitTorus (baseChanged (FiniteCompletion k v) (inertiaFixedField (FiniteCompletion k v))
    (atFinite C.Z.toGrp v))

/-- Triviality on compact subgroups of the local torus. -/
def CentralData.characterGood (v : FinitePlace k) : Prop :=
  ∀ K : Subgroup (rationalPoints (atFinite C.Z.toGrp v)),
    IsCompact (K : Set (rationalPoints (atFinite C.Z.toGrp v))) → ∀ z ∈ K, C.χ v z = 1

/-- Invert the character, keeping its central torus and inclusion. -/
def CentralData.inverse : CentralData G := { C with χ := fun v => (C.χ v)⁻¹ }

/-- The action of the chosen origin after base change. -/
def TwistingData.actionAt (v : FinitePlace k) : atFinite G v ≅ atFinite G v :=
  (GroupScheme.baseChange (baseMap k (FiniteCompletion k v))).mapIso D.δ

/-- Inflation from the residue Galois group, tested when the group is unramified. -/
def TwistingData.classGood (v : FinitePlace k) : Prop :=
  ∀ h : groupUnramified (atFinite G v), classUnramified (F := FiniteCompletion k v)
    (D.L v h) (D.a v h)

/-- Adjoin all infinite places to the failures of a finite-place test. -/
def exceptional (P : FinitePlace k → Prop) : Set (Place k) :=
  {w | Sum.elim (fun _ => True) (fun v => ¬ P v) w}

/-- Arthur's ramification set for the group and central data. -/
def arthurRam : Set (Place k) :=
  exceptional fun v => groupUnramified (atFinite G v) ∧ C.splitAt v ∧ C.characterGood v

variable [IsAffineHom G.X.hom]

/-- The extra conditions of MW VI.1.1 beyond group unramifiedness. -/
def TwistingData.extra (v : FinitePlace k) : Prop :=
  D.classGood v ∧ mwHyperspecial (D.actionAt v) ∧ mwLargePrime (absoluteRank G) (lieDimension G) v

/-- The base set of VI.1.1. -/
def mwRam : Set (Place k) :=
  exceptional fun v => groupUnramified (atFinite G v) ∧ D.extra v

/-- The enlargement in VI.1.15, with `G` the group of the extension. -/
def mwCentralRam : Set (Place k) := mwRam D ∪ exceptional C.characterGood

/-- The enlargement in VI.1.10 for the values of a system of functions. -/
def mwSystemRam (B : Finset ℚ) : Set (Place k) :=
  mwRam D ∪ exceptional (fun v => ∀ b ∈ B, IsScaleUnit v b)

/-- Finite sets allowed by a ramification set. -/
def allowed (R : Set (Place k)) : Set (Set (Place k)) := {V | V.Finite ∧ R ⊆ V}

/-- Arthur I, Corollary 8.2, with its additional finite set for the fundamental lemmas. -/
def arthurFundamentalSets (Vfund : Set (Place k)) : Set (Set (Place k)) :=
  allowed (arthurRam C ∪ Vfund)

/-- The simultaneous conditions, expressed independently at the omitted places. -/
def commonPlaces (Vfund : Set (Place k)) (B : Finset ℚ) (V : Set (Place k)) : Prop :=
  V.Finite ∧ Vfund ⊆ V ∧ (∀ w, Sum.inl w ∈ V) ∧
  ∀ v : FinitePlace k, Sum.inr v ∉ V →
    groupUnramified (atFinite G v) ∧ C.splitAt v ∧ C.characterGood v ∧ D.classGood v ∧
    mwHyperspecial (D.actionAt v) ∧ mwLargePrime (absoluteRank G) (lieDimension G) v ∧
    ∀ b ∈ B, IsScaleUnit v b

/-- Exact differences, admissibility and the ordinary specialization. -/
def ExceptionalPlacesStatement : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (C : CentralData G) (D : TwistingData G),
    (mwRam D \ arthurRam C = Sum.inr '' {v : FinitePlace k |
      groupUnramified (atFinite G v) ∧ C.splitAt v ∧ C.characterGood v ∧ ¬ D.extra v}) ∧
    (arthurRam C \ mwRam D = Sum.inr '' {v : FinitePlace k |
      groupUnramified (atFinite G v) ∧ D.extra v ∧ (¬ C.splitAt v ∨ ¬ C.characterGood v)}) ∧
    (arthurRam C \ mwCentralRam C D = Sum.inr '' {v : FinitePlace k |
      groupUnramified (atFinite G v) ∧ D.extra v ∧ C.characterGood v ∧ ¬ C.splitAt v}) ∧
    (mwCentralRam C D \ arthurRam C = mwRam D \ arthurRam C) ∧
    (arthurRam C.inverse = arthurRam C ∧ mwCentralRam C.inverse D = mwCentralRam C D) ∧
    (∀ (V : Set (Place k)), V ∈ allowed (arthurRam C) ↔ V.Finite ∧ (∀ w, Sum.inl w ∈ V) ∧
      ∀ v : FinitePlace k, Sum.inr v ∉ V →
        groupUnramified (atFinite G v) ∧ C.splitAt v ∧ C.characterGood v) ∧
    (∀ (V : Set (Place k)), V ∈ allowed (mwRam D) ↔ V.Finite ∧ (∀ w, Sum.inl w ∈ V) ∧
      ∀ v : FinitePlace k, Sum.inr v ∉ V → groupUnramified (atFinite G v) ∧ D.extra v) ∧
    (∀ (Vfund : Set (Place k)) (B : Finset ℚ) (V : Set (Place k)),
      (V ∈ arthurFundamentalSets C Vfund ∧ V ∈ allowed (mwSystemRam D B)) ↔
      commonPlaces C D Vfund B V) ∧
    (∀ (Vfund : Set (Place k)) (B : Finset ℚ),
      Vfund.Finite → (arthurRam C).Finite → (mwRam D).Finite → 0 ∉ B →
      IsLeast {V | commonPlaces C D Vfund B V}
        (Vfund ∪ arthurRam C ∪ mwSystemRam D B)) ∧
    (D.δ = Iso.refl G → (∀ v h, D.a v h = 1) →
      mwCentralRam C D = exceptional (fun v => groupUnramified (atFinite G v) ∧
        Nonempty (PinnedLevel (atFinite G v)) ∧
        mwLargePrime (absoluteRank G) (lieDimension G) v ∧ C.characterGood v))

end Langlands.Stabilization.Conventions
