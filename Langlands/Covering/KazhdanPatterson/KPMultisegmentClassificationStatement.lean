import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # The socle and cosocle classifications for Kazhdan–Patterson covers -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

/-- At fixed total degree, the two ordered products and their distinguished
constituents give the classifications of Theorem 7.5 for the specified family. -/
def KPMultisegmentClassificationAtRank
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ) : Prop :=
  let G := fun s : ℕ => (K s).pointwiseMul (determinantTwist H c)
  let Order := KPMultisegmentOrdering.{u, u} hn hA K H c D ε r
  let Rep := KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε
  let Character := Subgroup.center (G r).Extension →* ℂˣ
  let Isomorphic (X Y : Rep) : Prop :=
    letI := (D r).topology; Nonempty (X ≅ Y)
  let WeaklyEquivalent (X Y : Rep) : Prop :=
    letI := (D r).topology
    IsKPWeaklyEquivalent (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) n hn ε X Y
  let Irreducible (X : Rep) : Prop :=
    letI := (D r).topology; X.obj.IsIrreducible
  let HasCharacter (X : Rep) (ω : Character) : Prop :=
    letI := (D r).topology
    HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω
  let Classifies (Realizes : Order → Character → Rep → Prop) : Prop :=
    (∀ (d d' : Order) (ω ω' : Character) (X X' : Rep),
      Realizes d ω X → Realizes d' ω' X' →
      let h := d.multisegment.IsWeaklyEquivalent d'.multisegment
      (Isomorphic X X' ↔ h ∧ ω = ω') ∧ (WeaklyEquivalent X X' ↔ h)) ∧
    (∀ (X : Rep) (ω : Character), Irreducible X → HasCharacter X ω →
      ∃ d : Order, d.IsCompatible ω ∧ Realizes d ω X)
  -- Every multisegment has compatible characters, and compatibility depends
  -- only on its weak equivalence class.
  (∀ d : Order, ∃ ω : Character, d.IsCompatible ω) ∧
  (∀ (d d' : Order) (ω : Character), d.multisegment.IsWeaklyEquivalent d'.multisegment →
    (d.IsCompatible ω ↔ d'.IsCompatible ω)) ∧
  -- The products exist and are independent of the permitted enumeration.
  (∀ (d : Order) (ω : Character), d.IsPrecedenceOrdered → d.IsCompatible ω →
    (∃ P : Rep, d.IsSocleProduct ω P) ∧ (∃ Q : Rep, d.IsCosocleProduct ω Q)) ∧
  (∀ (d d' : Order) (ω : Character), d.IsPrecedenceOrdered → d'.IsPrecedenceOrdered →
    d.multisegment.SameSegments d'.multisegment →
    (∀ P P' : Rep, d.IsSocleProduct ω P → d'.IsSocleProduct ω P' → Isomorphic P P') ∧
    (∀ Q Q' : Rep, d.IsCosocleProduct ω Q → d'.IsCosocleProduct ω Q' → Isomorphic Q Q')) ∧
  -- The distinguished constituents exist for every realization of the products.
  (∀ (d : Order) (ω : Character), d.IsPrecedenceOrdered →
    (∀ P : Rep, d.IsSocleProduct ω P →
      letI := (D r).topology
      ∃ Z : Rep, IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
        HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧ HasCharacter Z ω) ∧
    (∀ Q : Rep, d.IsCosocleProduct ω Q →
      letI := (D r).topology
      ∃ L : Rep, IsIrreducibleHead Q.obj.representation L.obj.representation ∧
        HasJordanHolderMultiplicity Q.obj.obj L.obj.obj 1 ∧ HasCharacter L ω)) ∧
  (∀ X : Rep, Irreducible X → ∃ ω : Character, HasCharacter X ω) ∧
  Classifies (fun d => d.IsZelevinskySocle) ∧ Classifies (fun d => d.IsLanglandsHead)

/-- The classification assertions of Kaplan, Lapid and Zou, Theorem 7.5, for the
Kazhdan–Patterson family. Every multisegment admits a nonpreceding enumeration.
For each compatible character, the ordered products exist, are independent of
the permitted enumeration, and have an irreducible socle or cosocle of multiplicity
one, respectively. These constituents exhaust the genuine irreducibles and are
classified by weak equivalence of multisegments and equality of characters.
Passing to weak equivalence of representations removes the character from the
classification. -/
def KPMultisegmentClassificationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let Ordering := KPMultisegmentOrdering.{u, u} hn hA K H c D ε
    (∀ m : KPMultisegment.{u, u} hn hA K H c D ε,
      ∃ d : Ordering m.degree, d.multisegment = m ∧ d.IsPrecedenceOrdered) ∧
    ∀ r : ℕ, KPMultisegmentClassificationAtRank hn hA K H c D ε r

end Langlands.KazhdanPatterson
