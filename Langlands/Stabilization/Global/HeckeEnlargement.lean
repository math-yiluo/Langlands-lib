import Langlands.Stabilization.Global.HeckeJointCharacters

/-! # Enlarging the excluded places in a discrete Hecke system -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global

universe r
variable {F : Type} [Field F] [NumberField F] {S T : Finset (FinitePlace F)}

/-- Keep the test space, the local level factors and the stable evaluations,
and start the system at `T`. -/
abbrev HeckeStage.enlarge (X : HeckeStage F) (i : X.V ⊆ T) : HeckeStage F :=
  { X with V := T, good := X.good.trans i }

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

/-- On a remaining level every spectral datum is unchanged. -/
def HeckeJoint.enlarge (J : HeckeJoint X S) (i : X.V ⊆ T) (j : T ⊆ S) :
    HeckeJoint (X.enlarge i) S where
  good := j
  twist := J.twist
  theta := J.theta
  compact := J.compact
  norms := J.norms
  K := J.K
  level := J.level
  pairs := J.pairs
  family := J.family
  satake := J.satake

namespace HeckeDiscrete

variable (D : HeckeDiscrete X)

/-- Restriction to the levels containing `T`. -/
def enlarge (i : X.V ⊆ T) : HeckeDiscrete (X.enlarge i) where
  reductive := D.reductive
  central := D.central
  ordinary := D.ordinary
  level U j := (D.level U (i.trans j)).enlarge i j
  omega U j := D.omega U (i.trans j)
  test := D.test

theorem commonNorms_enlarge (i : X.V ⊆ T) (h : D.CommonNorms) :
    (D.enlarge i).CommonNorms :=
  fun _ j _ k => h _ (i.trans j) _ (i.trans k)

theorem full_enlarge (i : X.V ⊆ T) (h : ∀ U j, (D.level U j).Full D.reductive) :
    ∀ U j, ((D.enlarge i).level U j).Full (D.enlarge i).reductive :=
  fun U j => h U (i.trans j)

theorem characters_enlarge (i : X.V ⊆ T) (h : D.exceptionalPlaces ⊆ T) :
    ∀ U j, ((D.enlarge i).level U j).Characters (D.enlarge i).reductive :=
  fun _ j => D.characters (h.trans j)

theorem partition_enlarge (hp : HeckePartitionStatement.{r})
    (hn : D.CommonNorms) (i : X.V ⊆ T) (h : D.exceptionalPlaces ⊆ T)
    (hf : ∀ U (j : T ⊆ U), (D.level U (i.trans j)).Full D.reductive) :
    (D.enlarge i).Selections ∧
      ∀ {Q : Type r} (q : ↥(X.U.CA X.D) → Q), (D.enlarge i).Partition q :=
  hp _ _ (D.commonNorms_enlarge i hn) (D.characters_enlarge i h) hf

variable {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

theorem parts_enlarge_subset (i : X.V ⊆ S) (j : X.V ⊆ T) (h : S ⊆ T) :
    (D.enlarge j).parts q t c ⊆ (D.enlarge i).parts q t c := by
  rintro E ⟨U, k, a, ha⟩
  exact ⟨U, h.trans k, a, ha⟩

/-- Nested complete partitions assign the same global isotypic classes to a fibre. -/
theorem parts_enlarge_eq (i : X.V ⊆ S) (j : X.V ⊆ T) (h : S ⊆ T)
    (hs : (D.enlarge i).Partition q) (ht : (D.enlarge j).Partition q) :
    (D.enlarge i).parts q t c = (D.enlarge j).parts q t c := by
  apply Set.Subset.antisymm _ (D.parts_enlarge_subset q t c i j h)
  intro E hE
  obtain ⟨t', c', hE'⟩ := ht.exhaustive E
  have he : (t, c) = (t', c') := by
    by_contra hn
    exact Set.disjoint_left.mp (hs.disjoint _ _ _ _ hn) hE
      (D.parts_enlarge_subset q t' c' i j h hE')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact hE'

theorem isTrace_enlarge_iff (i : X.V ⊆ S) (j : X.V ⊆ T)
    (he : (D.enlarge i).parts q t c = (D.enlarge j).parts q t c)
    (R : X.D.space →ₗ[ℂ] ℂ) :
    (D.enlarge i).IsTrace q t c R ↔ (D.enlarge j).IsTrace q t c R := by
  let P (s : Set D.Parts) : Prop := ∀ f : X.D.space,
    let A := summandCompression (space s)
      (canonicalIntegratedAction F X.G D.reductive f.val (D.test f))
    IsTraceClass A ∧ R f = operatorTrace A
  exact iff_of_eq (congrArg P he)

/-- Two choices of sufficiently large initial set give identical fibres and
the same trace condition. Fullness is needed only on the two remaining systems. -/
theorem independent_enlargements (hp : HeckePartitionStatement.{r}) (hn : D.CommonNorms)
    (i : X.V ⊆ S) (j : X.V ⊆ T)
    (hi : D.exceptionalPlaces ⊆ S) (hj : D.exceptionalPlaces ⊆ T)
    (hfi : ∀ U (k : S ⊆ U), (D.level U (i.trans k)).Full D.reductive)
    (hfj : ∀ U (k : T ⊆ U), (D.level U (j.trans k)).Full D.reductive) :
    (D.enlarge i).parts q t c = (D.enlarge j).parts q t c ∧
      ∀ R, (D.enlarge i).IsTrace q t c R ↔ (D.enlarge j).IsTrace q t c R := by
  have hs := (D.partition_enlarge hp hn i hi hfi).2 q
  have ht := (D.partition_enlarge hp hn j hj hfj).2 q
  have sl : S ⊆ S ∪ T := Finset.subset_union_left
  have tr : T ⊆ S ∪ T := Finset.subset_union_right
  have hu := (D.partition_enlarge hp hn (i.trans sl) (hi.trans sl)
    (fun U k => hfi U (sl.trans k))).2 q
  have he := (D.parts_enlarge_eq q t c i (i.trans sl) sl hs hu).trans
    (D.parts_enlarge_eq q t c j (i.trans sl) tr ht hu).symm
  exact ⟨he, D.isTrace_enlarge_iff q t c i j he⟩

end HeckeDiscrete

end Langlands.Stabilization.Global
