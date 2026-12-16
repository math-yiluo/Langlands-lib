import Langlands.Ngo.Hitchin.LineTwistSheaf
import Langlands.AlgebraicGeometry.Modules.LinearStructure
import Langlands.AlgebraicGeometry.LocallyFreeRank
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof

/-! # Weighted coordinates for the characteristic scheme

Ngô, §4.2.3 and the proof of Lemma 4.7.2. Keep the homogeneous summands
as vector bundles on the base, allowing several generators of a given degree.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C Z : Over Y} {D : LineBundle Y} {I : Type u}

/-- A natural vector bundle presentation in which the scalar action has specified
positive weights on the locally free summands. -/
structure WeightedLinearization (δ : Dilation C) (E : I → Y.Modules) (w : I → ℕ)
    extends LinearStructure C E where
  finite : Finite I
  rank : I → ℕ
  locallyFree : ∀ i, IsLocallyFreeOfRank (E i) (rank i)
  positive : ∀ i, 0 < w i
  homogeneous : ∀ {Z : Over Y} (r : Γ(Z.left, ⊤)ˣ) (x : Z ⟶ C) (i : I),
    equiv Z (δ.act r x) i = (r.val ^ w i) • equiv Z x i

/-- Existence of homogeneous coordinates, with their index type, sheaves and
weights allowed to depend on the dilation. -/
def HasWeightedLinearization (δ : Dilation C) : Prop :=
  ∃ (I : Type u) (E : I → Y.Modules) (w : I → ℕ), Nonempty (WeightedLinearization δ E w)

namespace LineFrame

/-- A frame induces a trivialization of each tensor power after pullback. -/
def power (e : LineFrame D Z) : (n : ℕ) →
    (Scheme.Modules.pullback Z.hom).obj (tensorPow D.obj n) ≅ structureSheaf Z.left
  | 0 => pullbackUnitIso Z.hom
  | n + 1 => tensorPullbackTrivialization pullbackTensorComparisonIsIso Z.hom e (power e n)

/-- Contract the power of the line using a frame on the test scheme. -/
def contract (e : LineFrame D Z) (M : Y.Modules) (n : ℕ) :
    (Scheme.Modules.pullback Z.hom).obj (tensorObj M (tensorPow D.obj n)) ≅
      (Scheme.Modules.pullback Z.hom).obj M := by
  letI := pullbackTensorComparisonIsIso Z.hom
  let P := (Scheme.Modules.pullback Z.hom).obj M
  exact (asIso (pullbackTensorComparison Z.hom)).app (M, tensorPow D.obj n) ≪≫
    (tensorFunctor Z.left).mapIso ((Iso.refl P).prod (e.power n)) ≪≫ tensorRightUnitor P

end LineFrame

variable {δ : Dilation C} {E : I → Y.Modules} {w : I → ℕ}

/-- Change of frame on the weight `w i` coordinates of any representing scheme. -/
theorem WeightedLinearization.chart_change (L : WeightedLinearization δ E w)
    (T : LineTwist δ D) (e e' : LineFrame D Z) (x : Z ⟶ T.bundle) (i : I) :
    L.equiv Z (T.chart e' x) i = ((e.ratio e').val ^ w i) • L.equiv Z (T.chart e x) i := by
  rw [T.chart_change e e', L.homogeneous]

/-- A linear presentation of the twist is compatible with a weighted presentation
if contracting the tensor powers in every frame gives the original coordinates. -/
def WeightedLinearization.Compatible (L : WeightedLinearization δ E w)
    (T : LineTwist δ D)
    (A : LinearStructure T.bundle (fun i => tensorObj (E i) (tensorPow D.obj (w i)))) : Prop :=
  ∀ (Z : Over Y) (e : LineFrame D Z) (x : Z ⟶ T.bundle) (i : I),
    (e.contract (E i) (w i)).hom.app ⊤ (A.equiv Z x i) = L.equiv Z (T.chart e x) i

end Langlands.Ngo.Hitchin
