import Langlands.Ngo.Nonstandard.ShiftedStableCaps
import Langlands.Ngo.Nonstandard.GoodPicardRanks
import Langlands.Ngo.Nonstandard.CapSymmetry
import Langlands.Ngo.Nonstandard.ChartProduct

/-! # Stable chart comparison from proper models and cap actions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry Counting

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Simultaneous lifts of the two graded actions. The lifts respect the
cap map on the total complex and the degree-two operator on perverse cohomology. -/
def PerverseAction.HasCapOperators (D : PerverseAction.{u,v} ℓ X)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (d : ℕ)
    (j : U ⟶ (geometricFiberOver X).left) (L : D.geometricTotal ⟶ D.geometricTotal⟦(2 : ℤ)⟧)
    {T : Db ℓ (geometricFiberOver X).left} (c : T ⊗ D.geometricTotal ⟶ D.geometricTotal)
    (ω : CondensedQbarPairing ℓ (geometricFiberOver X).left
      ((ordinary ℓ (geometricFiberOver X).left (-1)).obj T)) : Prop :=
  let S := geometricFiberOver X
  let H := D.geometricTotal
  let P := (ordinary ℓ S.left (2 * (d : ℤ))).obj H
  ∃ (φ : D.Γ → End H) (τ : D.Γ →* End P) (tr : P ⟶ Mod.regular (coeff ℓ S.left)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd H (φ g) = D.geometricAction h n g) ∧
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd H (φ g) = τ g) ∧
    (∀ g, PerverseCommutes h L (φ g).asHom) ∧ HasFiberOrbitTrace τ tr ∧
    D.HasStableColumnAction h d j φ τ c ω

/-- The proper and cap data for one ambient action. -/
def PerverseAction.HasCapModel (D : PerverseAction.{u,v} ℓ X)
    (j : U ⟶ (geometricFiberOver X).left) : Prop :=
  let S := geometricFiberOver X
  let H := D.geometricTotal
  ∃ (M : Over (Spec (.of k))) (_ : LocallyOfFiniteType M.hom) (_ : QuasiCompact M.hom)
    (_ : IsSeparated M.hom) (dim : ℕ) (_ : SmoothOfRelativeDimension dim M.hom)
    (f : M ⟶ X) (_ : IsProper f.left) (r : PushStable ℓ f.left) (ι : PadicAlgCl ℓ →+* ℂ)
    (s d : ℕ) (h : HasMiddleCut ℓ S.left 0),
    (∀ x : X.left, topologicalKrullDim (f.left.fiber x) ≤ (d : ℕ∞)) ∧
    topologicalKrullDim S.left = (s : ℕ∞) ∧
    let F := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    let A := (pull ℓ X.hom.geometricFiberProj).obj F
    FilteredPerverseCohomology ι X F ∧ SplitPerverseDegrees ℓ h A ∧ Nonempty (Retract H A) ∧
    ∃ (L : H ⟶ H⟦(2 : ℤ)⟧) (T : Db ℓ S.left) (c : T ⊗ H ⟶ H)
      (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj T))
      (B Y : Scheme.{u}) (p : B ⟶ Y) (b : S.left ⟶ B),
      Flat b ∧ HasGoodCapRanks ω d p b j ∧ HasLefschetzPowers h L s d ∧
      D.HasCapOperators h d j L c ω

/-- The graded family is obtained by restricting the geometric pullback
of an arithmetic stable grading from a base carrying the cap model. -/
def HasStableCapChart (T : ℤ → Heart ℓ U) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : Fintype k) (_ : Fact (ringChar k ≠ ℓ))
    (X : Over (Spec (.of k))) (_ : LocallyOfFiniteType X.hom) (_ : QuasiCompact X.hom)
    (_ : IsSeparated X.hom) (_ : IrreducibleSpace (geometricFiberOver X).left)
    (D : PerverseAction.{u,v} ℓ X) (j : U ⟶ (geometricFiberOver X).left)
    (_ : IsOpenImmersion j) (hj : PreservesHeart ℓ j) (B : ℤ → Heart ℓ X.left),
    D.Stable B ∧ D.HasCapModel j ∧ ∀ n, Nonempty (T n ≅ (restrictHeart ℓ j hj).obj
      (PerverseAction.geometricGrade (X := X) (B n)))

variable (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u})

include ceiling split geom strict cap filtration prod

theorem PerverseAction.HasCapModel.geometry {D : PerverseAction.{u,v} ℓ X}
    [IrreducibleSpace (geometricFiberOver X).left]
    {j : U ⟶ (geometricFiberOver X).left} [IsOpenImmersion j]
    (model : D.HasCapModel j) : D.HasStableSupportGeometry j := by
  obtain ⟨M, _, _, _, dim, _, f, _, r, ι, s, d, h, bound, hdim, filtered, degrees, emb,
    L, T, c, ω, B, Y, p, b, flat, goodRanks, hl, ops⟩ := model
  obtain ⟨φ, τ, tr, hφ, hτ, comm, components, data⟩ := ops
  obtain ⟨Δ, inv, loci, ⟨V, good, maps⟩, ranks⟩ := goodRanks
  have reflection := HasLefschetzPowers.reflection h L hl φ (D.geometricAction h) hφ comm
  exact D.hasStableSupportGeometry_of_shiftedCaps ceiling split geom dim f r ι bound hdim
    good maps loci inv strict h cap filtration prod filtered degrees emb reflection φ τ hφ hτ tr
    components c ω data ranks

theorem HasStableCapChart.stable {T : ℤ → Heart ℓ U} (chart : HasStableCapChart.{u,v} T) :
    HasStableChart.{u,v} T := by
  obtain ⟨K, _, _, _, Z, _, _, _, _, D, j, _, hj, B, stable, model, e⟩ := chart
  exact HasStableChart.of_stable stable j hj (model.geometry ceiling split geom strict cap filtration prod) e

/-- On a common transverse open, allow separate cap models for the two
families on every member of the support cover. -/
def HasTransverseCapCharts (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (C F : Db ℓ X.left) : Prop :=
  ∃ (U : Scheme.{u}) (j : U ⟶ X.left)
    (_imm : IsOpenImmersion j) (_irr : IrreducibleSpace U) (_aff : IsAffine U)
    (d : ℕ) (_sm : SmoothOfRelativeDimension d (j ≫ X.hom))
    (E : Type u) (_ : Field E) (_ : IsFiniteOrGeometric E) (_ : ringChar E ≠ ℓ)
    (D : SupportCover.{u,w} ℓ E j) (_ : ∀ i, DenseRange (D.g i).base)
    (_ : ∀ i, HasStableCapChart.{u,v} (fun n =>
      (restrictHeart ℓ (D.p i) (D.hp i)).obj (perverseGrading X.hom C n)))
    (_ : ∀ i, HasStableCapChart.{u,v} (fun n =>
      (restrictHeart ℓ (D.p i) (D.hp i)).obj (perverseGrading X.hom F n)))
    (lc : LisseCohomology ℓ ((pull ℓ j).obj C)) (lf : LisseCohomology ℓ ((pull ℓ j).obj F)),
    letI : Smooth (j ≫ X.hom) := SmoothOfRelativeDimension.smooth d _
    letI : QuasiCompact (j ≫ X.hom) :=
      HasAffineProperty.iff_of_isAffine.mpr (inferInstanceAs (CompactSpace U))
    ∀ y, TransverseAt (j ≫ X.hom) y (smoothMonodromy (j ≫ X.hom) ℓ)
      (ordinaryLisse _ lc) (ordinaryLisse _ lf)

theorem HasTransverseCapCharts.charts {C F : Db ℓ X.left}
    (data : HasTransverseCapCharts.{u,v,w} X C F) : Nonempty (TransverseCharts.{u,w,v} X C F) := by
  obtain ⟨U, j, _, _, _, d, _, E, _, base, different, D, dense, left, right,
    lc, lf, transverse⟩ := data
  exact ⟨{
    U := U
    j := j
    d := d
    E := E
    base := base
    different := different
    D := D
    dense := dense
    left := fun i => (left i).stable ceiling split geom strict cap filtration prod
    right := fun i => (right i).stable ceiling split geom strict cap filtration prod
    left_lisse := lc
    right_lisse := lf
    transverse := transverse }⟩

theorem HasTransverseCapCharts.comparison {C F : Db ℓ X.left}
    (data : HasTransverseCapCharts.{u,v,w} X C F)
    (avg : CharacterAverageStatement.{u,v}) (symm : CharacterSymmetryStatement.{u,v})
    (supp : StableSupportMeetingStatement.{u,v}) :
    GradedComparison (perverseGrading X.hom C) (perverseGrading X.hom F) := by
  obtain ⟨charts⟩ := data.charts ceiling split geom strict cap filtration prod
  exact charts.comparison avg symm supp

end Langlands.Ngo.Nonstandard
