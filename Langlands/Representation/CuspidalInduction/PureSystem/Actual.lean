import Langlands.Representation.CuspidalInduction.PureSystem.Purification
import Langlands.Representation.CuspidalInduction.PureSystem.ActualPlanes
import Langlands.Representation.CuspidalInduction.LocalCenter.Center
import Langlands.Representation.CuspidalInduction.LocalCenter.Averaging
import Langlands.Representation.CuspidalInduction.RecutGrid
import Langlands.Representation.CuspidalInduction.ParahoricReduction
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! Purification on the reduced building with the strict parahoric levels. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Compact
open CuspidalInduction.LocalCenter
attribute [local instance] affineSource pointTopology
universe u k
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
    {κ : Type k} [Field κ] {b s : ℝ≥0} {past extra : List ℝ≥0}
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0)
    (models : PointModels D (weak h) (strict h))

include hp models in
theorem strict_units :
    letI := h.metric
    (geometry h).InvertibleLevels κ := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact fun x t => InvertibleProOrder.of_isProPSubgroup (pro_of_models h models x t) (isUnit_iff_ne_zero.mpr hp)

/-- The lower-depth system, with all the old cuts retained. -/
def purifiedClasses (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0)
    (models : PointModels D (weak h) (strict h)) (hs : s < b) (n : ℕ) :
    letI := h.metric
    System (geometry h) κ b past → System (geometry h) κ s (b :: past) := by
  let _ := h.metric
  let _ := iso_smul h
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  exact fun e => e.purify (strict_units h hp models) (planeFacts h)
    (whole h (L := 0 :: b :: past) (by simp)) hs n

theorem purifiedClasses_laws (hs : s < b) {n : ℕ} (hn : 0 < n) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : T2Space F := BruhatTits.localField_t2Space F
    letI : T2Space (rationalPoints G) := rationalPoint_t2Space F G
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : TotallyDisconnectedSpace (rationalPoints G) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    let uK := strict_units h hp models
    ∀ e : System (geometry h) κ b past,
    let a := purifiedClasses h hp models hs n e
    (∀ x, a.atPoint x = e.pureAt hs n x) ∧
    (∀ x, (a.atPoint x).center (uK x s) * ((e.floatLT uK hs).atPoint x).center (uK x s) =
      (a.atPoint x).center (uK x s)) ∧
    a.support ⊆ e.oldStar n ∧
    (e.PurePropagation uK → a.PurePropagation uK ∧ a.support = e.oldStar n) := by
  let _ := h.metric
  let _ := iso_smul h
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  let uK := strict_units h hp models
  have w := whole h (L := 0 :: b :: past) (by simp)
  intro _ e
  exact ⟨fun _ => rfl,fun x => (Sel.le_iff_center (uK x s) _ _).mp (e.pureAt_le_float uK hs n x),
    e.support_pureAt_le hs n,fun p => ⟨p.purify hs (planeFacts h) w hn,
      p.purify_support hs (planeFacts h) w hn⟩⟩

theorem recut_propagation (b : ℝ≥0) (sub : past ⊆ extra) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : T2Space F := BruhatTits.localField_t2Space F
    letI : T2Space (rationalPoints G) := rationalPoint_t2Space F G
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : TotallyDisconnectedSpace (rationalPoints G) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    let uK := strict_units h hp models
    ∀ e : System (geometry h) κ b past, e.PurePropagation uK →
      (e.subdivide (more_cuts h b sub).strata).PurePropagation uK := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  exact fun _ p => p.subdivide (planeFacts h) sub (more_cuts h b sub).strata

/-- At any depth, universal support is the nonvanishing locus in the category centers. -/
theorem support_classes (b : ℝ≥0) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : T2Space F := BruhatTits.localField_t2Space F
    letI : T2Space (rationalPoints G) := rationalPoint_t2Space F G
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : TotallyDisconnectedSpace (rationalPoints G) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    ∀ (e : System (geometry h) κ b past) (x : D.ReducedBuilding),
      x ∈ e.support ↔ (e.atPoint x).center (strict_units h hp models x b) ≠ 0 := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  intro e x
  have u := strict_units h hp models x b
  rw [← Sel.center_bot u, Ne, (Sel.center_injective u).eq_iff]
  constructor
  · rintro ⟨M,a⟩ eq
    rw [eq] at a
    exact a
  · intro ne
    by_contra empty
    exact ne (Sel.ext fun M => ⟨fun a => empty ⟨M,a⟩, fun a => False.elim a⟩)

/-- Propagation begins with averaging and holds after the first purification. -/
theorem averaging_propagation (past : List ℝ≥0) (hs : s < b) {n : ℕ} (hn : 0 < n) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : T2Space F := BruhatTits.localField_t2Space F
    letI : T2Space (rationalPoints G) := rationalPoint_t2Space F G
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : TotallyDisconnectedSpace (rationalPoints G) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    let uK := strict_units h hp models
    let e := System.averaging (geometry h) κ b past
    let a := purifiedClasses h hp models hs n e
    e.PurePropagation uK ∧ a.PurePropagation uK ∧ a.support = e.oldStar n := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  let e := System.averaging (geometry h) κ b past
  have p := e.initial_propagation (strict_units h hp models) (fun _ _ => Iff.rfl)
  exact ⟨p, (purifiedClasses_laws h hp models hs hn e).2.2.2 p⟩

/-- On a matching stage, evaluation at the top grade gives the canonical cut and its range. -/
theorem purifiedClasses_evaluation {V : Type (max u k)} [AddCommGroup V] [Module κ V]
    {π : Representation κ (rationalPoints G) V} (hs : s < b) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : T2Space F := BruhatTits.localField_t2Space F
    letI : T2Space (rationalPoints G) := rationalPoint_t2Space F G
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : TotallyDisconnectedSpace (rationalPoints G) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    ∀ (e : System (geometry h) κ b past) (E : Stage (geometry h) π b past),
    (∀ y, E.P y = e.onRestriction E.units E.smooth y) → ∀ x,
    let a := purifiedClasses h hp models hs E.dim e
    let z := (a.atPoint x).center (strict_units h hp models x s)
    let P : Module.End κ V := value z (Factors.restricted ((geometry h).K x s) E.smooth)
    P = E.cut.purified hs x ∧
      P.range = ⨆ i : E.cut.incident x,
        (E.cut.R (E.cut.top i.val)).range ⊓ (E.cut.pair x s i.val).space := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  intro e E old x
  exact ⟨e.evaluate_top (planeFacts h) hs E old x, e.evaluated_top_image (planeFacts h) hs E old x⟩

end CuspidalInduction.RootMotion.Actual
