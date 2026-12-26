import Langlands.Endoscopy.SimultaneousTransfer.InversionNorm
import Langlands.Endoscopy.SimultaneousTransfer.PointStable
import Langlands.Endoscopy.SimultaneousTransfer.InversionGraphTransfer

/-! # Matching the inversion twist to the auxiliary point -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer
open LocalClassField Weil.Local MeasureTheory HarmonicAnalysis QuotientIntegration Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 70000

theorem OrbitMeasure.ofTrivial_dh {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
    [dg.IsMulRightInvariant] {H : Subgroup G} (h : H = ⊥) :
    (ofTrivial dg h).dh = Measure.count := by
  subst H
  rfl

namespace Inversion
section Matching
variable {F : Type} [Field F] [CharZero F]

theorem in_locus (δ : Regular (PointTarget.twist F)) (p : rationalPoints (torus F)) :
    p ∈ (normData F).locus (PointTarget.extension F) δ :=
  ⟨norm_strong F _, ⟨regularModel p⟩, norm_related F _ _⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The rational representatives in any row are indexed by square classes. -/
def normReps (δ : Regular (PointTarget.twist F)) :
    (normData F).Representatives (PointTarget.extension F) δ := by
  classical
  let := finiteClasses (F := F)
  let := Fintype.ofFinite (Classes F)
  refine ⟨Finset.univ.image rationalRep, fun _ => in_locus _ _, ?_, ?_⟩
  · intro x _
    refine ⟨⟨rationalRep (cls (scalar x)), Finset.mem_image.mpr
      ⟨_, Finset.mem_univ _, rfl⟩⟩, ?_⟩
    exact (rational_conjugate_iff _ _).mpr (by simp)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hq
    have e : a = b := by simpa using (rational_conjugate_iff _ _).mp h
    exact Subtype.ext (congrArg rationalRep e)

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ] (dg : Measure Fˣ) [dg.IsHaarMeasure]

/-- The inversion twist with its convergent rational orbital integrals. -/
def sourceSpace : SourceSpace F where
  G := torus F
  α := twist F
  D := rationalSource dg
  d := converges dg

theorem localTransfer (δ : Regular (PointTarget.twist F)) (p : Regular (twist F)) :
    (normData F).LocalTransfer (rationalSource dg) (PointTarget.stable F) δ p := by
  let b := toAlgebraicClosure F
  obtain ⟨t, x, y, hx, hy⟩ := chart_related F
    (baseChangeBasePoint b _ ((PointTarget.extension F).project δ.val))
    (baseChangeBasePoint b _ p.val)
  let Z := neutralPoints (signsInclusion F)
  let W := neutralPoints (PointTarget.projection δ).i
  have hz : Z = ⊥ := neutral_eq_bot F
  have : Subsingleton Z := by rw [hz]; infer_instance
  let f : Z →* W := 1
  have : Subsingleton W := inferInstanceAs (Subsingleton ↥(neutralPoints (PointTarget.projection δ).i))
  refine ⟨f, t, x, y, hx, hy, ?_, inferInstanceAs (Finite f.ker),
    continuous_const, ?_, Set.univ, isOpen_univ, Set.mem_univ _,
    fun _ _ _ _ _ => Subsingleton.elim (α := ↥Z) _ _, ?_⟩
  · intro h
    refine ⟨1, ?_, (target_unique F).elim _ _⟩
    have he : h.val = 1 := congrArg Subtype.val (Subsingleton.elim (α := ↥Z) h 1)
    rw [he, baseChangeBasePoint, constantPoint_one, map_one, mul_one, mul_inv_cancel, map_one]
  · intro s _
    exact isOpen_discrete _
  · have hu : f '' Set.univ = Set.univ :=
      Set.image_univ.trans (Set.range_eq_univ.mpr (fun w => ⟨1, Subsingleton.elim _ _⟩))
    change MeasurePreserving f
      ((OrbitMeasure.ofTrivial (rationalHaar dg) hz).dh.restrict Set.univ)
      (Measure.count.restrict (f '' Set.univ))
    rw [hu, Measure.restrict_univ, Measure.restrict_univ, OrbitMeasure.ofTrivial_dh]
    refine ⟨(continuous_const : Continuous (fun _ : Z => (1 : W))).measurable, ?_⟩
    rw [Subsingleton.count_eq_dirac 1, Measure.map_dirac, map_one, Subsingleton.count_eq_dirac 1]

theorem compatibleMeasures :
    (normData F).CompatibleMeasures (rationalSource dg) (PointTarget.stable F) :=
  ⟨coherent dg, PointTarget.coherent F, fun δ p _ => localTransfer dg δ p⟩

end Matching

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

variable (H : Graph (localWeilGroup F)) [MeasurableSpace F.Carrierˣ] [BorelSpace F.Carrierˣ]
  (dg : Measure F.Carrierˣ) [dg.IsHaarMeasure]

/-- The normalized graph factor on the geometric matching locus. -/
def graphFactors : Factors (normData F.Carrier) (rationalSource dg) (PointTarget.stable F.Carrier) where
  relative := { roots := fun z => (rationalBifactor F H).roots z.val.2
                cycles := fun z w => (rationalBifactor F H).cycles z.val.2 w.val.2 }
  Δ z := rationalFactor F H z.val.2
  ratio z w := rationalFactor_ratio F H z.val.2 w.val.2
  law δ ε c _ g x := by
    rw [NormData.extend, NormData.extend, dite_eq_left (in_locus ε _), dite_eq_left (in_locus δ _)]
    change (rationalFactor F H ((rationalTwist _).conj g x) : ℂ) =
      ((1 : ℂˣ)⁻¹ : ℂˣ).val * ((1 : ℂˣ) : ℂ) * (rationalFactor F H x : ℂ)
    rw [rationalFactor_conj, inv_one, Units.val_one, one_mul, one_mul]

/-- Local matching for a quadratic Weil graph, with both groups in scheme coordinates. -/
def graphMatching : LocalMatching (sourceSpace dg) (PointTarget.space F.Carrier) where
  N := normData F.Carrier
  A := graphFactors F H dg
  measures := compatibleMeasures dg
  reps δ := normReps δ.val

/-- The graph row is unchanged for any transversal of the matching locus. -/
theorem graph_row_any
    (R : ∀ δ : (normData F.Carrier).rows (PointTarget.extension F.Carrier),
      (normData F.Carrier).Representatives (PointTarget.extension F.Carrier) δ.val)
    (δ : (normData F.Carrier).rows (PointTarget.extension F.Carrier))
    (f : SchwartzBruhat (rationalPoints (torus F.Carrier))) :
    ((graphFactors F H dg).matching (converges dg) (PointTarget.converges F.Carrier) R).row δ f =
      (graphRows F dg H).row ⟨(), Set.mem_univ _⟩ f := by
  let := finiteClasses (F := F.Carrier)
  let := Fintype.ofFinite (Classes F.Carrier)
  rw [Factors.row_apply, graph_row, finsum_eq_sum_of_fintype,
    show (normData F.Carrier).twistRoot = root F.Carrier from rfl]
  congr 1
  refine Finset.sum_bij (fun x _ => cls (scalar x.val)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x hx y hy h
    exact congrArg Subtype.val ((R δ).classes.separates ⟨x, hx⟩ ⟨y, hy⟩
      ((rational_conjugate_iff _ _).mpr h))
  · intro a _
    obtain ⟨x, hx⟩ := (R δ).classes.covers _ (in_locus δ.val (rationalRep a).val)
    refine ⟨x.val, x.property, ?_⟩
    simpa using (rational_conjugate_iff _ _).mp hx
  · intro x _
    let y := rationalRep (cls (scalar x.val))
    obtain ⟨g, -, hg⟩ := (rational_conjugate_iff x.val y.val).mpr (by simp [y])
    rw [NormData.extend, dite_eq_left (in_locus δ.val _),
      ← Source.inv_index_mul_normalized _ centralizerIndex (converges dg),
      index_eq, index_eq, normalized_eq, normalized_eq]
    change (rationalFactor F H x.val : ℂ) * _ =
      (rationalFactor F H y.val : ℂ) * (_ * orbital dg (scalar y.val) (scalarTests f))
    rw [← hg, rationalFactor_conj, scalar_conj, orbital_conj]

/-- In particular the common choice of representatives used in `LocalMatching.rows`
gives the same linear functional as the square-class formula. -/
theorem graphMatching_row (δ : (graphMatching F H dg).rows.regular)
    (f : SchwartzBruhat (rationalPoints (torus F.Carrier))) :
    (graphMatching F H dg).rows.row δ f = (graphRows F dg H).row ⟨(), Set.mem_univ _⟩ f :=
  graph_row_any F H dg (fun z => NormData.consistent (normReps z.val)) δ f

end Inversion
end Langlands.Endoscopy.SimultaneousTransfer
