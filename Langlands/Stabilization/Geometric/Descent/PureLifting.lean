import Langlands.Stabilization.Geometric.Descent.PureClasses
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesCohomologyProof
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisLevel
import Langlands.GroupScheme.Rational.QuadraticToralRepresentatives

/-! # Lifting simply connected cocycles from all completions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.AlgebraicGeometry.PointTopology Langlands.FieldTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

variable {F K : Type} [Field F] [Field K] [CharZero K]

section Evaluation

variable {B : Component K} {V : Over (Spec (CommRingCat.of K))}

/-- Evaluate at the pair consisting of a geometric point and its conjugate. -/
def evalAt (ξ : Cocycle B.sc V) (u : barSpec K ⟶ V) : Cochain B :=
  fun σ => ξ.toFun u (galArrow σ ≫ u)

theorem equivalent_eval {ξ ζ : Cocycle B.sc V} (h : ξ.Cohomologous ζ)
    (u : barSpec K ⟶ V) : Equivalent (evalAt (B := B) ξ u) (evalAt (B := B) ζ u) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(u ≫ f)⁻¹, fun σ => ?_⟩
  simp only [evalAt, hf, Cocycle.twist, GrpObj.comp_inv, Category.assoc,
    mul_inv_cancel_right]

theorem evalAt_refine {W : Over (Spec (CommRingCat.of K))} (ξ : Cocycle B.sc V)
    (s : W ⟶ V) (u : barSpec K ⟶ W) :
    evalAt (B := B) (ξ.refine s) u = evalAt (B := B) ξ (u ≫ s) := by
  funext σ
  simp only [evalAt, Cocycle.refine_toFun, Category.assoc]

theorem equivalent_points (ξ : Cocycle B.sc V) (u v : barSpec K ⟶ V) :
    Equivalent (evalAt (B := B) ξ u) (evalAt (B := B) ξ v) := by
  have h := equivalent_eval (B := B) (Cocycle.cohomologous_refine_maps ξ u v) (𝟙 _)
  simpa only [evalAt_refine, Category.id_comp] using h

theorem geometric_cocycle {p : Cochain B} (hp : Frame.IsCocycle B p) :
    ∃ ξ : Cocycle B.sc (barSpec K), evalAt (B := B) ξ (𝟙 _) = p := by
  obtain ⟨E, _, _, ξ, hξ⟩ := finiteCocycle p hp
  refine ⟨ξ.refine (GaloisCocycle.coverMap K E (AlgebraicClosure K)), ?_⟩
  funext σ
  rw [evalAt, Category.comp_id]
  exact hξ σ

end Evaluation

section Restriction

variable [CharZero F] [Algebra F K] {A : Component F}
  {U : Over (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F K
local notation "pull" => Over.pullback b
local notation "adj" => Over.mapPullbackAdj b

/-- A point over the completion induced by the fixed map of algebraic closures. -/
def pulledPoint (c : ClosureMap F K) (r : barSpec F ⟶ U) :
    barSpec K ⟶ (pull).obj U := (adj).homEquiv _ _ (c.embed ≫ r)

theorem restriction_eval (c : ClosureMap F K) (ξ : Cocycle A.sc U) (r : barSpec F ⟶ U) :
    restriction c (evalAt (B := A) ξ r) = evalAt (B := baseComponent A K)
      (ξ.baseChange b _ ((adj).counit.app U)) (pulledPoint c r) := by
  funext σ
  have hr : (Over.map b).map (pulledPoint c r) ≫ (adj).counit.app U = c.embed ≫ r := by
    have he := ((adj).homEquiv (barSpec K) U).symm_apply_apply (c.embed ≫ r)
    rw [Adjunction.homEquiv_counit] at he
    exact he
  apply (baseChangePointsEquiv b A.sc (barSpec K)).injective
  rw [restriction_matches, evalAt, evalAt, Cocycle.baseChange_toFun, hr, Functor.map_comp,
    Category.assoc, hr, ← Category.assoc, c.commutes, Category.assoc, ξ.naturality]

/-- Any comparison on the base-changed cover gives the desired comparison
with a prescribed geometric cocycle, regardless of the refinement map. -/
theorem equivalent_of_cover (c : ClosureMap F K) (ξ : Cocycle A.sc U) (r : barSpec F ⟶ U)
    (ν : Cocycle (baseComponent A K).sc (barSpec K))
    {V : Over (Spec (CommRingCat.of K))} (t : V ⟶ barSpec K) (s : (pull).obj U ⟶ V)
    (h : (ξ.baseChange b _ ((adj).counit.app U)).Cohomologous ((ν.refine t).refine s)) :
    Equivalent (restriction c (evalAt (B := A) ξ r))
      (evalAt (B := baseComponent A K) ν (𝟙 _)) := by
  rw [restriction_eval]
  refine (equivalent_eval (B := baseComponent A K) h (pulledPoint c r)).trans ?_
  simpa only [evalAt_refine, Category.assoc] using
    equivalent_points (B := baseComponent A K) ν (pulledPoint c r ≫ s ≫ t) (𝟙 _)

end Restriction

open NumberField _root_.Polynomial

omit [CharZero K] in
private theorem real_cover [Algebra F K] (e : K ≃+* ℝ)
    {L : Type} [Field L] [Algebra F L] {i : L} (hi : i ^ 2 = -1) :
    Nonempty ((Over.pullback (algebraBaseMap F K)).obj (Over.mk (algebraBaseMap F L)) ⟶
      barSpec K) := by
  let j : L →ₐ[F] (K ⊗[F] L) := Algebra.TensorProduct.includeRight
  have hj : j i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  obtain ⟨g⟩ := nonempty_algHom_algebraicClosure_of_sq_eq_neg_one e hj
  exact ⟨(ringBaseChangeSpectrumIso F K L).hom ≫ ringTestMap K g⟩

variable [NumberField F] {A : Component F}

set_option maxHeartbeats 600000 in
private theorem continuous_refinement {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    (ξ : Cocycle A.sc (Over.mk (algebraBaseMap F E))) :
    ∃ r : barSpec F ⟶ Over.mk (algebraBaseMap F E), Frame.IsCocycle A (evalAt (B := A) ξ r) := by
  let M := IntermediateField.normalClosure F E (AlgebraicClosure F)
  let : IsGalois F M := IsGalois.normalClosure F E (AlgebraicClosure F)
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let e : E →ₐ[F] M := j.codRestrict M.toSubalgebra
    (fun x => j.fieldRange_le_normalClosure ⟨x, rfl⟩)
  let s : GaloisCocycle.cover F M ⟶ Over.mk (algebraBaseMap F E) :=
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom e).op
  let t := GaloisCocycle.coverMap F M (AlgebraicClosure F)
  let ν := (ξ.refine s).refine t
  have he : evalAt (B := A) ξ (t ≫ s) = GaloisCocycle.value ν := by
    funext σ
    simp only [evalAt, ν, GaloisCocycle.value, galArrow, Cocycle.refine_toFun,
      Category.id_comp, Category.assoc]
  refine ⟨t ≫ s, ?_⟩
  rw [he]
  exact ⟨NumberFieldHasseKernelGaloisLevel.isLocallyConstant_value_refine M (ξ.refine s),
    GaloisCocycle.value_mul ν⟩

set_option maxHeartbeats 800000 in
/-- Lift all prescribed local cocycles simultaneously, up to cohomology in
the simply connected group. -/
theorem lift_cocycles (c : ∀ v : Place F, ClosureMap F (AtPlace F v))
    (q : ∀ v, Cochain (At A v)) (hq : ∀ v, Frame.IsCocycle (At A v) (q v)) :
    ∃ p : Cochain A, Frame.IsCocycle A p ∧ ∀ v, Equivalent (restriction (c v) p) (q v) := by
  classical
  let L := (X ^ 2 + C (1 : F)).SplittingField
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_splittingField F
  choose ν hν using fun v => geometric_cocycle (hq v)
  let W := {w : NumberField.InfinitePlace F // w.IsReal}
  let t := fun w : W => Classical.choice (real_cover (F := F)
    (InfinitePlace.Completion.ringEquivRealOfIsReal w.2) hi)
  obtain ⟨E, _, _, _, _, e, ξ, hξ⟩ :=
    (simplyConnectedRealPlacesCohomology F A.sc A.cover.isSimplyConnected).2 L
      (fun w => (ν (.inl w.1)).refine (t w))
  obtain ⟨r, hr⟩ := continuous_refinement (A := A) ξ
  refine ⟨_, hr, fun v => ?_⟩
  have hp := restriction_cocycle (c v) hr
  cases v with
  | inr v =>
    let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
    let : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
      FiniteCompletion.isNonarchimedeanLocalField v
    exact (nonarchimedean_neutral hp).trans (nonarchimedean_neutral (hq _)).symm
  | inl w =>
    by_cases hw : w.IsReal
    · rw [← hν (.inl w)]
      exact equivalent_of_cover (A := A) (c _) ξ r (ν _) (t ⟨w, hw⟩) _ (hξ ⟨w, hw⟩)
    · let : IsAlgClosed (AtPlace F (.inl w)) := IsAlgClosed.of_ringEquiv ℂ w.Completion
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm
      exact (closed_neutral hp).trans (closed_neutral (hq _)).symm

theorem exists_tuples (c : ∀ v : Place F, ClosureMap F (AtPlace F v))
    (hd : DerivedImageRealPlacesStatement) (hA : IsDerivedSubgroup (A.π ≫ A.d)) :
    Nonempty (TupleSystem A c (fun v => Classes (At A v))) :=
  TupleSystem.nonempty c (fun v => enumeration (At A v)) hd hA
    (fun i => lift_cocycles c _ (fun v => (enumeration (At A v)).cocycle (i v)))

end Langlands.Stabilization.Geometric.Descent.PureFamily
