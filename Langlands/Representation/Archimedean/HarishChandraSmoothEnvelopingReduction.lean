import Langlands.Algebra.EnvelopingTwistedTraceOperator
import Langlands.Geometry.Manifold.SmoothConjugationSplitting
import Langlands.Representation.Archimedean.HarishChandraCentralizerEnvelopingReduction
import Langlands.Representation.Archimedean.RegularAdjointFixedPolynomial

/-! # Smooth filtered representatives near a split adjoint operator -/

noncomputable section

open Module TopologicalSpace
open Langlands.Algebra.UniversalEnveloping Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

local notation "Coordinates(" V ")" => (Fin (finrank ℂ V) → ℂ)

private abbrev coefficients (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : V ≃ₗ[ℂ] Coordinates(V) :=
  (Module.finBasis ℂ V).equivFun

private def coordinateLinearOperator (V W : Type*) [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    (V →ₗ[ℂ] W) →ₗ[ℝ] (Coordinates(V) →L[ℝ] Coordinates(W)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((LinearMap.restrictScalarsₗ ℝ ℂ Coordinates(V) Coordinates(W) ℝ).comp
      (((coefficients V).arrowCongr (coefficients W)).toLinearMap.restrictScalars ℝ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤ℝ" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "F[" d "]" => (degreeFiltration ℂ 𝔤ℂ d)
local notation "M(" a ")" => (complexAdjointFixedSubalgebra I a)
local notation "D[" a "," n "]" => (DegreeTwistedTraceReductionDomain ℂ n M(a))
local notation "V[" a "," d "]" => (degreeFiltration ℂ M(a) d)

private local instance : FiniteDimensional ℂ 𝔤ℂ :=
  Module.Finite.of_basis ((Module.finBasis ℝ 𝔤ℝ).baseChange ℂ)

/-- The filtered reduction operator in fixed coordinates at a split base point. -/
def complexAdjointDegreeReductionOperator (a : G) (n : ℕ) (g : G) :
    Coordinates(D[a, n]) →L[ℝ] Coordinates(F[n + 1]) :=
  coordinateLinearOperator D[a, n] F[n + 1]
    (degreeTwistedTraceReductionMap ℂ (complexGroupAdjoint I g) n M(a))

set_option maxHeartbeats 700000 in
theorem contMDiff_complexAdjointDegreeReductionOperator (a : G) (n : ℕ) :
    ContMDiff I 𝓘(ℝ, Coordinates(D[a, n]) →L[ℝ] Coordinates(F[n + 1])) ∞
      (complexAdjointDegreeReductionOperator I a n) := by
  let C := coordinateLinearOperator D[a, n] F[n + 1]
  let B₀ := C (degreeTwistedTraceReductionMap ℂ 0 n M(a))
  let forget : (E →L[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
    LinearMap.toContinuousLinearMap.symm.toLinearMap
  let B₁ : (E →L[ℝ] E) →ₗ[ℝ] (Coordinates(D[a, n]) →L[ℝ] Coordinates(F[n + 1])) :=
    C.comp ((degreeTwistedTraceReductionVariation ℂ n M(a)).restrictScalars ℝ)
      |>.comp ((LinearMap.baseChangeHom ℝ ℂ 𝔤ℝ 𝔤ℝ).comp forget)
  have heq : complexAdjointDegreeReductionOperator I a n =
      fun g ↦ B₀ + B₁ (groupTangentConjugation I g) := by
    funext g
    change C (degreeTwistedTraceReductionMap ℂ (complexGroupAdjoint I g) n M(a)) =
      C (degreeTwistedTraceReductionMap ℂ 0 n M(a)) +
        C (degreeTwistedTraceReductionVariation ℂ n M(a) (complexGroupAdjoint I g))
    exact (congrArg C (degreeTwistedTraceReductionMap_eq_add_variation ℂ
      (complexGroupAdjoint I g) n M(a))).trans (map_add C _ _)
  rw [heq]
  exact contMDiff_const.add
    (B₁.toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_groupTangentConjugation I))

private theorem complexAdjoint_span_of_conjugationDifference_split
    [I.Boundaryless] [T2Space G] (a : G)
    (hs : IsCompl (LinearMap.range (conjugationDifference I a))
      (LinearMap.ker (conjugationDifference I a))) :
    ∀ x : 𝔤ℂ, ∃ m : M(a), ∃ y : 𝔤ℂ, x - (m : 𝔤ℂ) = y - complexGroupAdjoint I a y := by
  let B : E →L[ℝ] E := groupTangentConjugation I a
  let K := B.toLinearMap - LinearMap.id
  have hK : conjugationDifference I a⁻¹ = K := by
    unfold conjugationDifference K B
    rw [inv_inv]
  have hsum : K.range ⊔ K.ker = ⊤ := by
    rw [← hK, range_conjugationDifference_inv, ker_conjugationDifference_inv]
    exact hs.sup_eq_top
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    have hv : (v : E) ∈ K.range ⊔ K.ker := hsum ▸ Submodule.mem_top
    obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    let T : E →ₗ[ℝ] 𝔤ℂ := TensorProduct.mk ℝ ℂ 𝔤ℝ c
    have hT (t : E) : complexGroupAdjoint I a (T t) = T (B t) :=
      LinearMap.baseChange_tmul (A := ℂ) B.toLinearMap c t
    have hfix : T z ∈ M(a) := by
      change complexGroupAdjoint I a (T z) - T z = 0
      have hz' : B z = z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
      rw [hT, hz', sub_self]
    refine ⟨⟨T z, hfix⟩, -T y, ?_⟩
    let z₀ : E := z
    change T (B y - y + z₀) - T z₀ = -T y - complexGroupAdjoint I a (-T y)
    rw [map_add, map_sub, add_sub_cancel_right, map_neg, hT]
    abel
  | add x y hx hy =>
    obtain ⟨m, u, hu⟩ := hx
    obtain ⟨n, v, hv⟩ := hy
    refine ⟨m + n, u + v, ?_⟩
    change x + y - ((m : 𝔤ℂ) + (n : 𝔤ℂ)) =
      u + v - complexGroupAdjoint I a (u + v)
    rw [add_sub_add_comm, hu, hv, map_add, add_sub_add_comm]

set_option maxHeartbeats 950000 in
/-- Near a point with complementary conjugation directions, the filtered
representative in its fixed Lie subalgebra can be chosen smoothly. -/
theorem exists_smooth_filteredAdjointFixedRepresentative
    [I.Boundaryless] [T2Space G] (a : G)
    (hs : IsCompl (LinearMap.range (conjugationDifference I a))
      (LinearMap.ker (conjugationDifference I a))) {d : ℕ} (u : F[d]) :
    ∃ (O : Opens G) (c : G → Coordinates(V[a, d])), a ∈ O ∧
      ContMDiffOn I 𝓘(ℝ, Coordinates(V[a, d])) ∞ c O ∧
      ∀ g ∈ O,
        (u : U) - envelopingInclusion ℂ M(a) ((coefficients V[a, d]).symm (c g)) ∈
          degreeTwistedTraceRelations ℂ (complexGroupAdjoint I g) (d - 1) := by
  cases d with
  | zero =>
    have hu : (u : U) ∈ (1 : Submodule ℂ U) := by
      simpa only [degreeFiltration_zero] using u.property
    obtain ⟨t, ht⟩ := Submodule.mem_one.mp hu
    let v : V[a, 0] := ⟨algebraMap ℂ (UniversalEnvelopingAlgebra ℂ M(a)) t,
      algebraMap_mem_degreeFiltration ℂ M(a) t 0⟩
    refine ⟨⊤, fun _ ↦ coefficients V[a, 0] v, trivial, contMDiffOn_const, ?_⟩
    intro g _
    have hv : envelopingInclusion ℂ M(a) (v : UniversalEnvelopingAlgebra ℂ M(a)) = (u : U) :=
      ((envelopingInclusion ℂ M(a)).commutes t).trans ht
    rw [LinearEquiv.symm_apply_apply, hv, sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    let B := complexAdjointDegreeReductionOperator I a n
    let Q := Coordinates(D[a, n])
    let P := Coordinates(F[n + 1])
    let eQ := coefficients D[a, n]
    let eP := coefficients F[n + 1]
    let eV := coefficients V[a, n + 1]
    have hB := contMDiff_complexAdjointDegreeReductionOperator I a n
    have hsurj : Function.Surjective (B a) := eP.surjective.comp
      ((degreeTwistedTraceReductionMap_surjective ℂ (complexGroupAdjoint I a) n M(a)
        (complexAdjoint_span_of_conjugationDifference_split I a hs)).comp eQ.symm.surjective)
    obtain ⟨S, hS⟩ := (B a).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hsurj)
    let S₀ : P →L[ℝ] Q := S.toContinuousLinearMap
    let T (g : G) : P →L[ℝ] P := (B g).comp S₀
    have hT : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ T := hB.clm_comp contMDiff_const
    have hTa : T a = ContinuousLinearMap.id ℝ P :=
      ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun hS x
    let O : Opens G := ⟨{g | (T g).IsInvertible},
      ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hT.continuous⟩
    have ha : a ∈ O := by
      change (T a).IsInvertible
      rw [hTa]
      exact ⟨ContinuousLinearEquiv.refl ℝ P, rfl⟩
    have hInv : ContMDiffOn I 𝓘(ℝ, P →L[ℝ] P) ∞ (fun g ↦ (T g).inverse) O := by
      intro g hg
      have hInvertible : (T g).IsInvertible := hg
      exact (hInvertible.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp_contMDiffWithinAt g
        ((hT.contMDiffAt (x := g)).contMDiffWithinAt)
    let lift (g : G) : Q := S₀ ((T g).inverse (eP u))
    have hLift : ContMDiffOn I 𝓘(ℝ, Q) ∞ lift O :=
      S₀.contDiff.contMDiff.comp_contMDiffOn (hInv.clm_apply contMDiffOn_const)
    let extract := coordinateLinearOperator D[a, n] V[a, n + 1] (LinearMap.fst ℂ _ _)
    refine ⟨O, fun g ↦ extract (lift g), ha, extract.contDiff.contMDiff.comp_contMDiffOn hLift, ?_⟩
    intro g hg
    have hInvertible : (T g).IsInvertible := hg
    have hEq : B g (lift g) = eP u := hInvertible.self_apply_inverse (eP u)
    let w := eQ.symm (lift g)
    have hw : degreeTwistedTraceReductionMap ℂ (complexGroupAdjoint I g) n M(a) w = u :=
      eP.injective hEq
    have hval : envelopingInclusion ℂ M(a) w.1 +
        (degreeTwistedTraceTensorMap ℂ (complexGroupAdjoint I g) n w.2 : U) = (u : U) :=
      congrArg Subtype.val hw
    have hV : eV.symm (extract (lift g)) = w.1 := eV.symm_apply_apply _
    change (u : U) - envelopingInclusion ℂ M(a) (eV.symm (extract (lift g))) ∈
      degreeTwistedTraceRelations ℂ (complexGroupAdjoint I g) n
    rw [hV, ← hval, add_sub_cancel_left]
    rw [← range_subtype_comp_degreeTwistedTraceTensorMap]
    exact LinearMap.mem_range_self _ w.2

section ModelSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {J : Type*} [Group J] [TopologicalSpace J] [T2Space J] [ChartedSpace X J]
  [LieGroup 𝓘(ℝ, X) ∞ J]

local notation "I₀" => 𝓘(ℝ, X)
local notation "𝔧ℂ" => ComplexGroupLieAlgebra I₀ J
local notation "M₀(" a ")" => (complexAdjointFixedSubalgebra I₀ a)

/-- On invariant test germs near a split base point, the right enveloping
derivative has a smoothly varying representative in the fixed subalgebra. -/
theorem exists_smooth_rightEnvelopingEvaluation_eq_of_adjointSplit
    (a : J) (hs : IsCompl (LinearMap.range (conjugationDifference I₀ a))
      (LinearMap.ker (conjugationDifference I₀ a))) {d : ℕ} (u : degreeFiltration ℂ 𝔧ℂ d) :
    ∃ (O : Opens J) (c : J → Coordinates(degreeFiltration ℂ M₀(a) d)), a ∈ O ∧
      ContMDiffOn I₀ 𝓘(ℝ, Coordinates(degreeFiltration ℂ M₀(a) d)) ∞ c O ∧
      ∀ g ∈ O, ∀ f : ManifoldTestFunction I₀ J, IsConjugationInvariantNear f g →
        rightEnvelopingEvaluation g f u = rightEnvelopingEvaluation g f
          (envelopingInclusion ℂ M₀(a) ((coefficients (degreeFiltration ℂ M₀(a) d)).symm (c g))) := by
  obtain ⟨O, c, ha, hc, h⟩ := exists_smooth_filteredAdjointFixedRepresentative I₀ a hs u
  refine ⟨O, c, ha, hc, fun g hg f hf ↦ ?_⟩
  have hker := twistedTraceRelationsOfEndomorphism_le_ker ℂ (rightEnvelopingEvaluation g f)
    (harishChandraRadialConjugationTrace g f hf)
    (degreeTwistedTraceRelations_le ℂ (complexGroupAdjoint I₀ g) (d - 1) (h g hg))
  have hzero := LinearMap.mem_ker.mp hker
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

end ModelSpace

end Langlands.Archimedean
