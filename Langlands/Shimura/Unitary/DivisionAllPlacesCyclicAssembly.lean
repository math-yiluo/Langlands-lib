import Langlands.Analysis.PositiveKernelHilbert
import Langlands.Global.AdelicLocalDensity
import Langlands.TraceFormula.RestrictedTensor.AdelicSplitting
import Langlands.TraceFormula.RestrictedTensor.UnitaryOccurrence
import Langlands.TraceFormula.RestrictedTensor.Projection
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Cyclic matrix coefficients from common local Hilbert models -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.TraceFormula.RestrictedTensor
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Shimura.HarrisClozel.AllPlaces

universe u v w

section Local

variable {L : Type u} [Group L]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (σ : L →* (H →L[ℂ] H)) (τ : L →* (E →L[ℂ] E)) (a : H)

/-- Evaluations of the local Hilbert intertwiners at the chosen vector. -/
def evaluationSpace : Submodule ℂ E :=
  LinearMap.range (boundedIntertwinerEval σ τ a).toLinearMap

omit [CompleteSpace H] [CompleteSpace E] in
theorem mem_evaluationSpace {x : E} :
    x ∈ evaluationSpace σ τ a ↔ ∃ J : boundedIntertwiners σ τ, J.val a = x :=
  Iff.rfl

omit [CompleteSpace H] [CompleteSpace E] in
theorem map_mem_evaluationSpace (B : E →L[ℂ] E)
    (hB : ∀ l x, B (τ l x) = τ l (B x)) {x : E} (hx : x ∈ evaluationSpace σ τ a) :
    B x ∈ evaluationSpace σ τ a := by
  obtain ⟨J, rfl⟩ := (mem_evaluationSpace σ τ a).mp hx
  let K : boundedIntertwiners σ τ := ⟨B.comp J.val, fun l y => by
    change B (J.val (σ l y)) = τ l (B (J.val y))
    rw [J.property, hB]⟩
  exact (mem_evaluationSpace σ τ a).mpr ⟨K, rfl⟩

variable (hσ : ∀ l x y, inner ℂ (σ l x) (σ l y) = inner ℂ x y)
  (hτ : ∀ l x y, inner ℂ (τ l x) (τ l y) = inner ℂ x y)
  (hirr : IsTopologicallyIrreducible σ) (ha : ‖a‖ = 1)

include hσ hirr in
private theorem scalar_boundedIntertwiner (Z : boundedIntertwiners σ σ) :
    ∃ c : ℂ, Z.val = c • ContinuousLinearMap.id ℂ H :=
  exists_eq_scalar_of_unitary_commute σ hσ hirr Z.val fun g =>
    ContinuousLinearMap.ext (Z.property g)

include hσ hτ hirr ha in
/-- The evaluation range is closed because the evaluation map is a linear isometry. -/
theorem isClosed_evaluationSpace : IsClosed (evaluationSpace σ τ a : Set E) := by
  let : CompleteSpace (boundedIntertwiners σ τ) :=
    (isClosed_boundedIntertwiners σ τ).completeSpace_coe
  let J := boundedIntertwinerEvaluationIsometry σ τ hσ hτ
    (scalar_boundedIntertwiner σ hσ hirr) a ha
  exact J.isometry.isClosedEmbedding.isClosed_range

include hσ hτ hirr ha in
/-- Compression at the chosen line gives the matrix coefficient of its unit vector. -/
theorem inner_action_of_mem_evaluationSpace
    (l : L) {x y : E} (hx : x ∈ evaluationSpace σ τ a) (hy : y ∈ evaluationSpace σ τ a) :
    inner ℂ x (τ l y) = inner ℂ a (σ l a) * inner ℂ x y := by
  obtain ⟨J, rfl⟩ := (mem_evaluationSpace σ τ a).mp hx
  obtain ⟨K, rfl⟩ := (mem_evaluationSpace σ τ a).mp hy
  have hJ := adjoint_mem_boundedIntertwiners σ τ hσ hτ J
  let B : boundedIntertwiners σ σ := ⟨J.val.adjoint.comp K.val, fun g z => by
    change J.val.adjoint (K.val (σ g z)) = σ g (J.val.adjoint (K.val z))
    rw [K.property]
    exact hJ g (K.val z)⟩
  obtain ⟨c, hc⟩ := scalar_boundedIntertwiner σ hσ hirr B
  calc
    inner ℂ (J.val a) (τ l (K.val a)) = inner ℂ a (B.val (σ l a)) := by
      rw [← K.property, ← J.val.adjoint_inner_right]
      rfl
    _ = inner ℂ a (σ l a) * inner ℂ a (B.val a) := by
      rw [hc]
      simp [inner_self_eq_norm_sq_to_K, ha, mul_comm]
    _ = inner ℂ a (σ l a) * inner ℂ (J.val a) (K.val a) := by
      rw [← J.val.adjoint_inner_right]
      rfl

variable (hdense :
  (Submodule.span ℂ {z : E | ∃ (J : boundedIntertwiners σ τ) (x : H),
    z = J.val x}).topologicalClosure = ⊤)

include hσ hτ hirr ha hdense in
/-- A closed invariant subspace sees the chosen line as soon as it sees the local model. -/
theorem inf_evaluationSpace_ne_bot (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (hMinv : ∀ l x, x ∈ M → τ l x ∈ M) (hM0 : M ≠ ⊥) :
    M ⊓ evaluationSpace σ τ a ≠ ⊥ := by
  intro hbot
  let : CompleteSpace M := hM.completeSpace_coe
  let J₀ := boundedIntertwinerEvaluationIsometry σ τ hσ hτ
    (scalar_boundedIntertwiner σ hσ hirr) a ha
  have hcomm := starProjection_commute τ hτ M
  have hzero (J : boundedIntertwiners σ τ) (x : H) : M.starProjection (J.val x) = 0 := by
    let K : boundedIntertwiners σ τ := ⟨M.starProjection.comp J.val, fun l y => by
      change M.starProjection (J.val (σ l y)) = τ l (M.starProjection (J.val y))
      rw [J.property]
      exact hcomm l (hMinv l) (hMinv l⁻¹) _⟩
    have hK : K.val a ∈ M ⊓ evaluationSpace σ τ a :=
      ⟨M.starProjection_apply_mem _, (mem_evaluationSpace σ τ a).mpr ⟨K, rfl⟩⟩
    have hKa : J₀ K = J₀ 0 := by
      change J₀.toLinearMap K = J₀.toLinearMap 0
      rw [map_zero]
      change K.val a = 0
      rwa [hbot, Submodule.mem_bot] at hK
    have hK0 := J₀.injective hKa
    exact congrArg (fun T : boundedIntertwiners σ τ => T.val x) hK0
  have hker :
      (Submodule.span ℂ {z : E | ∃ (J : boundedIntertwiners σ τ) (x : H),
        z = J.val x}).topologicalClosure ≤ LinearMap.ker M.starProjection.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨J, x, rfl⟩
      exact hzero J x
    · exact isClosed_eq M.starProjection.continuous continuous_const
  rw [hdense] at hker
  apply hM0
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : M.starProjection x = 0 := hker (Submodule.mem_top (x := x))
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at hz

include hσ hτ hirr ha hdense in
/-- When the model has a fixed line, every ambient fixed vector lies in the evaluation range
at a unit vector on that line. -/
theorem fixedSubspace_le_evaluationSpace (K : Subgroup L)
    (hline : fixedSubspace (σ.comp K.subtype) ≤ ℂ ∙ a) :
    fixedSubspace (τ.comp K.subtype) ≤ evaluationSpace σ τ a := by
  let P := fixedSubspace (σ.comp K.subtype)
  let Q := fixedSubspace (τ.comp K.subtype)
  let R := evaluationSpace σ τ a
  have hproj (J : boundedIntertwiners σ τ) (x : H) :
      Q.starProjection (J.val x) = J.val (P.starProjection x) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · intro k
      rw [MonoidHom.comp_apply, ← J.property]
      exact congrArg J.val (P.starProjection_apply_mem x k)
    · intro y hy
      have hJy : J.val.adjoint y ∈ P := by
        intro k
        change σ (k : L) (J.val.adjoint y) = J.val.adjoint y
        exact (adjoint_mem_boundedIntertwiners σ τ hσ hτ J k y).symm.trans
          (congrArg J.val.adjoint (hy k))
      rw [← map_sub, ← J.val.adjoint_inner_right]
      exact Submodule.starProjection_inner_eq_zero x _ hJy
  have hle :
      (Submodule.span ℂ {z : E | ∃ (J : boundedIntertwiners σ τ) (x : H),
        z = J.val x}).topologicalClosure ≤ R.comap Q.starProjection.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨J, x, rfl⟩
      change Q.starProjection (J.val x) ∈ R
      rw [hproj]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline (P.starProjection_apply_mem x))
      rw [← hc, map_smul]
      exact R.smul_mem c ((mem_evaluationSpace σ τ a).mpr ⟨J, rfl⟩)
    · exact (isClosed_evaluationSpace σ τ a hσ hτ hirr ha).preimage Q.starProjection.continuous
  rw [hdense] at hle
  intro x hx
  have hmem : Q.starProjection x ∈ R := hle (Submodule.mem_top (x := x))
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at hmem

end Local

section Selection

variable {A : Type u} [Group A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {L : Type w} [Group L]

/-- A subspace on which compression of a local action gives a scalar coefficient. -/
structure CoefficientSpace (π : A →* (E →L[ℂ] E)) (incl : L →* A) (c : L → ℂ) where
  carrier : Submodule ℂ E
  isClosed : IsClosed (carrier : Set E)
  map_mem_of_commute (a : A) (ha : ∀ l, Commute (incl l) a) :
    ∀ x ∈ carrier, π a x ∈ carrier
  inf_ne_bot (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (hMinv : ∀ l x, x ∈ M → π (incl l) x ∈ M) (hM0 : M ≠ ⊥) : M ⊓ carrier ≠ ⊥
  inner_action (l : L) (x y : E) (hx : x ∈ carrier) (hy : y ∈ carrier) :
    inner ℂ x (π (incl l) y) = c l * inner ℂ x y

/-- The unit vector of a common local Hilbert model gives a coefficient space in each
representation spanned by bounded intertwiners from the model. -/
def coefficientSpaceOfOccurrence [CompleteSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →* (E →L[ℂ] E)) (incl : L →* A) (σ : L →* (H →L[ℂ] H))
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)
    (hσI : IsTopologicallyIrreducible σ) (a : H) (ha : ‖a‖ = 1)
    (hdense : (Submodule.span ℂ {z : E |
      ∃ (J : boundedIntertwiners σ (π.comp incl)) (x : H),
        z = J.val x}).topologicalClosure = ⊤) :
    CoefficientSpace π incl (fun g => inner ℂ a (σ g a)) where
  carrier := evaluationSpace σ (π.comp incl) a
  isClosed := isClosed_evaluationSpace σ (π.comp incl) a hσ (fun g => hπ (incl g)) hσI ha
  map_mem_of_commute g hg x hx :=
    map_mem_evaluationSpace σ (π.comp incl) a (π g) (fun l z => by
      have h := (hg l).symm.map π
      exact congrArg (fun T : E →L[ℂ] E => T z) h.eq) hx
  inf_ne_bot := inf_evaluationSpace_ne_bot σ (π.comp incl) a hσ (fun g => hπ (incl g))
    hσI ha hdense
  inner_action l _ _ hx hy :=
    inner_action_of_mem_evaluationSpace σ (π.comp incl) a hσ (fun g => hπ (incl g))
      hσI ha l hx hy

variable {I : Type*} {Lᵢ : I → Type*} [∀ i, Group (Lᵢ i)]

/-- Finite adjustment of a vector that already lies in the prescribed coefficient spaces at
all but finitely many indices. -/
theorem exists_unit_mem_coefficientSpaces
    (π : A →* (E →L[ℂ] E)) (incl : ∀ i, Lᵢ i →* A) (c : ∀ i, Lᵢ i → ℂ)
    (D : ∀ i, CoefficientSpace π (incl i) (c i))
    (hcomm : ∀ i j, i ≠ j → ∀ g h, Commute (incl i g) (incl j h))
    (S : Finset I) (hS : ∃ x : E, x ≠ 0 ∧ ∀ i ∉ S, x ∈ (D i).carrier) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i, x ∈ (D i).carrier := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      obtain ⟨x, hx, hxD⟩ := hS
      let a : ℂ := (‖x‖⁻¹ : ℝ)
      refine ⟨a • x, ?_, fun i => (D i).carrier.smul_mem a (hxD i (Finset.notMem_empty i))⟩
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  | @insert i S hi ih =>
      let M : Submodule ℂ E := ⨅ j : {j // j ∉ insert i S}, (D j.val).carrier
      obtain ⟨x, hx, hxD⟩ := hS
      have hxM : x ∈ M := (Submodule.mem_iInf _).mpr fun j => hxD j.val j.property
      have hM0 : M ≠ ⊥ := fun h => hx ((Submodule.mem_bot ℂ).mp (h ▸ hxM))
      have hMC : IsClosed (M : Set E) := by
        rw [show (M : Set E) = ⋂ j : {j // j ∉ insert i S}, ((D j.val).carrier : Set E) by
          ext z
          simp only [M, Submodule.mem_iInf, Set.mem_iInter, SetLike.mem_coe]]
        exact isClosed_iInter fun j => (D j.val).isClosed
      have hMinv (g : Lᵢ i) (z : E) (hz : z ∈ M) : π (incl i g) z ∈ M := by
        apply (Submodule.mem_iInf _).mpr
        intro j
        refine (D j.val).map_mem_of_commute _ ?_ z ((Submodule.mem_iInf _).mp hz j)
        exact fun h => hcomm j.val i
          (fun e => j.property (by simpa only [e] using Finset.mem_insert_self i S)) h g
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp ((D i).inf_ne_bot M hMC hMinv hM0)
      refine ih ⟨y, hy0, fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        exact hy.2
      · exact (Submodule.mem_iInf _).mp hy.1 ⟨j, by simp [e, hj]⟩

end Selection

section GlobalCyclic

variable {A : Type u} [Group A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']

omit [CompleteSpace E] in
private theorem dense_orbitSums
    (π : A →* (E →L[ℂ] E)) (hπ : IsTopologicallyIrreducible π) (x : E) (hx : x ≠ 0) :
    DenseRange (Finsupp.linearCombination ℂ (fun g : A => π g x)) := by
  let P := Submodule.span ℂ (Set.range fun g : A => π g x)
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ fun g : A => π g x) : Set E)
  rw [Finsupp.range_linearCombination, Submodule.dense_iff_topologicalClosure_eq_top]
  change P.topologicalClosure = ⊤
  have hP (g : A) : P ≤ P.comap (π g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change π g (π a x) ∈ P
    refine Submodule.subset_span ⟨g * a, ?_⟩
    change π (g * a) x = π g (π a x)
    rw [map_mul]
    rfl
  refine (hπ.2 _ P.isClosed_topologicalClosure (fun g => ?_)).resolve_left ?_
  · have hle : P.topologicalClosure ≤ P.topologicalClosure.comap (π g).toLinearMap :=
      P.topologicalClosure_minimal
        (fun z hz => P.le_topologicalClosure (hP g hz))
        (P.isClosed_topologicalClosure.preimage (π g).continuous)
    exact fun z hz => hle hz
  · intro h
    apply hx
    have hmem : π (1 : A) x ∈ P.topologicalClosure :=
      P.le_topologicalClosure (Submodule.subset_span ⟨1, rfl⟩)
    simpa [h] using hmem

/-- Equality of one nonzero vector coefficient in each irreducible unitary representation
gives an isometric intertwining equivalence by extending the isometry of cyclic spans. -/
theorem isometricEquiv_of_cyclicCoefficient
    (π : A →* (E →L[ℂ] E)) (π' : A →* (E' →L[ℂ] E'))
    (hπ : ∀ g x, ‖π g x‖ = ‖x‖)
    (hπI : IsTopologicallyIrreducible π) (hπ'I : IsTopologicallyIrreducible π')
    (hπ' : ∀ g y, ‖π' g y‖ = ‖y‖)
    (x : E) (x' : E') (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : ∀ g, inner ℂ x (π g x) = inner ℂ x' (π' g x')) :
    ∃ e : E ≃ₗᵢ[ℂ] E', ∀ g z, e (π g z) = π' g (e z) := by
  let v : A → E := fun g => π g x
  let v' : A → E' := fun g => π' g x'
  let J := Finsupp.linearCombination ℂ v
  let J' := Finsupp.linearCombination ℂ v'
  have hJ : DenseRange J := dense_orbitSums π hπI x hx
  have hJ' : DenseRange J' := dense_orbitSums π' hπ'I x' hx'
  have hGram : (fun a b => inner ℂ (v a) (v b)) = fun a b => inner ℂ (v' a) (v' b) := by
    funext a b
    change inner ℂ (π a x) (π b x) = inner ℂ (π' a x') (π' b x')
    rw [inner_act_left hπ, inner_act_left hπ']
    simpa only [map_mul, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h (a⁻¹ * b)
  have hnorm (f : A →₀ ℂ) : ‖J' f‖ = ‖J f‖ := by
    have h1 := Langlands.Analysis.kernelForm_inner v (ContinuousLinearMap.id ℂ E) f f
    have h2 := Langlands.Analysis.kernelForm_inner v' (ContinuousLinearMap.id ℂ E') f f
    simp only [ContinuousLinearMap.id_apply] at h1 h2
    rw [hGram, h2] at h1
    change inner ℂ (J' f) (J' f) = inner ℂ (J f) (J f) at h1
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  let U := J'.extendOfIsometry hJ hnorm
  have hU (f : A →₀ ℂ) : U (J f) = J' f := LinearMap.extendOfIsometry_eq J' hJ hnorm f
  have hsurj : Function.Surjective U := by
    have hle : Set.range J' ⊆ Set.range U := by
      rintro _ ⟨f, rfl⟩
      exact ⟨J f, hU f⟩
    have hclosed := U.isometry.isClosedEmbedding.isClosed_range
    exact Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset (by
      simpa only [hJ'.closure_range] using closure_minimal hle hclosed))
  let e := LinearIsometryEquiv.ofSurjective U hsurj
  refine ⟨e, fun g z => ?_⟩
  refine hJ.induction_on (p := fun z => U (π g z) = π' g (U z)) z
    (isClosed_eq (U.continuous.comp (π g).continuous) ((π' g).continuous.comp U.continuous)) ?_
  intro f
  rw [hU]
  let m := Finsupp.lmapDomain ℂ ℂ (fun a : A => g * a)
  have hg (a : A) : v (g * a) = π g (v a) := by
    change π (g * a) x = π g (π a x)
    rw [map_mul]
    rfl
  have hg' (a : A) : v' (g * a) = π' g (v' a) := by
    change π' (g * a) x' = π' g (π' a x')
    rw [map_mul]
    rfl
  have hmove : J.comp m = (π g).toLinearMap.comp J := by
    apply Finsupp.lhom_ext
    intro a c
    simp [J, m, hg]
  have hmove' : J'.comp m = (π' g).toLinearMap.comp J' := by
    apply Finsupp.lhom_ext
    intro a c
    simp [J', m, hg']
  have hmf : J (m f) = π g (J f) := LinearMap.congr_fun hmove f
  have hmf' : J' (m f) = π' g (J' f) := LinearMap.congr_fun hmove' f
  rw [← hmf, hU, hmf']

end GlobalCyclic

section AdelicAssembly

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "Finite" => Langlands.Global.FinitePlace F
local notation "Adelic" => AdelicGroupPoints F G

/-- The factors are the joint archimedean group and one group per finite place. -/
abbrev LocalFactor : Option Finite → Type u
  | none => InfiniteAdelicGroupPoints F G
  | some p => PlaceGroupPoints F G (.inr p)

instance (i : Option Finite) : Group (LocalFactor F G i) := by
  cases i <;> infer_instance

/-- The actual insertion of a factor into adelic points. -/
def localInsertion : ∀ i : Option Finite, LocalFactor F G i →* Adelic
  | none => (ofInfinite F G).toMonoidHom
  | some p => ofPlace F G (.inr p)

theorem localInsertion_commute (i j : Option Finite) (hij : i ≠ j)
    (x : LocalFactor F G i) (y : LocalFactor F G j) :
    Commute (localInsertion F G i x) (localInsertion F G j y) := by
  cases i with
  | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some q =>
          exact commute_infinite_of_projection_one F G x _ (infinite_of_finitePlace F G q y)
  | some p =>
      cases j with
      | none =>
          exact (commute_infinite_of_projection_one F G y _ (infinite_of_finitePlace F G p x)).symm
      | some q =>
          exact ofPlace_commute F G (.inr p) (.inr q) (by simpa using hij) x y

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
  (c : ∀ i, LocalFactor F G i → ℂ)
  (D : ∀ i, CoefficientSpace π (localInsertion F G i) (c i))
  (x : E) (hx : ‖x‖ = 1) (hxD : ∀ i, x ∈ (D i).carrier)

include hxD in
private theorem inner_mul_of_commute (i : Option Finite) (z : LocalFactor F G i)
    (b : Adelic) (hb : ∀ y, Commute (localInsertion F G i y) b) :
    inner ℂ x (π (localInsertion F G i z * b) x) = c i z * inner ℂ x (π b x) := by
  rw [map_mul]
  exact (D i).inner_action z x (π b x) (hxD i) ((D i).map_mem_of_commute b hb x (hxD i))

include hx hxD in
open scoped Classical in
private theorem inner_finite_truncate (s : Finset Finite) (a : Adelic) :
    inner ℂ x (π (truncate F G (s.image (Sum.inr : Finite → Place F)) a) x) =
      ∏ p ∈ s, c (.some p) (atPlace F G (.inr p) a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner_self_eq_norm_sq_to_K, hx]
  | @insert p s hp ih =>
      have hps : Sum.inr p ∉ s.image (Sum.inr : Finite → Place F) := by simpa using hp
      have hstep : truncate F G ((insert p s).image (Sum.inr : Finite → Place F)) a =
          ofPlace F G (.inr p) (atPlace F G (.inr p) a) *
            truncate F G (s.image (Sum.inr : Finite → Place F)) a := by
        rw [Finset.image_insert]
        apply ext_atPlace F G
        intro i
        rw [atPlace_truncate, map_mul, atPlace_truncate]
        by_cases hi : i = .inr p
        · subst i
          simp [hps]
        · rw [atPlace_ofPlace_of_ne F G _ _ hi]
          simp [hi]
      rw [hstep, Finset.prod_insert hp]
      have hb (g : LocalFactor F G (.some p)) :
          Commute (localInsertion F G (.some p) g)
            (truncate F G (s.image (Sum.inr : Finite → Place F)) a) :=
        ofPlace_mul_comm F G p g (by rw [mem_awaySubgroup, atPlace_truncate, ite_eq_right hps])
      exact (inner_mul_of_commute F G π c D x hxD (.some p) (atPlace F G (.inr p) a) _ hb).trans
        (congrArg (fun z => c (.some p) (atPlace F G (.inr p) a) * z) ih)

open scoped Classical in
private theorem truncate_eq_infinite_mul (s : Finset (Place F)) (a : Adelic) :
    let b := truncate F G s a
    let t := s.preimage (Sum.inr : Finite → Place F) Sum.inr_injective.injOn
    b = ofInfinite F G (infinite F G b) * truncate F G (t.image (Sum.inr : Finite → Place F)) b := by
  classical
  let b := truncate F G s a
  let t := s.preimage (Sum.inr : Finite → Place F) Sum.inr_injective.injOn
  change b = ofInfinite F G (infinite F G b) * truncate F G (t.image (Sum.inr : Finite → Place F)) b
  apply ext_atPlace F G
  intro i
  rw [map_mul, atPlace_truncate F G (t.image (Sum.inr : Finite → Place F)) b i]
  cases i with
  | inl w =>
      rw [ite_eq_right (by simp), mul_one]
      change atInfinitePlace F G w b = atInfinitePlace F G w (ofInfinite F G (infinite F G b))
      rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite,
        infinite_ofInfinite]
  | inr p =>
      rw [finitePlace_of_infinite, one_mul]
      by_cases hp : Sum.inr p ∈ s
      · rw [ite_eq_left (by simpa [t] using hp)]
      · rw [ite_eq_right (by simpa [t] using hp)]
        change atPlace F G (.inr p) (truncate F G s a) = 1
        rw [atPlace_truncate, ite_eq_right hp]

include hx hxD in
open scoped Classical in
private theorem inner_truncate (s : Finset (Place F)) (a : Adelic) :
    let b := truncate F G s a
    let t := s.preimage (Sum.inr : Finite → Place F) Sum.inr_injective.injOn
    inner ℂ x (π b x) = c none (infinite F G b) *
      ∏ p ∈ t, c (.some p) (atPlace F G (.inr p) b) := by
  classical
  dsimp only
  let b := truncate F G s a
  let t := s.preimage (Sum.inr : Finite → Place F) Sum.inr_injective.injOn
  let d := truncate F G (t.image (Sum.inr : Finite → Place F)) b
  have hd : infinite F G d = 1 := by
    apply (InfiniteAdelicGroupPoints.completions F G).injective
    funext w
    change InfiniteAdelicGroupPoints.atPlace F G w (infinite F G d) =
      InfiniteAdelicGroupPoints.atPlace F G w 1
    rw [← atInfinitePlace_eq_atPlace_infinite, map_one]
    change atPlace F G (.inl w) d = 1
    rw [show d = truncate F G (t.image (Sum.inr : Finite → Place F)) b from rfl,
      atPlace_truncate, ite_eq_right (by simp)]
  calc
    inner ℂ x (π b x) = inner ℂ x (π (ofInfinite F G (infinite F G b) * d) x) :=
      congrArg (fun z => inner ℂ x (π z x)) (truncate_eq_infinite_mul F G s a)
    _ = c none (infinite F G b) * inner ℂ x (π d x) :=
      inner_mul_of_commute F G π c D x hxD none (infinite F G b) d
        (fun z => commute_infinite_of_projection_one F G z d hd)
    _ = c none (infinite F G b) * ∏ p ∈ t, c (.some p) (atPlace F G (.inr p) b) :=
      congrArg (fun z => c none (infinite F G b) * z) (inner_finite_truncate F G π c D x hx hxD t b)

variable [CompleteSpace E]
  {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']

/-- Matching local coefficient spaces determine the adelic representation. -/
theorem isometricEquiv_of_adelicCoefficientSpaces
    (π' : Adelic →* (E' →L[ℂ] E'))
    (D' : ∀ i, CoefficientSpace π' (localInsertion F G i) (c i))
    (hπ : ∀ g x, ‖π g x‖ = ‖x‖) (hπ' : ∀ g y, ‖π' g y‖ = ‖y‖)
    (hπI : IsTopologicallyIrreducible π) (hπ'I : IsTopologicallyIrreducible π')
    (hc : ∀ x, Continuous fun g => π g x) (hc' : ∀ y, Continuous fun g => π' g y)
    (S : Finset (Option Finite))
    (hS : ∃ x : E, x ≠ 0 ∧ ∀ i ∉ S, x ∈ (D i).carrier)
    (hS' : ∃ y : E', y ≠ 0 ∧ ∀ i ∉ S, y ∈ (D' i).carrier) :
    ∃ e : E ≃ₗᵢ[ℂ] E', ∀ g z, e (π g z) = π' g (e z) := by
  obtain ⟨x, hx, hxD⟩ :=
    exists_unit_mem_coefficientSpaces π (localInsertion F G) c D (localInsertion_commute F G) S hS
  obtain ⟨y, hy, hyD⟩ :=
    exists_unit_mem_coefficientSpaces π' (localInsertion F G) c D' (localInsertion_commute F G) S hS'
  refine isometricEquiv_of_cyclicCoefficient π π' hπ hπI hπ'I hπ' x y
    (norm_ne_zero_iff.mp (by simp [hx])) (norm_ne_zero_iff.mp (by simp [hy])) ?_
  intro a
  exact (isClosed_eq (continuous_const.inner (hc x)) (continuous_const.inner (hc' y))).mem_of_tendsto
    (tendsto_truncate F G a) (Filter.Eventually.of_forall fun s =>
      (inner_truncate F G π c D x hx hxD s a).trans (inner_truncate F G π' c D' y hy hyD s a).symm)

end AdelicAssembly

end Langlands.Shimura.HarrisClozel.AllPlaces
