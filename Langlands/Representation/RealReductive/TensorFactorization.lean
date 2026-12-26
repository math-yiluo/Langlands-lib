import Langlands.Representation.RealReductive.TensorRealization
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.Unitary.IsotypicPolynomialIdentityPrimaryOccurrenceProof
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.TraceFormula.RestrictedTensor.UnitaryOccurrence

/-!
# Tensor factorization of irreducible unitary representations of finite products

Let `π` be an irreducible unitary Hilbert representation of a finite product `∏ i, G i`.
If every factor has the property that its primary unitary representations contain
irreducible subrepresentations, then `π` is the completed tensor product (`IsTensorProduct`)
of irreducible unitary representations `τ i` of the factors (`exists_isTensorProduct`).
Real reductive groups have this property
(`RealReductiveGroup.primaryRepresentationsHaveIrreducibleSubspace`), which gives
`exists_isTensorProduct_of_realReductive`. The factors are unique up to unitary equivalence
(`TensorRealization.exists_linearIsometryEquiv_factor`, `TensorRealization.isEquivalent_factor`).

These are Folland, *A Course in Abstract Harmonic Analysis*, second edition, Theorem 7.17 and
Corollary 7.14. The proof splits off one factor at a time (`FactorSplitting`) and inducts
over finite sets of indices (`isTensorProduct_finset`).
-/

noncomputable section

open scoped InnerProductSpace
open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.HilbertRepresentation

universe u v v' w x uA uH uK

section Constructions

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The restriction of `π` along a continuous homomorphism `f`, on the same Hilbert space. -/
def restrictHom {K : Type uK} [Group K] [TopologicalSpace K] (π : HilbertRepresentation.{u, w} G)
    (f : K →* G) (hf : Continuous f) : HilbertRepresentation.{uK, w} K where
  Space := π.Space
  action := π.action.comp f
  continuous_action := π.continuous_action.comp ((hf.comp continuous_fst).prodMk continuous_snd)

@[simp] theorem restrictHom_action {K : Type uK} [Group K] [TopologicalSpace K]
    (π : HilbertRepresentation.{u, w} G) (f : K →* G) (hf : Continuous f) (k : K) (x : π.Space) :
    (π.restrictHom f hf).action k x = π.action (f k) x := rfl

/-- The restriction of `π` to a closed invariant subspace `W`. -/
def invariantSubrepresentation (π : HilbertRepresentation.{u, w} G) (W : Submodule ℂ π.Space)
    (hW : IsClosed (W : Set π.Space)) (hinv : ∀ g, ∀ x ∈ W, π.action g x ∈ W) :
    HilbertRepresentation.{u, w} G where
  Space := W
  completeSpace := hW.completeSpace_coe
  action :=
    { toFun := fun g => ((π.action g).comp W.subtypeL).codRestrict W fun x => hinv g x x.2
      map_one' := by ext x; change π.action 1 x = x; rw [map_one]; rfl
      map_mul' := fun g h => by
        ext x; change π.action (g * h) x = π.action g (π.action h x); rw [map_mul]; rfl }
  continuous_action :=
    (π.continuous_action.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

@[simp] theorem coe_subrepresentation_action (π : HilbertRepresentation.{u, w} G)
    (W : Submodule ℂ π.Space) (hW : IsClosed (W : Set π.Space))
    (hinv : ∀ g, ∀ x ∈ W, π.action g x ∈ W) (g : G) (x : W) :
    ((show W from (π.invariantSubrepresentation W hW hinv).action g x) : π.Space) = π.action g x := rfl

theorem isUnitary_invariantSubrepresentation (π : HilbertRepresentation.{u, w} G)
    (W : Submodule ℂ π.Space) (hW : IsClosed (W : Set π.Space))
    (hinv : ∀ g, ∀ x ∈ W, π.action g x ∈ W) (hπ : π.IsUnitary) :
    (π.invariantSubrepresentation W hW hinv).IsUnitary := fun g x y =>
  hπ g ((show W from x) : π.Space) ((show W from y) : π.Space)

/-- The subrepresentation on an irreducible invariant subspace is irreducible. -/
theorem isIrreducible_invariantSubrepresentation (π : HilbertRepresentation.{u, w} G)
    (W : Submodule ℂ π.Space) (hW : IsClosed (W : Set π.Space))
    (hinv : ∀ g, ∀ x ∈ W, π.action g x ∈ W)
    (hirr : Langlands.Analysis.IsIrreducibleInvariantSubspace π.action W) :
    (π.invariantSubrepresentation W hW hinv).IsIrreducible := by
  obtain ⟨hne, -, -, hmin⟩ := hirr
  show Nontrivial W ∧ ∀ N : Submodule ℂ W, IsClosed (N : Set W) →
    (∀ g, ∀ v ∈ N, (π.invariantSubrepresentation W hW hinv).action g v ∈ N) → N = ⊥ ∨ N = ⊤
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hne, fun N hN hNinv => ?_⟩
  have hQcl : IsClosed ((N.map W.subtype : Submodule ℂ π.Space) : Set π.Space) := by
    rw [Submodule.map_coe]
    exact hW.isClosedEmbedding_subtypeVal.isClosedMap _ hN
  have hQinv : ∀ g, ∀ x ∈ N.map W.subtype, π.action g x ∈ N.map W.subtype := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, hNinv g y hy, rfl⟩
  rcases hmin _ (Submodule.map_subtype_le _ _) hQcl hQinv with h | h
  · exact Or.inl (Submodule.map_injective_of_injective W.injective_subtype
      (h.trans (Submodule.map_bot _).symm))
  · exact Or.inr (Submodule.map_injective_of_injective W.injective_subtype
      (h.trans (Submodule.map_subtype_top _).symm))

end Constructions

/-! ### Splitting off one factor of a commuting product -/

section Splitting

variable {A : Type uA} [Group A] [TopologicalSpace A] {H : Type uH} [Group H] [TopologicalSpace H]

/-- An irreducible unitary representation `ρ` of `A`, commuting homomorphisms `left : H →* A`
and `right : K →* A` with `A = left(H) · right(K)`, an irreducible unitary representation `τ` of
`H` and a unit vector `base` of `τ`. -/
structure FactorSplitting (ρ : HilbertRepresentation.{uA, w} A)
    (τ : HilbertRepresentation.{uH, v} H) (K : Type uK) [Group K] [TopologicalSpace K] where
  /-- The first factor. -/
  left : H →* A
  /-- The second factor. -/
  right : K →* A
  continuous_right : Continuous right
  commute : ∀ h k, left h * right k = right k * left h
  generate : ∀ a, ∃ h k, a = left h * right k
  isUnitary : ρ.IsUnitary
  isIrreducible : ρ.IsIrreducible
  isUnitary_left : τ.IsUnitary
  isIrreducible_left : τ.IsIrreducible
  /-- A unit vector of `τ`. -/
  base : τ.Space
  norm_base : ‖base‖ = 1

namespace FactorSplitting

variable {K : Type uK} [Group K] [TopologicalSpace K] {ρ : HilbertRepresentation.{uA, w} A}
  {τ : HilbertRepresentation.{uH, v} H} (S : FactorSplitting ρ τ K)

/-- The multiplicity space: bounded intertwiners from `τ` to the restriction of `ρ` along
`left`, with the operator norm. -/
abbrev intertwiners : Submodule ℂ (τ.Space →L[ℂ] ρ.Space) :=
  boundedIntertwiners τ.action (ρ.action.comp S.left)

theorem isUnitary_comp_left (g : H) (x y : ρ.Space) :
    ⟪(ρ.action.comp S.left) g x, (ρ.action.comp S.left) g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  S.isUnitary (S.left g) x y

theorem isUnitary_comp_right (g : K) (x y : ρ.Space) :
    ⟪(ρ.action.comp S.right) g x, (ρ.action.comp S.right) g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  S.isUnitary (S.right g) x y

include S in
/-- Schur's lemma for `τ`. -/
theorem scalar (Z : boundedIntertwiners τ.action τ.action) :
    ∃ c : ℂ, Z.val = c • ContinuousLinearMap.id ℂ τ.Space :=
  exists_eq_scalar_of_unitary_commute τ.action S.isUnitary_left S.isIrreducible_left Z.val
    fun g => ContinuousLinearMap.ext fun x => Z.property g x

/-- Two multiplicity vectors have inner products proportional to those of `τ`. -/
theorem inner_apply (T T' : S.intertwiners) (w w' : τ.Space) :
    ⟪T.val w, T'.val w'⟫_ℂ = ⟪T.val S.base, T'.val S.base⟫_ℂ * ⟪w, w'⟫_ℂ := by
  let Z : boundedIntertwiners τ.action τ.action := ⟨T.val.adjoint.comp T'.val, fun g x => by
    change T.val.adjoint (T'.val (τ.action g x)) = τ.action g (T.val.adjoint (T'.val x))
    rw [T'.property g x]
    exact adjoint_mem_boundedIntertwiners τ.action (ρ.action.comp S.left) S.isUnitary_left
      S.isUnitary_comp_left T g (T'.val x)⟩
  obtain ⟨c, hc⟩ := S.scalar Z
  have key (u u' : τ.Space) : ⟪T.val u, T'.val u'⟫_ℂ = c * ⟪u, u'⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪u, Z.val u'⟫_ℂ = _
    rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
  rw [key, key S.base S.base, inner_self_eq_norm_sq_to_K, S.norm_base]
  simp

instance : CompleteSpace S.intertwiners :=
  (isClosed_boundedIntertwiners τ.action (ρ.action.comp S.left)).completeSpace_coe

/-- Evaluation of multiplicity vectors at the unit vector `base`, an isometry. -/
def eval : S.intertwiners →ₗᵢ[ℂ] ρ.Space :=
  boundedIntertwinerEvaluationIsometry τ.action (ρ.action.comp S.left) S.isUnitary_left
    S.isUnitary_comp_left S.scalar S.base S.norm_base

theorem eval_apply (T : S.intertwiners) : S.eval T = T.val S.base := rfl

theorem action_right_left (h : H) (k : K) (x : ρ.Space) :
    ρ.action (S.right k) (ρ.action (S.left h) x) =
      ρ.action (S.left h) (ρ.action (S.right k) x) := by
  rw [← mul_apply_eq_comp, ← map_mul, ← S.commute, map_mul,
    mul_apply_eq_comp]

/-- The space of the second factor: the values at `base` of the multiplicity vectors. -/
def space : Submodule ℂ ρ.Space := LinearMap.range S.eval.toLinearMap

theorem mem_space_iff (x : ρ.Space) : x ∈ S.space ↔ ∃ T : S.intertwiners, T.val S.base = x :=
  LinearMap.mem_range

theorem isClosed_space : IsClosed (S.space : Set ρ.Space) := by
  have h : (S.space : Set ρ.Space) = Set.range S.eval := LinearMap.coe_range _
  rw [h]
  exact S.eval.isometry.isUniformInducing.isComplete_range.isClosed

theorem right_mem (k : K) (T : S.intertwiners) :
    (ρ.action (S.right k)).comp T.val ∈ S.intertwiners := fun g x => by
  have h1 : T.val (τ.action g x) = ρ.action (S.left g) (T.val x) := T.property g x
  change ρ.action (S.right k) (T.val (τ.action g x)) =
    ρ.action (S.left g) (ρ.action (S.right k) (T.val x))
  rw [h1, S.action_right_left]

theorem space_invariant (k : K) (x : ρ.Space) (hx : x ∈ S.space) :
    ρ.action (S.right k) x ∈ S.space := by
  obtain ⟨T, rfl⟩ := (S.mem_space_iff x).mp hx
  exact (S.mem_space_iff _).mpr ⟨⟨_, S.right_mem k T⟩, rfl⟩

/-- The second factor: the restriction of `ρ` along `right` to `space`. -/
def rep : HilbertRepresentation.{uK, w} K :=
  (ρ.restrictHom S.right S.continuous_right).invariantSubrepresentation S.space S.isClosed_space
    fun k x hx => S.space_invariant k x hx

/-- The inclusion of the space of `rep` into the space of `ρ`. -/
def incl : S.rep.Space →L[ℂ] ρ.Space := S.space.subtypeL

theorem incl_action (k : K) (v : S.rep.Space) :
    S.incl (S.rep.action k v) = ρ.action (S.right k) (S.incl v) := rfl

theorem incl_injective : Function.Injective S.incl := fun _ _ h => Subtype.ext h

theorem inner_incl (v v' : S.rep.Space) : ⟪S.incl v, S.incl v'⟫_ℂ = ⟪v, v'⟫_ℂ := rfl

theorem isUnitary_rep : S.rep.IsUnitary := fun k v v' => by
  rw [← S.inner_incl, ← S.inner_incl, S.incl_action, S.incl_action]
  exact S.isUnitary (S.right k) _ _

/-- The multiplicity vector with prescribed value at `base`. -/
def lift : S.rep.Space →L[ℂ] S.intertwiners :=
  S.eval.equivRange.symm.toLinearIsometry.toContinuousLinearMap

theorem lift_base (v : S.rep.Space) : (S.lift v).val S.base = S.incl v :=
  congrArg Subtype.val (S.eval.equivRange.apply_symm_apply v)

theorem lift_equivRange (T : S.intertwiners) : S.lift (S.eval.equivRange T) = T :=
  S.eval.equivRange.symm_apply_apply T

theorem lift_action (k : K) (v : S.rep.Space) :
    (S.lift (S.rep.action k v)).val = (ρ.action (S.right k)).comp (S.lift v).val := by
  have h : S.lift (S.rep.action k v) = ⟨_, S.right_mem k (S.lift v)⟩ := by
    apply S.eval.injective
    change (S.lift (S.rep.action k v)).val S.base =
      ((ρ.action (S.right k)).comp (S.lift v).val) S.base
    rw [S.lift_base, ContinuousLinearMap.comp_apply, S.lift_base, S.incl_action]
  rw [h]

/-- The product map `τ × rep → ρ`: `mul w v` is the value at `w` of the multiplicity vector
with value `v` at `base`. -/
def mul : τ.Space →L[ℂ] S.rep.Space →L[ℂ] ρ.Space :=
  (S.intertwiners.subtypeL.comp S.lift).flip

theorem mul_apply (w : τ.Space) (v : S.rep.Space) : S.mul w v = (S.lift v).val w := rfl

theorem mul_base (v : S.rep.Space) : S.mul S.base v = S.incl v := S.lift_base v

theorem inner_mul (w w' : τ.Space) (v v' : S.rep.Space) :
    ⟪S.mul w v, S.mul w' v'⟫_ℂ = ⟪w, w'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  have h := S.inner_apply (S.lift v) (S.lift v') w w'
  rw [S.lift_base, S.lift_base, S.inner_incl] at h
  rw [S.mul_apply, S.mul_apply, h, mul_comm]

theorem mul_equivariant (h : H) (k : K) (w : τ.Space) (v : S.rep.Space) :
    ρ.action (S.left h * S.right k) (S.mul w v) = S.mul (τ.action h w) (S.rep.action k v) := by
  have hT : (S.lift v).val (τ.action h w) = ρ.action (S.left h) ((S.lift v).val w) :=
    (S.lift v).property h w
  rw [S.mul_apply, S.mul_apply, S.lift_action, ContinuousLinearMap.comp_apply, hT, map_mul,
    mul_apply_eq_comp, S.action_right_left]

theorem mul_right (k : K) (w : τ.Space) (v : S.rep.Space) :
    ρ.action (S.right k) (S.mul w v) = S.mul w (S.rep.action k v) := by
  have := S.mul_equivariant 1 k w v
  rwa [map_one, one_mul, map_one, one_apply_eq_self] at this

theorem dense_mul (hocc : ∃ T : S.intertwiners, T.val ≠ 0) :
    (Submodule.span ℂ {z : ρ.Space | ∃ w v, z = S.mul w v}).topologicalClosure = ⊤ := by
  obtain ⟨J, hJ⟩ := hocc
  have h := Langlands.TraceFormula.RestrictedTensor.span_boundedIntertwiners_eq_top ρ.action
    S.left τ.action
    (fun a => by
      obtain ⟨h, k, rfl⟩ := S.generate a
      exact ⟨h, S.right k, rfl, fun h' => S.commute h' k⟩)
    S.isIrreducible.2 J hJ
  refine eq_top_iff.mpr (h.symm.le.trans (Submodule.topologicalClosure_mono
    (Submodule.span_mono ?_)))
  rintro _ ⟨T, x, rfl⟩
  exact ⟨x, S.eval.equivRange T,
    (congrArg (fun U : S.intertwiners => U.val x) (S.lift_equivRange T)).symm⟩

theorem nontrivial_rep (hocc : ∃ T : S.intertwiners, T.val ≠ 0) : Nontrivial S.rep.Space := by
  obtain ⟨J, hJ⟩ := hocc
  refine ⟨⟨S.eval.equivRange J, 0, fun h0 => hJ ?_⟩⟩
  have h1 : S.lift (S.eval.equivRange J) = S.lift 0 := congrArg S.lift h0
  rw [S.lift_equivRange, map_zero] at h1
  rw [h1]
  rfl

theorem isIrreducible_rep (hocc : ∃ T : S.intertwiners, T.val ≠ 0) : S.rep.IsIrreducible := by
  refine ⟨S.nontrivial_rep hocc, fun N hN hinv => ?_⟩
  let L := Submodule.span ℂ {z : ρ.Space | ∃ w, ∃ v ∈ N, z = S.mul w v}
  have hL : ∀ a, ∀ x ∈ L.topologicalClosure, ρ.action a x ∈ L.topologicalClosure := by
    intro a
    obtain ⟨h, k, rfl⟩ := S.generate a
    change L.topologicalClosure ≤
      L.topologicalClosure.comap (ρ.action (S.left h * S.right k)).toLinearMap
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, v, hv, rfl⟩
      change ρ.action (S.left h * S.right k) (S.mul w v) ∈ L.topologicalClosure
      rw [S.mul_equivariant]
      exact L.le_topologicalClosure (Submodule.subset_span ⟨_, _, hinv k v hv, rfl⟩)
    · exact L.isClosed_topologicalClosure.preimage (ρ.action _).continuous
  rcases S.isIrreducible.2 L.topologicalClosure L.isClosed_topologicalClosure hL with h0 | h1
  · left
    refine (Submodule.eq_bot_iff N).mpr fun v hv => S.incl_injective ?_
    have hm : S.mul S.base v ∈ L.topologicalClosure :=
      L.le_topologicalClosure (Submodule.subset_span ⟨_, _, hv, rfl⟩)
    rw [h0, Submodule.mem_bot, S.mul_base] at hm
    rw [hm, map_zero]
  · right
    have : CompleteSpace N := hN.completeSpace_coe
    refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun u hu => ?_)
    apply S.incl_injective
    rw [map_zero, ← S.mul_base]
    have hker : L.topologicalClosure ≤ LinearMap.ker (innerSL ℂ (S.mul S.base u)).toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨w, v, hv, rfl⟩
        change ⟪S.mul S.base u, S.mul w v⟫_ℂ = 0
        rw [S.inner_mul, Submodule.inner_left_of_mem_orthogonal hv hu, mul_zero]
      · exact (innerSL ℂ (S.mul S.base u)).isClosed_ker
    have hx : S.mul S.base u ∈ L.topologicalClosure := by rw [h1]; trivial
    have := hker hx
    change ⟪S.mul S.base u, S.mul S.base u⟫_ℂ = 0 at this
    exact inner_self_eq_zero.mp this

/-- Suppose a nonzero bounded intertwiner from `τ` to `ρ` along `left` exists.
Then a nonzero bounded intertwiner into `ρ` along `right ∘ f` yields a nonzero
bounded intertwiner into `rep` along `f`. -/
theorem exists_intertwiner_rep {L : Type*} [Group L] (f : L →* K) {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (ξ : L →* (X →L[ℂ] X))
    (hocc : ∃ T : S.intertwiners, T.val ≠ 0)
    (D : boundedIntertwiners ξ (ρ.action.comp (S.right.comp f))) (hD : D.val ≠ 0) :
    ∃ D' : boundedIntertwiners ξ (S.rep.action.comp f), D'.val ≠ 0 := by
  have hmul (w : τ.Space) : S.mul w ∈ boundedIntertwiners (S.rep.action.comp f)
      (ρ.action.comp (S.right.comp f)) := fun l v => (S.mul_right (f l) w v).symm
  have hadj (w : τ.Space) := adjoint_mem_boundedIntertwiners (S.rep.action.comp f)
    (ρ.action.comp (S.right.comp f)) (fun l => S.isUnitary_rep (f l))
    (fun l => S.isUnitary (S.right (f l))) ⟨_, hmul w⟩
  have hcomp (w : τ.Space) : (S.mul w).adjoint.comp D.val ∈
      boundedIntertwiners ξ (S.rep.action.comp f) := fun l x => by
    change (S.mul w).adjoint (D.val (ξ l x)) = _
    rw [D.property l x]
    exact hadj w l (D.val x)
  by_contra! hall
  apply hD
  ext1 x
  have hker : (Submodule.span ℂ {z : ρ.Space | ∃ w v, z = S.mul w v}).topologicalClosure ≤
      LinearMap.ker (innerSL ℂ (D.val x)).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, v, rfl⟩
      change ⟪D.val x, S.mul w v⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have h0 := hall ⟨_, hcomp w⟩
      have h0x : (S.mul w).adjoint (D.val x) = 0 :=
        congrArg (fun U : X →L[ℂ] S.rep.Space => U x) h0
      rw [h0x, inner_zero_left]
    · exact (innerSL ℂ (D.val x)).isClosed_ker
  rw [S.dense_mul hocc] at hker
  have := hker (Submodule.mem_top : D.val x ∈ ⊤)
  change ⟪D.val x, D.val x⟫_ℂ = 0 at this
  exact inner_self_eq_zero.mp this

end FactorSplitting

end Splitting

/-! ### Finite products -/

section Product

variable {ι : Type x} {G : ι → Type u} [∀ i, Group (G i)]

namespace InsertIndex

variable [DecidableEq ι] {s : Finset ι} {a : ι}

variable (s a) in
/-- The point `a` of `insert a s`. -/
abbrev top : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩

variable (s a) in
/-- The inclusion of `s` into `insert a s`. -/
abbrev incl (i : ↥s) : ↥(insert a s) := ⟨i, Finset.mem_insert_of_mem i.2⟩

theorem incl_injective : Function.Injective (incl s a) := fun _ _ h =>
  Subtype.ext (Subtype.mk.inj h)

theorem incl_ne_top (ha : a ∉ s) (i : ↥s) : incl s a i ≠ top s a := by
  intro h
  have h' : (i : ι) = a := congrArg Subtype.val h
  exact ha (h' ▸ i.2)

theorem mem_cases (j : ↥(insert a s)) : j = top s a ∨ ∃ i, j = incl s a i := by
  obtain ⟨j, hj⟩ := j
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨j, h⟩, rfl⟩

/-- The restriction to `s` of a family on `insert a s`. -/
def restr {E : ↥(insert a s) → Type*} (y : ∀ j, E j) (i : ↥s) : E (incl s a i) :=
  y (incl s a i)

theorem restr_apply {E : ↥(insert a s) → Type*} (y : ∀ j, E j) (i : ↥s) :
    restr y i = y (incl s a i) := rfl

theorem restr_update_top [DecidableEq ↥(insert a s)] {E : ↥(insert a s) → Type*} (ha : a ∉ s)
    (y : ∀ j, E j) (u : E (top s a)) :
    restr (Function.update y (top s a) u) = restr y :=
  funext fun i => Function.update_of_ne (incl_ne_top ha i) _ _

theorem restr_update_incl [DecidableEq ↥(insert a s)] {E : ↥(insert a s) → Type*}
    (y : ∀ j, E j) (i : ↥s) (u : E (incl s a i)) :
    restr (Function.update y (incl s a i) u) = Function.update (restr y) i u :=
  Function.update_comp_eq_of_injective' y incl_injective i u

variable (a) in
/-- The extension by zero of a family on `s` to `insert a s`. -/
def fill {E : ι → Type*} [∀ i, Zero (E i)] (x : ∀ i : ↥s, E i) : ∀ j : ↥(insert a s), E j :=
  fun j => if h : (j : ι) ∈ s then x ⟨j, h⟩ else 0

theorem restr_fill {E : ι → Type*} [∀ i, Zero (E i)] (x : ∀ i : ↥s, E i) :
    restr (fill a x) = x :=
  funext fun i => dite_eq_left i.2

variable (s a) in
/-- The extension by `1` of an element of `∏ i ∈ s, G i` to `insert a s`. -/
def extend : (∀ i : ↥s, G i) →* ∀ j : ↥(insert a s), G j where
  toFun g j := if h : (j : ι) ∈ s then g ⟨j, h⟩ else 1
  map_one' := by
    funext j
    by_cases h : (j : ι) ∈ s <;> simp [h]
  map_mul' g g' := by
    funext j
    by_cases h : (j : ι) ∈ s <;> simp [h]

theorem extend_apply (g : ∀ i : ↥s, G i) (j : ↥(insert a s)) :
    extend s a g j = if h : (j : ι) ∈ s then g ⟨j, h⟩ else 1 := rfl

theorem extend_top (ha : a ∉ s) (g : ∀ i : ↥s, G i) : extend s a g (top s a) = 1 :=
  (extend_apply g (top s a)).trans (dite_eq_right ha)

theorem extend_incl (g : ∀ i : ↥s, G i) (i : ↥s) : extend s a g (incl s a i) = g i :=
  (extend_apply g (incl s a i)).trans (dite_eq_left i.2)

theorem continuous_extend [∀ i, TopologicalSpace (G i)] : Continuous (extend s a (G := G)) := by
  refine continuous_pi fun j => ?_
  by_cases h : (j : ι) ∈ s
  · exact (continuous_apply (⟨j, h⟩ : ↥s)).congr fun g =>
      ((extend_apply g j).trans (dite_eq_left h)).symm
  · exact continuous_const.congr fun g => ((extend_apply g j).trans (dite_eq_right h)).symm

theorem eq_mulSingle_mul_extend (ha : a ∉ s) (g : ∀ j : ↥(insert a s), G j) :
    g = MonoidHom.mulSingle (fun j : ↥(insert a s) => G j) (top s a) (g (top s a)) *
      extend s a (restr g) := by
  funext j
  rcases mem_cases j with rfl | ⟨i, rfl⟩
  · rw [Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, extend_top ha, mul_one]
  · rw [Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne (incl_ne_top ha i),
      extend_incl, one_mul, restr_apply]

theorem mulSingle_mul_extend_comm (ha : a ∉ s) (h : G (top s a)) (k : ∀ i : ↥s, G i) :
    MonoidHom.mulSingle (fun j : ↥(insert a s) => G j) (top s a) h * extend s a k =
      extend s a k * MonoidHom.mulSingle (fun j : ↥(insert a s) => G j) (top s a) h := by
  funext j
  rcases mem_cases j with rfl | ⟨i, rfl⟩
  · rw [Pi.mul_apply, Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same,
      extend_top ha, mul_one, one_mul]
  · rw [Pi.mul_apply, Pi.mul_apply, MonoidHom.mulSingle_apply,
      Pi.mulSingle_eq_of_ne (incl_ne_top ha i), one_mul, mul_one]

theorem extend_mulSingle (ha : a ∉ s) (i : ↥s) (h : G i) :
    extend s a (MonoidHom.mulSingle (fun i : ↥s => G i) i h) =
      MonoidHom.mulSingle (fun j : ↥(insert a s) => G j) (incl s a i) h := by
  funext j
  rcases mem_cases j with rfl | ⟨i', rfl⟩
  · exact (extend_top ha _).trans (Pi.mulSingle_eq_of_ne (M := fun j : ↥(insert a s) => G j)
      (incl_ne_top ha i).symm h).symm
  · refine (extend_incl _ i').trans ?_
    by_cases hi : i' = i
    · subst hi
      exact (Pi.mulSingle_eq_same (M := fun i : ↥s => G i) i' h).trans
        (Pi.mulSingle_eq_same (M := fun j : ↥(insert a s) => G j) (incl s a i') h).symm
    · exact (Pi.mulSingle_eq_of_ne (M := fun i : ↥s => G i) hi h).trans
        (Pi.mulSingle_eq_of_ne (M := fun j : ↥(insert a s) => G j)
          (fun h' => hi (incl_injective h')) h).symm

theorem prod_insert_subtype (ha : a ∉ s) (F : ↥(insert a s) → ℂ) :
    ∏ j, F j = F (top s a) * ∏ i : ↥s, F (incl s a i) := by
  have hinj : Set.InjOn (incl s a) (s.attach : Set ↥s) := fun x _ y _ h => incl_injective h
  have hnot : top s a ∉ s.attach.image (incl s a) := fun h => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact incl_ne_top ha x hx
  have hu : (Finset.univ : Finset ↥(insert a s)) = insert (top s a) (s.attach.image (incl s a)) :=
    (Finset.univ_eq_attach _).trans (Finset.attach_insert (s := s) (a := a))
  rw [hu, Finset.prod_insert hnot, Finset.prod_image hinj, Finset.univ_eq_attach]

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `y ↦ Φ (y a) (Ψ (y|s))`, a continuous multilinear map on the factors indexed by
`insert a s`. -/
def combine (ha : a ∉ s) (Φ : E a →L[ℂ] F →L[ℂ] V)
    (Ψ : ContinuousMultilinearMap ℂ (fun i : ↥s => E i) F) :
    ContinuousMultilinearMap ℂ (fun j : ↥(insert a s) => E j) V where
  toFun y := Φ (y (top s a)) (Ψ (restr y))
  map_update_add' y j u u' := by
    rcases mem_cases j with rfl | ⟨i, rfl⟩
    · simp only [Function.update_self, restr_update_top ha, map_add,
        add_apply]
    · simp only [Function.update_of_ne (incl_ne_top ha i).symm, restr_update_incl,
        Ψ.map_update_add, map_add]
  map_update_smul' y j c u := by
    rcases mem_cases j with rfl | ⟨i, rfl⟩
    · simp only [Function.update_self, restr_update_top ha, map_smul,
        smul_apply]
    · simp only [Function.update_of_ne (incl_ne_top ha i).symm, restr_update_incl,
        Ψ.map_update_smul, map_smul]
  cont := by
    have h1 : Continuous fun y : (∀ j : ↥(insert a s), E j) => Ψ (restr y) :=
      (ContinuousMultilinearMap.coe_continuous Ψ).comp (continuous_pi fun i => continuous_apply _)
    exact Φ.continuous₂.comp₂ (continuous_apply (top s a)) h1

theorem combine_apply (ha : a ∉ s) (Φ : E a →L[ℂ] F →L[ℂ] V)
    (Ψ : ContinuousMultilinearMap ℂ (fun i : ↥s => E i) F) (y : ∀ j : ↥(insert a s), E j) :
    combine ha Φ Ψ y = Φ (y (top s a)) (Ψ (restr y)) := rfl

end InsertIndex

variable [∀ i, TopologicalSpace (G i)]

/-- Every `τ i` occurs in the restriction of `π` to the `i`-th factor: there is a nonzero
bounded intertwiner from `τ i` to `π ∘ Pi.mulSingle i`. -/
def FactorsOccur [DecidableEq ι] (π : HilbertRepresentation.{max u x, w} (∀ i, G i))
    (τ : ∀ i, HilbertRepresentation.{u, v} (G i)) : Prop :=
  ∀ i, ∃ T : boundedIntertwiners (τ i).action (π.action.comp (MonoidHom.mulSingle G i)),
    T.val ≠ 0


open InsertIndex in
theorem isTensorProduct_empty [DecidableEq ι] (τ : ∀ i, HilbertRepresentation.{u, v} (G i))
    (ρ : HilbertRepresentation.{max u x, w} (∀ i : ↥(∅ : Finset ι), G i))
    (hρi : ρ.IsIrreducible) : IsTensorProduct ρ (fun i : ↥(∅ : Finset ι) => τ i) := by
  have : Nontrivial ρ.Space := hρi.1
  have : IsEmpty ↥(∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : ρ.Space)
  set e : ρ.Space := (‖x₀‖⁻¹ : ℂ) • x₀ with he
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm hx₀
  have hact : ∀ g x, ρ.action g x = x := fun g x => by simp [Subsingleton.elim g 1]
  have : FiniteDimensional ℂ (Submodule.span ℂ {e}) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e)
  have htop : Submodule.span ℂ {e} = ⊤ := by
    rcases hρi.2 (Submodule.span ℂ {e}) (Submodule.span ℂ {e}).closed_of_finiteDimensional
      (fun g x hx => by rwa [hact]) with h | h
    · exfalso
      have hm : e ∈ Submodule.span ℂ {e} := Submodule.mem_span_singleton_self e
      rw [h, Submodule.mem_bot] at hm
      rw [hm, norm_zero] at he1
      exact zero_ne_one he1
    · exact h
  refine ⟨{
    map := ContinuousMultilinearMap.constOfIsEmpty ℂ _ e
    map_action := ?_
    inner_map := ?_
    dense_span := ?_ }⟩
  · intro g y
    exact hact g e
  · intro y z
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    change ⟪e, e⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, he1]
  · have hle : Submodule.span ℂ {e} ≤ Submodule.span ℂ (Set.range
        (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun i : ↥(∅ : Finset ι) => (τ i).Space) e)) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨fun i => isEmptyElim i, rfl⟩)
    rw [htop, top_le_iff] at hle
    rw [hle, Submodule.top_coe]
    exact dense_univ

open InsertIndex in
theorem isTensorProduct_insert [DecidableEq ι] (τ : ∀ i, HilbertRepresentation.{u, v} (G i))
    (hτu : ∀ i, (τ i).IsUnitary) (hτi : ∀ i, (τ i).IsIrreducible) {a : ι} {s : Finset ι}
    (ha : a ∉ s)
    (ih : ∀ ρ : HilbertRepresentation.{max u x, w} (∀ i : ↥s, G i), ρ.IsUnitary →
      ρ.IsIrreducible → FactorsOccur ρ (fun i : ↥s => τ i) →
        IsTensorProduct ρ (fun i : ↥s => τ i))
    (ρ : HilbertRepresentation.{max u x, w} (∀ j : ↥(insert a s), G j)) (hρu : ρ.IsUnitary)
    (hρi : ρ.IsIrreducible) (hocc : FactorsOccur ρ (fun j : ↥(insert a s) => τ j)) :
    IsTensorProduct ρ (fun j : ↥(insert a s) => τ j) := by
  have : Nontrivial (τ a).Space := (hτi a).1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : (τ a).Space)
  let S : FactorSplitting ρ (τ a) (∀ i : ↥s, G i) :=
    { left := MonoidHom.mulSingle (fun j : ↥(insert a s) => G j) (top s a)
      right := extend s a
      continuous_right := continuous_extend
      commute := mulSingle_mul_extend_comm ha
      generate := fun g => ⟨g (top s a), restr g, eq_mulSingle_mul_extend ha g⟩
      isUnitary := hρu
      isIrreducible := hρi
      isUnitary_left := hτu a
      isIrreducible_left := hτi a
      base := (‖x₀‖⁻¹ : ℂ) • x₀
      norm_base := norm_smul_inv_norm hx₀ }
  have hocc_top : ∃ T : S.intertwiners, T.val ≠ 0 := hocc (top s a)
  have hocc' : FactorsOccur S.rep (fun i : ↥s => τ i) := fun i => by
    obtain ⟨D, hD⟩ := hocc (incl s a i)
    have hD' : D.val ∈ boundedIntertwiners (τ i).action
        (ρ.action.comp (S.right.comp (MonoidHom.mulSingle (fun i : ↥s => G i) i))) :=
      fun g z => by
        have h1 := D.property g z
        change D.val ((τ i).action g z) =
          ρ.action (extend s a (MonoidHom.mulSingle (fun i : ↥s => G i) i g)) (D.val z)
        rw [extend_mulSingle ha]
        exact h1
    exact S.exists_intertwiner_rep _ _ hocc_top ⟨D.val, hD'⟩ hD
  obtain ⟨R'⟩ := ih S.rep S.isUnitary_rep (S.isIrreducible_rep hocc_top) hocc'
  set Φ := combine (E := fun i => (τ i).Space) ha S.mul R'.map with hΦ
  refine ⟨{
    map := Φ
    map_action := ?_
    inner_map := ?_
    dense_span := ?_ }⟩
  · intro g y
    have hg := eq_mulSingle_mul_extend ha g
    have h1 := S.mul_equivariant (g (top s a)) (restr g) (y (top s a)) (R'.map (restr y))
    rw [R'.map_action] at h1
    exact (congrArg (fun b => ρ.action b (Φ y)) hg).trans h1
  · intro y z
    refine (S.inner_mul (y (top s a)) (z (top s a)) (R'.map (restr y))
      (R'.map (restr z))).trans ?_
    rw [R'.inner_map]
    exact (prod_insert_subtype ha (fun j => ⟪y j, z j⟫_ℂ)).symm
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    set L := Submodule.span ℂ (Set.range Φ) with hL
    set M := L.topologicalClosure with hM
    have hmem : ∀ w v, S.mul w v ∈ M := by
      intro w
      let C := M.comap (S.mul w).toLinearMap
      have hC : IsClosed (C : Set S.rep.Space) :=
        L.isClosed_topologicalClosure.preimage (S.mul w).continuous
      have hCtop := R'.eq_top_of_map_mem C hC fun x => by
        change S.mul w (R'.map x) ∈ M
        refine L.le_topologicalClosure (Submodule.subset_span
          ⟨Function.update (fill (E := fun i => (τ i).Space) a x) (top s a) w, ?_⟩)
        change S.mul (Function.update (fill (E := fun i => (τ i).Space) a x) (top s a) w (top s a))
          (R'.map (restr (Function.update (fill (E := fun i => (τ i).Space) a x) (top s a) w))) =
            S.mul w (R'.map x)
        rw [Function.update_self, restr_update_top ha, restr_fill]
      intro v
      have hv : v ∈ C := hCtop ▸ Submodule.mem_top
      exact hv
    refine eq_top_iff.mpr ?_
    rw [← S.dense_mul hocc_top]
    apply Submodule.topologicalClosure_minimal
    · exact Submodule.span_le.mpr (by rintro _ ⟨w, v, rfl⟩; exact hmem w v)
    · exact L.isClosed_topologicalClosure

theorem isTensorProduct_finset [DecidableEq ι] (τ : ∀ i, HilbertRepresentation.{u, v} (G i))
    (hτu : ∀ i, (τ i).IsUnitary) (hτi : ∀ i, (τ i).IsIrreducible) (s : Finset ι) :
    ∀ ρ : HilbertRepresentation.{max u x, w} (∀ i : ↥s, G i), ρ.IsUnitary → ρ.IsIrreducible →
      FactorsOccur ρ (fun i : ↥s => τ i) → IsTensorProduct ρ (fun i : ↥s => τ i) := by
  induction s using Finset.induction_on with
  | empty => exact fun ρ _ hρi _ => isTensorProduct_empty τ ρ hρi
  | @insert a s ha ih => exact isTensorProduct_insert τ hτu hτi ha ih

/-! ### From `Finset.univ` to the index type -/

omit [∀ i, TopologicalSpace (G i)] in
/-- The identification of `∏ i ∈ univ, G i` with `∏ i, G i`. -/
def fromUniv [Fintype ι] : (∀ i : ↥(Finset.univ : Finset ι), G i) →* ∀ i, G i where
  toFun g i := g ⟨i, Finset.mem_univ i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_fromUniv [Fintype ι] :
    Continuous (fromUniv (G := G)) :=
  continuous_pi fun _ => continuous_apply _

omit [∀ i, TopologicalSpace (G i)] in
theorem fromUniv_mulSingle [Fintype ι] [DecidableEq ι] (i : ↥(Finset.univ : Finset ι))
    (h : G i) :
    fromUniv (MonoidHom.mulSingle (fun i : ↥(Finset.univ : Finset ι) => G i) i h) =
      MonoidHom.mulSingle G i h := by
  funext k
  by_cases hk : k = (i : ι)
  · subst hk
    exact (Pi.mulSingle_eq_same (M := fun i : ↥(Finset.univ : Finset ι) => G i) i h).trans
      (Pi.mulSingle_eq_same (M := G) (i : ι) h).symm
  · exact (Pi.mulSingle_eq_of_ne (M := fun i : ↥(Finset.univ : Finset ι) => G i)
      (show (⟨k, Finset.mem_univ k⟩ : ↥(Finset.univ : Finset ι)) ≠ i from
        fun h' => hk (congrArg Subtype.val h')) h).trans
      (Pi.mulSingle_eq_of_ne (M := G) hk h).symm

/-- A continuous multilinear map on the factors indexed by `Finset.univ`, viewed as a
continuous multilinear map on the factors indexed by the type itself. -/
def univMap [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ψ : ContinuousMultilinearMap ℂ (fun i : ↥(Finset.univ : Finset ι) => E i) V) :
    ContinuousMultilinearMap ℂ E V where
  toFun y := Ψ fun i => y i
  map_update_add' y j u u' := by
    have h : ∀ v : E j, (fun i : ↥(Finset.univ : Finset ι) => Function.update y j v i) =
        Function.update (fun i : ↥(Finset.univ : Finset ι) => y i) ⟨j, Finset.mem_univ j⟩ v :=
      fun v => Function.update_comp_eq_of_injective' y Subtype.val_injective
        ⟨j, Finset.mem_univ j⟩ v
    change Ψ (fun i : ↥(Finset.univ : Finset ι) => Function.update y j (u + u') i) =
      Ψ (fun i : ↥(Finset.univ : Finset ι) => Function.update y j u i) +
        Ψ (fun i : ↥(Finset.univ : Finset ι) => Function.update y j u' i)
    rw [h, h, h, Ψ.map_update_add]
  map_update_smul' y j c u := by
    have h : ∀ v : E j, (fun i : ↥(Finset.univ : Finset ι) => Function.update y j v i) =
        Function.update (fun i : ↥(Finset.univ : Finset ι) => y i) ⟨j, Finset.mem_univ j⟩ v :=
      fun v => Function.update_comp_eq_of_injective' y Subtype.val_injective
        ⟨j, Finset.mem_univ j⟩ v
    change Ψ (fun i : ↥(Finset.univ : Finset ι) => Function.update y j (c • u) i) =
      c • Ψ (fun i : ↥(Finset.univ : Finset ι) => Function.update y j u i)
    rw [h, h, Ψ.map_update_smul]
  cont := Ψ.coe_continuous.comp (continuous_pi fun i => continuous_apply _)

theorem univMap_apply [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ψ : ContinuousMultilinearMap ℂ (fun i : ↥(Finset.univ : Finset ι) => E i) V)
    (y : ∀ i, E i) : univMap Ψ y = Ψ fun i => y i := rfl

/-- **Tensor factorization, given the factors.** Let `π` be an irreducible unitary
representation of a finite product `∏ i, G i` and let `τ i` be irreducible unitary
representations of the factors such that each `τ i` occurs in the restriction of `π` to the
`i`-th factor. Then `π` is the completed tensor product of the `τ i`. -/
theorem isTensorProduct_of_factorsOccur [Fintype ι] [DecidableEq ι]
    (π : HilbertRepresentation.{max u x, w} (∀ i, G i)) (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) (τ : ∀ i, HilbertRepresentation.{u, v} (G i))
    (hτu : ∀ i, (τ i).IsUnitary) (hτi : ∀ i, (τ i).IsIrreducible) (hocc : FactorsOccur π τ) :
    IsTensorProduct π τ := by
  let ρ : HilbertRepresentation.{max u x, w} (∀ i : ↥(Finset.univ : Finset ι), G i) :=
    π.restrictHom fromUniv continuous_fromUniv
  have hρu : ρ.IsUnitary := fun k => hπu (fromUniv k)
  have hρi : ρ.IsIrreducible :=
    ⟨hπi.1, fun N hN hinv => hπi.2 N hN fun g x hx => hinv (fun i => g i) x hx⟩
  have hocc' : FactorsOccur ρ (fun i : ↥(Finset.univ : Finset ι) => τ i) := fun i => by
    obtain ⟨D, hD⟩ := hocc i
    refine ⟨⟨D.val, fun g z => ?_⟩, hD⟩
    change D.val ((τ i).action g z) =
      π.action (fromUniv (MonoidHom.mulSingle (fun i : ↥(Finset.univ : Finset ι) => G i) i g))
        (D.val z)
    rw [fromUniv_mulSingle]
    exact D.property g z
  obtain ⟨R'⟩ := isTensorProduct_finset τ hτu hτi Finset.univ ρ hρu hρi hocc'
  refine ⟨{
    map := univMap R'.map
    map_action := fun g y => R'.map_action (fun i => g i) (fun i => y i)
    inner_map := fun y z => (R'.inner_map (fun i => y i) (fun i => z i)).trans
      (Finset.prod_coe_sort Finset.univ fun i => ⟪y i, z i⟫_ℂ)
    dense_span := R'.dense_span.mono (Submodule.span_mono ?_) }⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i => x ⟨i, Finset.mem_univ i⟩, rfl⟩

/-! ### Existence of the factors -/

/-- The restriction of an irreducible unitary representation of `∏ i, G i` to the `i`-th
factor is primary: an operator commuting with the factor and with its commutant commutes with
the whole product, hence is scalar. -/
theorem isPrimary_comp_mulSingle [DecidableEq ι]
    (π : HilbertRepresentation.{max u x, w} (∀ i, G i)) (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) (i : ι) :
    Langlands.Analysis.IsPrimaryRepresentation (π.action.comp (MonoidHom.mulSingle G i)) := by
  intro T hT hcent
  refine exists_eq_scalar_of_unitary_commute π.action hπu hπi T fun g => ?_
  have hg : g = MonoidHom.mulSingle G i (g i) * Function.update g i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
  have hc : ∀ h : G i, Commute (MonoidHom.mulSingle G i h) (Function.update g i 1) := by
    intro h
    show MonoidHom.mulSingle G i h * Function.update g i 1 =
      Function.update g i 1 * MonoidHom.mulSingle G i h
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
  rw [hg, map_mul]
  exact (hT (g i)).mul_right (hcent _ fun h => ((hc h).symm).map π.action)

/-- **Tensor factorization, existence.** If every factor `G i` has the property that its
primary unitary representations on Hilbert spaces in the universe of `π.Space` contain
irreducible subrepresentations, then every irreducible unitary representation of the finite
product `∏ i, G i` is the completed tensor product of irreducible unitary representations of
the factors. -/
theorem exists_isTensorProduct [Fintype ι] [DecidableEq ι]
    (hI : ∀ i, Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{w} (G i))
    (π : HilbertRepresentation.{max u x, w} (∀ i, G i)) (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) :
    ∃ τ : ∀ i, HilbertRepresentation.{u, w} (G i), (∀ i, (τ i).IsUnitary) ∧
      (∀ i, (τ i).IsIrreducible) ∧ IsTensorProduct π τ := by
  have : Nontrivial π.Space := hπi.1
  let σ : ∀ i, HilbertRepresentation.{u, w} (G i) := fun i =>
    π.restrictHom (MonoidHom.mulSingle G i) (continuous_mulSingle i)
  have hW : ∀ i, ∃ W : Submodule ℂ π.Space,
      Langlands.Analysis.IsIrreducibleInvariantSubspace (σ i).action W := fun i =>
    hI i π.Space (σ i).action (fun g x y => hπu _ x y)
      (fun x => (σ i).continuous_action.comp (continuous_id.prodMk continuous_const))
      (isPrimary_comp_mulSingle π hπu hπi i)
  choose W hW using hW
  let τ : ∀ i, HilbertRepresentation.{u, w} (G i) := fun i =>
    (σ i).invariantSubrepresentation (W i) (hW i).2.1 (hW i).2.2.1
  have hτu : ∀ i, (τ i).IsUnitary := fun i =>
    (σ i).isUnitary_invariantSubrepresentation (W i) (hW i).2.1 (hW i).2.2.1 fun g x y => hπu _ x y
  have hτi : ∀ i, (τ i).IsIrreducible := fun i =>
    (σ i).isIrreducible_invariantSubrepresentation (W i) (hW i).2.1 (hW i).2.2.1 (hW i)
  have hocc : FactorsOccur π τ := fun i => by
    refine ⟨⟨(W i).subtypeL, fun g x => rfl⟩, fun h => (hW i).1 ?_⟩
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    exact congrArg (fun T : (τ i).Space →L[ℂ] π.Space => T ⟨x, hx⟩) h
  exact ⟨τ, hτu, hτi, isTensorProduct_of_factorsOccur π hπu hπi τ hτu hτi hocc⟩

open MeasureTheory Langlands.Archimedean in
/-- Primary unitary representations of a real reductive group on Hilbert spaces contain
irreducible subrepresentations: the Cartan fixed subgroup is the unitary preimage of a
star-closed polar matrix realization, so the isotypic polynomial identities hold for every
Haar measure. -/
theorem _root_.Langlands.RealReductive.RealReductiveGroup.primaryRepresentationsHaveIrreducibleSubspace.{uG, uE}
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {H : Type uG} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (R : RealReductiveGroup 𝔸 H) :
    Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{uE} H := by
  let : NormedRing 𝔸 := moduleNormedRing 𝔸
  let : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
  let : T2Space H := R.isEmbedding_complexMatrixRealization.t2Space
  let : SecondCountableTopology
      (Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℂ) :=
    inferInstanceAs
      (SecondCountableTopology (Fin (Module.finrank ℝ 𝔸) → Fin (Module.finrank ℝ 𝔸) → ℂ))
  let : SecondCountableTopology H :=
    R.isEmbedding_complexMatrixRealization.secondCountableTopology
  let : ChartedSpace R.lieAlgebra H := R.expChartedSpace
  let : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace R.lieAlgebra H
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hPI := hasIsotypicPolynomialIdentities_of_isStarPolar R.complexMatrixRealization
    R.isEmbedding_complexMatrixRealization R.isStarPolar_complexMatrixRealization
  exact Langlands.isotypicPolynomialIdentityPrimaryOccurrence.{uG, uE} H Measure.haar _ hPI.1
    (hPI.2 _)

/-- **Tensor factorization for finite products of real reductive groups, existence.** -/
theorem exists_isTensorProduct_of_realReductive [Fintype ι] [DecidableEq ι]
    [∀ i, IsTopologicalGroup (G i)] {𝔸 : ι → Type*} [∀ i, Ring (𝔸 i)] [∀ i, Algebra ℝ (𝔸 i)]
    [∀ i, FiniteDimensional ℝ (𝔸 i)] [∀ i, TopologicalSpace (𝔸 i)]
    [∀ i, IsModuleTopology ℝ (𝔸 i)] (R : ∀ i, RealReductiveGroup (𝔸 i) (G i))
    (π : HilbertRepresentation.{max u x, w} (∀ i, G i)) (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) :
    ∃ τ : ∀ i, HilbertRepresentation.{u, w} (G i), (∀ i, (τ i).IsUnitary) ∧
      (∀ i, (τ i).IsIrreducible) ∧ IsTensorProduct π τ :=
  exists_isTensorProduct (fun i => (R i).primaryRepresentationsHaveIrreducibleSubspace) π hπu
    hπi

/-! ### Uniqueness of the factors -/

namespace TensorRealization

variable [Fintype ι] [DecidableEq ι] {π : HilbertRepresentation.{max u x, w} (∀ i, G i)}
  {τ : ∀ i, HilbertRepresentation.{u, v} (G i)}

/-- A slice is a bounded intertwiner from `τ i` to the restriction of `π` to the `i`-th
factor. -/
theorem slice_mem_boundedIntertwiners (R : TensorRealization π τ) (y : ∀ j, (τ j).Space)
    (i : ι) :
    R.slice y i ∈ boundedIntertwiners (τ i).action (π.action.comp (MonoidHom.mulSingle G i)) :=
  fun g z => (R.slice_action y i g z).symm

/-- The ranges of the bounded intertwiners from `τ i` to the restriction of `π` to the
`i`-th factor span a dense subspace. -/
theorem closure_span_intertwiners_eq_top (R : TensorRealization π τ) (i : ι) :
    (Submodule.span ℂ {z : π.Space | ∃ (T : boundedIntertwiners (τ i).action
      (π.action.comp (MonoidHom.mulSingle G i))) (x : (τ i).Space), z = T.val x}).topologicalClosure
      = ⊤ := by
  have h1 : Submodule.span ℂ (Set.range R.map) ≤ Submodule.span ℂ {z : π.Space |
      ∃ (T : boundedIntertwiners (τ i).action (π.action.comp (MonoidHom.mulSingle G i)))
        (x : (τ i).Space), z = T.val x} := by
    rw [← R.span_slices i]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
    exact ⟨⟨R.slice y i, R.slice_mem_boundedIntertwiners y i⟩, z, rfl⟩
  have h2 : (Submodule.span ℂ (Set.range R.map)).topologicalClosure = ⊤ :=
    (Submodule.dense_iff_topologicalClosure_eq_top).mp R.dense_span
  exact eq_top_iff.mpr (h2 ▸ Submodule.topologicalClosure_mono h1)

/-- **Tensor factorization, uniqueness.** Two realizations of an irreducible unitary `π` as
completed tensor products of unitary representations of the factors have unitarily
equivalent factors. -/
theorem exists_linearIsometryEquiv_factor {τ' : ∀ i, HilbertRepresentation.{u, v'} (G i)}
    (R : TensorRealization π τ) (R' : TensorRealization π τ') (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) (hτu : ∀ i, (τ i).IsUnitary) (hτ'u : ∀ i, (τ' i).IsUnitary)
    (i : ι) :
    ∃ U : (τ' i).Space ≃ₗᵢ[ℂ] (τ i).Space,
      ∀ g x, U ((τ' i).action g x) = (τ i).action g (U x) := by
  have : Nontrivial π.Space := hπi.1
  have hfac (j : ι) : ∃ w : (τ' j).Space, w ≠ 0 := by
    have := R'.nontrivial_factor j
    exact exists_ne 0
  choose y hy using hfac
  refine Langlands.TraceFormula.RestrictedTensor.unitary_isotypy
    (π.action.comp (MonoidHom.mulSingle G i)) (τ i).action (τ' i).action
    (fun g x y => hπu _ x y) (hτu i) (hτ'u i) (R.isIrreducible_factor hπi i)
    (R'.isIrreducible_factor hπi i) (R.closure_span_intertwiners_eq_top i)
    ⟨R'.slice y i, R'.slice_mem_boundedIntertwiners y i⟩ fun h => hy i ?_
  apply R'.slice_injective hy i
  rw [map_zero]
  exact congrArg (fun T : (τ' i).Space →L[ℂ] π.Space => T (y i)) h

/-- The factors of two tensor realizations of an irreducible unitary representation are
equivalent. -/
theorem isEquivalent_factor {τ' : ∀ i, HilbertRepresentation.{u, v'} (G i)}
    (R : TensorRealization π τ) (R' : TensorRealization π τ') (hπu : π.IsUnitary)
    (hπi : π.IsIrreducible) (hτu : ∀ i, (τ i).IsUnitary) (hτ'u : ∀ i, (τ' i).IsUnitary)
    (i : ι) : (τ i).IsEquivalent (τ' i) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_factor R R' hπu hπi hτu hτ'u i
  refine ⟨U.symm.toContinuousLinearEquiv, fun g x => U.injective ?_⟩
  change U (U.symm ((τ i).action g x)) = U ((τ' i).action g (U.symm x))
  rw [hU, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

end TensorRealization

end Product

end Langlands.RealReductive.HilbertRepresentation
