import Langlands.Representation.RealReductive.SubquotientGlobalizationStatement
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.Archimedean.GKModuleTransport
import Langlands.Representation.Archimedean.RealGKSubmodule

/-!
# Proof of `SubquotientGlobalizationStatement`

For closed `G`-invariant subspaces `B ≤ A` of a Hilbert representation `π`, the space `A ⊓ Bᗮ`
carries the representation `x ↦ P (π(g) x)`, with `P` the orthogonal projection onto `Bᗮ`
(`HilbertRepresentation.subquotient`); it realizes the quotient `A / B`. When `K` acts by operators
preserving the inner product, `P` commutes with `K`, and `K` acts on `A ⊓ Bᗮ` as in `π`.

For the statement, `A` and `B` are the closures of `i(W)` and `i(ker q)` in the space of `π`
(Wallach 1988, 3.4.10–3.4.12, printed pp. 85–86); `x ↦ P x` maps `i(W)` onto the Harish-Chandra
space of the subquotient with kernel `i(ker q)`, and the `(𝔤_ℂ, K)`-module `X` is transported to it.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

namespace HilbertRepresentation

section Subquotient

variable {G : Type v} [Group G] [TopologicalSpace G] (π : HilbertRepresentation.{v, w} G)
  (B : Submodule ℂ π.Space) [B.HasOrthogonalProjection]

/-- With `P` the orthogonal projection onto `Bᗮ`, the vector `y - P y` lies in `B`. -/
theorem sub_starProjection_orthogonal_mem (y : π.Space) : y - Bᗮ.starProjection y ∈ B := by
  have h := Bᗮ.sub_starProjection_mem_orthogonal y
  rwa [Submodule.orthogonal_orthogonal] at h

/-- If `B` is invariant, the orthogonal projection `P` onto `Bᗮ` satisfies
`P π(g) P = P π(g)`. -/
theorem starProjection_action_starProjection
    (hB : ∀ (g : G), ∀ x ∈ B, π.action g x ∈ B) (g : G) (y : π.Space) :
    Bᗮ.starProjection (π.action g (Bᗮ.starProjection y)) =
      Bᗮ.starProjection (π.action g y) := by
  have h : π.action g y = π.action g (Bᗮ.starProjection y) +
      π.action g (y - Bᗮ.starProjection y) := by
    rw [← map_add, add_sub_cancel]
  rw [h, map_add, Submodule.starProjection_orthogonal_apply_eq_zero
    (hB g _ (sub_starProjection_orthogonal_mem π B y)), add_zero]

variable (A : Submodule ℂ π.Space)

/-- For `B ≤ A`, the orthogonal projection onto `Bᗮ` maps `A` into `A ⊓ Bᗮ`. -/
theorem starProjection_orthogonal_mem_inf (hBA : B ≤ A) {y : π.Space} (hy : y ∈ A) :
    Bᗮ.starProjection y ∈ A ⊓ Bᗮ := by
  refine ⟨?_, Bᗮ.starProjection_apply_mem y⟩
  have h := A.sub_mem hy (hBA (sub_starProjection_orthogonal_mem π B y))
  rwa [sub_sub_cancel] at h

variable (hBA : B ≤ A) (hA : ∀ (g : G), ∀ x ∈ A, π.action g x ∈ A)
  (hB : ∀ (g : G), ∀ x ∈ B, π.action g x ∈ B)

/-- The action `x ↦ P (π(g) x)` on `A ⊓ Bᗮ`, with `P` the orthogonal projection onto `Bᗮ`. It
realizes the action of `G` on the quotient `A / B`. -/
def subquotientAction :
    G →* ((A ⊓ Bᗮ : Submodule ℂ π.Space) →L[ℂ] (A ⊓ Bᗮ : Submodule ℂ π.Space)) where
  toFun g := ((Bᗮ.starProjection.comp (π.action g)).comp (A ⊓ Bᗮ).subtypeL).codRestrict
    (A ⊓ Bᗮ) fun x => starProjection_orthogonal_mem_inf π B A hBA (hA g x x.2.1)
  map_one' := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change Bᗮ.starProjection (π.action 1 x) = x
    rw [map_one, one_apply_eq_self, Submodule.starProjection_eq_self_iff]
    exact x.2.2
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change Bᗮ.starProjection (π.action (g * h) x) =
      Bᗮ.starProjection (π.action g (Bᗮ.starProjection (π.action h x)))
    rw [starProjection_action_starProjection π B hB, map_mul, mul_apply_eq_comp]

/-- The operator of `g` in `subquotientAction` sends `x` to `P (π(g) x)`. -/
theorem coe_subquotientAction (g : G) (x : (A ⊓ Bᗮ : Submodule ℂ π.Space)) :
    (subquotientAction π B A hBA hA hB g x : π.Space) = Bᗮ.starProjection (π.action g x) :=
  rfl

/-- The Hilbert representation of `G` on `A ⊓ Bᗮ` by `x ↦ P (π(g) x)`, for closed invariant
subspaces `B ≤ A` and `P` the orthogonal projection onto `Bᗮ`: a realization of the quotient
representation on `A / B`. -/
def subquotient (hAc : IsClosed (A : Set π.Space)) : HilbertRepresentation.{v, w} G where
  Space := (A ⊓ Bᗮ : Submodule ℂ π.Space)
  completeSpace := by
    have h : IsClosed (((A ⊓ Bᗮ : Submodule ℂ π.Space)) : Set π.Space) := by
      rw [Submodule.coe_inf]
      exact hAc.inter (Submodule.isClosed_orthogonal B)
    exact h.completeSpace_coe
  action := subquotientAction π B A hBA hA hB
  continuous_action := by
    change Continuous fun p : G × (A ⊓ Bᗮ : Submodule ℂ π.Space) =>
      subquotientAction π B A hBA hA hB p.1 p.2
    refine continuous_induced_rng.2 ?_
    exact Bᗮ.starProjection.continuous.comp (π.continuous_action.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))


section Compact

variable (K : Subgroup G)
  (hK : ∀ (k : K) (x y : π.Space), ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
include hB hK

omit [B.HasOrthogonalProjection] in
/-- If `K` acts by operators preserving the inner product and `B` is invariant, then `K`
preserves `Bᗮ`. -/
theorem action_mem_orthogonal (k : K) {x : π.Space} (hx : x ∈ Bᗮ) :
    π.action (k : G) x ∈ Bᗮ := by
  rw [Submodule.mem_orthogonal]
  intro b hb
  have hb' : π.action ((k⁻¹ : K) : G) b ∈ B := hB _ b hb
  have hkb : π.action (k : G) (π.action ((k⁻¹ : K) : G) b) = b := by
    rw [← mul_apply_eq_comp, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
      one_apply_eq_self]
  rw [← hkb, hK]
  exact Submodule.inner_right_of_mem_orthogonal hb' hx

/-- The orthogonal projection onto `Bᗮ` commutes with the operators of `K`. -/
theorem starProjection_action_compact (k : K) (y : π.Space) :
    Bᗮ.starProjection (π.action (k : G) y) = π.action (k : G) (Bᗮ.starProjection y) := by
  have h : π.action (k : G) y = π.action (k : G) (Bᗮ.starProjection y) +
      π.action (k : G) (y - Bᗮ.starProjection y) := by
    rw [← map_add, add_sub_cancel]
  rw [h, map_add, Submodule.starProjection_orthogonal_apply_eq_zero
    (hB _ _ (sub_starProjection_orthogonal_mem π B y)), add_zero,
    Submodule.starProjection_eq_self_iff]
  exact action_mem_orthogonal π B hB K hK k (Bᗮ.starProjection_apply_mem y)

/-- On `A ⊓ Bᗮ`, the operators of `K` in `subquotientAction` are those of `π`. -/
theorem coe_subquotientAction_compact (k : K) (x : (A ⊓ Bᗮ : Submodule ℂ π.Space)) :
    (subquotientAction π B A hBA hA hB (k : G) x : π.Space) = π.action (k : G) x := by
  rw [coe_subquotientAction, Submodule.starProjection_eq_self_iff]
  exact action_mem_orthogonal π B hB K hK k x.2.2

end Compact

end Subquotient

end HilbertRepresentation

section FiniteDimensional

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The span of the image of a family under a linear map is the image of its span. -/
theorem span_range_comp_eq_map (f : M →ₗ[ℂ] N) (a : ι → M) :
    Submodule.span ℂ (Set.range fun j => f (a j)) = (Submodule.span ℂ (Set.range a)).map f := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- A linear image of a family with finite-dimensional span has finite-dimensional span. -/
theorem finiteDimensional_span_range_comp (f : M →ₗ[ℂ] N) (a : ι → M)
    (h : FiniteDimensional ℂ (Submodule.span ℂ (Set.range a))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => f (a j))) := by
  rw [span_range_comp_eq_map]
  infer_instance

/-- Under an injective linear map, a family has finite-dimensional span exactly when its image
does. -/
theorem finiteDimensional_span_range_comp_iff (f : M →ₗ[ℂ] N) (hf : Function.Injective f)
    (a : ι → M) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => f (a j))) ↔
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range a)) := by
  rw [span_range_comp_eq_map]
  exact ⟨fun _ => (Submodule.equivMapOfInjective f hf _).symm.finiteDimensional,
    fun _ => inferInstance⟩

end FiniteDimensional

open HilbertRepresentation in
/-- **Hilbert globalization of a subquotient of a Harish-Chandra module** (Wallach 1988,
3.4.10–3.4.12, printed pp. 85–86). The representation is `HilbertRepresentation.subquotient` on
`A ⊓ Bᗮ`, with `A`, `B` the closures of `i(W)` and `i(ker q)`. -/
theorem subquotientGlobalization : SubquotientGlobalizationStatement.{u, v, w, w', w''} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _hR π hadm hunit ρ dπ h W X i q hi hinj hq hsurj
  have hadm' : IsAdmissibleLC π.toFrechet.action R.maximalCompact := hadm
  -- The images `U` of `W` and `U₀` of `ker q` in the Harish-Chandra space of `π`.
  let U : Submodule ℂ (harishChandraSpace R π.toFrechet) := LinearMap.range i
  let U₀ : Submodule ℂ (harishChandraSpace R π.toFrechet) := (LinearMap.ker q).map i
  have hUK : ∀ (k : R.maximalCompact), ∀ x ∈ U, ρ k x ∈ U := by
    rintro k _ ⟨w, rfl⟩
    exact ⟨W.compactAction k w, hi.1 k w⟩
  have hUd : ∀ (Z : R.complexLieAlgebra), ∀ x ∈ U, dπ Z x ∈ U := by
    rintro Z _ ⟨w, rfl⟩
    exact ⟨W.lieAction Z w, hi.2 Z w⟩
  have hU₀K : ∀ (k : R.maximalCompact), ∀ x ∈ U₀, ρ k x ∈ U₀ := by
    rintro k _ ⟨w, hw, rfl⟩
    refine ⟨W.compactAction k w, ?_, hi.1 k w⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
    rw [hq.1 k w, hw, map_zero]
  have hU₀d : ∀ (Z : R.complexLieAlgebra), ∀ x ∈ U₀, dπ Z x ∈ U₀ := by
    rintro Z _ ⟨w, hw, rfl⟩
    refine ⟨W.lieAction Z w, ?_, hi.2 Z w⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
    rw [hq.2 Z w, hw, map_zero]
  -- Their closures `A` and `B`.
  let A : Submodule ℂ π.Space :=
    (U.map (harishChandraSpace R π.toFrechet).subtype).topologicalClosure
  let B : Submodule ℂ π.Space :=
    (U₀.map (harishChandraSpace R π.toFrechet).subtype).topologicalClosure
  have hAc : IsClosed (A : Set π.Space) :=
    (U.map (harishChandraSpace R π.toFrechet).subtype).isClosed_topologicalClosure
  have hBc : IsClosed (B : Set π.Space) :=
    (U₀.map (harishChandraSpace R π.toFrechet).subtype).isClosed_topologicalClosure
  have : CompleteSpace B := hBc.completeSpace_coe
  have hAG : ∀ (g : G), ∀ x ∈ A, π.action g x ∈ A :=
    topologicalClosure_map_invariant hadm' h U hUK hUd
  have hBG : ∀ (g : G), ∀ x ∈ B, π.action g x ∈ B :=
    topologicalClosure_map_invariant hadm' h U₀ hU₀K hU₀d
  have hBA : B ≤ A := Submodule.topologicalClosure_mono (Submodule.map_mono (by
    rintro _ ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩))
  have hUrec : A.comap (harishChandraSpace R π.toFrechet).subtype = U :=
    topologicalClosure_map_comap_eq hadm' h U hUK
  have hU₀rec : B.comap (harishChandraSpace R π.toFrechet).subtype = U₀ :=
    topologicalClosure_map_comap_eq hadm' h U₀ hU₀K
  -- The subquotient representation `π'` on `A ⊓ Bᗮ`.
  let P := Bᗮ.starProjection
  let π' : HilbertRepresentation.{v, w} G := π.subquotient B A hBA hAG hBG hAc
  have hπ'K : ∀ (k : R.maximalCompact) (x : (A ⊓ Bᗮ : Submodule ℂ π.Space)),
      (subquotientAction π B A hBA hAG hBG (k : G) x : π.Space) = π.action (k : G) x :=
    coe_subquotientAction_compact π B A hBA hAG hBG R.maximalCompact hunit
  have hPK : ∀ (k : R.maximalCompact) (y : π.Space),
      P (π.action (k : G) y) = π.action (k : G) (P y) :=
    starProjection_action_compact π B hBG R.maximalCompact hunit
  -- The inclusion of the space of `π'` into the space of `π`.
  let ι' : π'.toFrechet.Space →ₗ[ℂ] π.Space := (A ⊓ Bᗮ).subtype
  have hι'inj : Function.Injective ι' := (A ⊓ Bᗮ).injective_subtype
  have hι'mem : ∀ x, ι' x ∈ A ⊓ Bᗮ := fun x => Subtype.property x
  have hι'K : ∀ (k : R.maximalCompact) (x : π'.toFrechet.Space),
      ι' (π'.toFrechet.action (k : G) x) = π.action (k : G) (ι' x) := hπ'K
  have hadmπ' : IsAdmissibleLC π'.toFrechet.action R.maximalCompact := by
    change Archimedean.IsAdmissibleGKModule
      (π'.toFrechet.linearRepresentation.comp R.maximalCompact.subtype)
    refine Archimedean.IsAdmissibleGKModule.of_injective
      (σ := π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) hadm'
      ⟨ι', fun k => ?_⟩ hι'inj
    ext x
    exact hι'K k x
  -- Harish-Chandra spaces are the spaces of `K`-finite vectors.
  have hHCπ : ∀ y : π.Space, y ∈ harishChandraSpace R π.toFrechet ↔
      FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) y)) := by
    intro y
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm']
    exact Archimedean.mem_kFiniteVectors_iff π.toFrechet.linearRepresentation R.maximalCompact y
  have hHCπ' : ∀ x : π'.toFrechet.Space, x ∈ harishChandraSpace R π'.toFrechet ↔
      ι' x ∈ harishChandraSpace R π.toFrechet := by
    intro x
    rw [hHCπ, harishChandraSpace_eq_kFiniteVectors R π'.toFrechet hadmπ',
      Archimedean.mem_kFiniteVectors_iff]
    have key := finiteDimensional_span_range_comp_iff ι' hι'inj
      (fun k : R.maximalCompact => π'.toFrechet.linearRepresentation (k : G) x)
    have hfun : (fun k : R.maximalCompact => ι' (π'.toFrechet.linearRepresentation (k : G) x)) =
        fun k : R.maximalCompact => π.action (k : G) (ι' x) :=
      funext fun k => hι'K k x
    rw [hfun] at key
    exact key.symm
  have hPHC : ∀ y : π.Space, y ∈ harishChandraSpace R π.toFrechet →
      P y ∈ harishChandraSpace R π.toFrechet := by
    intro y hy
    rw [hHCπ] at hy ⊢
    have key := finiteDimensional_span_range_comp P.toLinearMap
      (fun k : R.maximalCompact => π.action (k : G) y) hy
    have hfun : (fun k : R.maximalCompact => P.toLinearMap (π.action (k : G) y)) =
        fun k : R.maximalCompact => π.action (k : G) (P y) :=
      funext fun k => hPK k y
    rwa [hfun] at key
  -- The map `φ w = P (i w)` from `W` onto the Harish-Chandra space of `π'`.
  let j : W.Space →ₗ[ℂ] π.Space := (harishChandraSpace R π.toFrechet).subtype ∘ₗ i
  have hjHC : ∀ w, j w ∈ harishChandraSpace R π.toFrechet := fun w => (i w).2
  have hjA : ∀ w, j w ∈ A := fun w =>
    (U.map (harishChandraSpace R π.toFrechet).subtype).le_topologicalClosure
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self i w))
  let φ₀ : W.Space →ₗ[ℂ] (A ⊓ Bᗮ : Submodule ℂ π.Space) :=
    LinearMap.codRestrict (A ⊓ Bᗮ) (P.toLinearMap ∘ₗ j)
      fun w => starProjection_orthogonal_mem_inf π B A hBA (hjA w)
  let φ : W.Space →ₗ[ℂ] harishChandraSpace R π'.toFrechet :=
    LinearMap.codRestrict (harishChandraSpace R π'.toFrechet) φ₀
      fun w => (hHCπ' (φ₀ w)).2 (hPHC _ (hjHC w))
  have hker : LinearMap.ker q = LinearMap.ker φ := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hw
      have hjB : j w ∈ B :=
        (U₀.map (harishChandraSpace R π.toFrechet).subtype).le_topologicalClosure
          (Submodule.mem_map_of_mem (⟨w, LinearMap.mem_ker.2 hw, rfl⟩ : i w ∈ U₀))
      apply Subtype.ext
      apply hι'inj
      exact Submodule.starProjection_orthogonal_apply_eq_zero hjB
    · intro hw
      have h0 : P (j w) = 0 :=
        congrArg (fun z : harishChandraSpace R π'.toFrechet => ι' z) hw
      have hjB : j w ∈ B := by
        have h1 := sub_starProjection_orthogonal_mem π B (j w)
        rwa [h0, sub_zero] at h1
      have hU0 : i w ∈ U₀ := by
        rw [← hU₀rec]
        exact hjB
      obtain ⟨w', hw', hiw⟩ := hU0
      rw [← hinj hiw]
      exact LinearMap.mem_ker.1 hw'
  have hφsurj : Function.Surjective φ := by
    intro z
    obtain ⟨y, hy⟩ := z
    have hyHC := (hHCπ' y).1 hy
    have hyU : (⟨ι' y, hyHC⟩ : harishChandraSpace R π.toFrechet) ∈ U := by
      rw [← hUrec]
      exact (hι'mem y).1
    obtain ⟨w, hw⟩ := hyU
    refine ⟨w, Subtype.ext (hι'inj ?_)⟩
    change P (j w) = ι' y
    have hjw : j w = ι' y := congrArg Subtype.val hw
    rw [hjw, Submodule.starProjection_eq_self_iff]
    exact (hι'mem y).2
  -- The isomorphism `e : X ≃ H(π')` with `e (q w) = φ w`.
  let e : X.Space ≃ₗ[ℂ] harishChandraSpace R π'.toFrechet :=
    (q.quotKerEquivOfSurjective hsurj).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
      φ.quotKerEquivOfSurjective hφsurj
  have he : ∀ w, e (q w) = φ w := by
    intro w
    have h1 : (q.quotKerEquivOfSurjective hsurj).symm (q w) = Submodule.Quotient.mk w := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    change φ.quotKerEquivOfSurjective hφsurj
      (Submodule.quotEquivOfEq _ _ hker ((q.quotKerEquivOfSurjective hsurj).symm (q w))) = φ w
    rw [h1, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  -- The transported actions on the Harish-Chandra space of `π'`.
  let ρ' : Representation ℂ R.maximalCompact (harishChandraSpace R π'.toFrechet) :=
    Langlands.Clifford.transportRep e X.compactAction
  let dπ' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π'.toFrechet) :=
    Archimedean.HarishChandraPair.transportLie e X.lieAction
  have hρ' : ∀ (k : R.maximalCompact) (w : W.Space), ρ' k (φ w) = φ (W.compactAction k w) := by
    intro k w
    rw [← he w, ← he (W.compactAction k w)]
    change e (X.compactAction k (e.symm (e (q w)))) = e (q (W.compactAction k w))
    rw [LinearEquiv.symm_apply_apply, hq.1 k w]
  have hdπ' : ∀ (Z : R.complexLieAlgebra) (w : W.Space), dπ' Z (φ w) = φ (W.lieAction Z w) := by
    intro Z w
    rw [← he w, ← he (W.lieAction Z w)]
    change e (X.lieAction Z (e.symm (e (q w)))) = e (q (W.lieAction Z w))
    rw [LinearEquiv.symm_apply_apply, hq.2 Z w]
  -- Derivatives of the vectors `φ w`.
  have hLie : ∀ (Y : R.lieAlgebra) (w : W.Space),
      HasLieDerivativeFrechet R π'.toFrechet Y (φ w) (φ (W.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) w)) := by
    intro Y w
    have hjY : HasLieDerivativeFrechet R π.toFrechet Y (j w)
        (j (W.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) w)) := by
      have h1 := ((i w).2.2 []).1 Y
      have h2 : j (W.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) w) = lieDerivativeFrechet R π.toFrechet Y (j w) := by
        change (harishChandraSpace R π.toFrechet).subtype
          (i (W.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) w)) = _
        rw [hi.2]
        exact h.2.1 Y (i w)
      rw [h2]
      exact h1
    unfold HasLieDerivativeFrechet at hjY ⊢
    have hP := (P.continuous.tendsto _).comp hjY
    refine tendsto_subtype_rng.2 (hP.congr fun t => ?_)
    change P (((t⁻¹ : ℝ) : ℂ) • (π.action (R.exp (t • Y)) (j w) - j w)) =
      ((t⁻¹ : ℝ) : ℂ) • (P (π.action (R.exp (t • Y)) (P (j w))) - P (j w))
    rw [map_smul, map_sub, starProjection_action_starProjection π B hBG]
  have h' : IsHarishChandraModuleOf R π'.toFrechet ρ' dπ' := by
    refine ⟨fun k x => ?_, fun Y x => ?_,
      Archimedean.HarishChandraPair.isGKModule_transport R.harishChandraPair X.compatible e⟩
    · obtain ⟨w, rfl⟩ := hφsurj x
      rw [hρ' k w]
      apply Subtype.ext
      change P (j (W.compactAction k w)) =
        (subquotientAction π B A hBA hAG hBG (k : G) (φ₀ w) : π.Space)
      rw [hπ'K]
      change P (j (W.compactAction k w)) = π.action (k : G) (P (j w))
      rw [← hPK]
      congr 1
      change (harishChandraSpace R π.toFrechet).subtype (i (W.compactAction k w)) =
        π.toFrechet.action (k : G) ((harishChandraSpace R π.toFrechet).subtype (i w))
      rw [hi.1 k w]
      exact h.1 k (i w)
    · obtain ⟨w, rfl⟩ := hφsurj x
      rw [hdπ' _ w]
      exact ((hLie Y w).lieDerivativeFrechet_eq).symm
  have hunit' : ∀ (k : R.maximalCompact) (x y : (A ⊓ Bᗮ : Submodule ℂ π.Space)),
      ⟪subquotientAction π B A hBA hAG hBG (k : G) x,
        subquotientAction π B A hBA hAG hBG (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro k x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hπ'K, hπ'K, hunit]
  refine ⟨π', ρ', dπ', h', hadmπ', hunit', e, fun k x => ?_, fun Z x => ?_⟩
  · change _ = e (X.compactAction k (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · change _ = e (X.lieAction Z (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply]
    rfl

end Langlands.RealReductive
