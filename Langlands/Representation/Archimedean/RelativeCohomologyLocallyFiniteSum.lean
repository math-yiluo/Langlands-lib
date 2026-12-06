import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients

/-! # Relative cohomology of a locally finite direct sum of coefficients

Let `(ρ, π)` be an action of a pair `(𝔤, K)` on `V` with `𝔤` finite-dimensional, and let
`i t : N t → V` and `p t : V → N t` (`t ∈ T`, any index type) be coefficient intertwiners with
`p t ∘ i t = 1`, `p s ∘ i t = 0` for `s ≠ t`, such that every `v ∈ V` has only finitely many
nonzero components `p t v` and is the sum of the `i t (p t v)` (a `LocallyFiniteDecomposition`).
Then `⨁_t H^q(𝔤, K; N t) → H^q(𝔤, K; V)`, the sum of the maps induced by the `i t`, is
bijective (`LocallyFiniteDecomposition.cohomologyEquivDirectSum`): a cochain takes its values in
finitely many summands because it is determined by its values on the tuples of a finite basis
of `𝔤`. No finiteness of the cohomology is needed. The decomposition passes to the tensor
products `V ⊗ E` with a further coefficient module `E` (`LocallyFiniteDecomposition.tensorRight`,
`LocallyFiniteDecomposition.tensorCohomologyEquivDirectSum`).

* `cohomologyMap_mk_exists`: the induced map on the class of a cocycle `z` is the class of `f ∘ z`;
* `finite_compAlternatingMap_ne_zero`: an alternating map on a finite-dimensional space has
  nonzero image under only finitely many maps of a pointwise finite family.
-/

noncomputable section

open scoped TensorProduct DirectSum

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Maps

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (P : HarishChandraPair K L)
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- The map induced by a coefficient intertwiner `f` sends the class of a cocycle `z` to the
class of the cocycle `f ∘ z`. -/
theorem cohomologyMap_mk_exists (f : coefficientIntertwiners ρV πV ρW πW) (q : ℕ)
    (z : P.cocycles ρV πV q) :
    ∃ z' : P.cocycles ρW πW q,
      (z' : L [⋀^Fin q]→ₗ[ℂ] W) = f.1.compAlternatingMap (z : L [⋀^Fin q]→ₗ[ℂ] V) ∧
      P.cohomologyMap f q (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  ⟨_, rfl, rfl⟩

/-- Two coefficient intertwiners that agree on the values of a cocycle induce the same image
of its class. -/
theorem cohomologyMap_mk_eq_of_eqOn (f g : coefficientIntertwiners ρV πV ρW πW) (q : ℕ)
    (z : P.cocycles ρV πV q)
    (h : ∀ x : Fin q → L, f.1 ((z : L [⋀^Fin q]→ₗ[ℂ] V) x) = g.1 ((z : L [⋀^Fin q]→ₗ[ℂ] V) x)) :
    P.cohomologyMap f q (Submodule.Quotient.mk z) =
      P.cohomologyMap g q (Submodule.Quotient.mk z) := by
  obtain ⟨zf, hzf, ef⟩ := P.cohomologyMap_mk_exists f q z
  obtain ⟨zg, hzg, eg⟩ := P.cohomologyMap_mk_exists g q z
  rw [ef, eg]
  congr 1
  apply Subtype.ext
  rw [hzf, hzg]
  ext x
  exact h x

/-- A coefficient intertwiner that fixes the values of a cocycle fixes its class. -/
theorem cohomologyMap_mk_eq_self (f : coefficientIntertwiners ρV πV ρV πV) (q : ℕ)
    (z : P.cocycles ρV πV q)
    (h : ∀ x : Fin q → L, f.1 ((z : L [⋀^Fin q]→ₗ[ℂ] V) x) = (z : L [⋀^Fin q]→ₗ[ℂ] V) x) :
    P.cohomologyMap f q (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := by
  rw [P.cohomologyMap_mk_eq_of_eqOn f (coefficientIntertwinersId ρV πV) q z h, cohomologyMap_id]
  rfl

end Maps

section FiniteSupport

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [AddCommGroup V] [Module ℂ V]

/-- If every vector of `V` has nonzero image under only finitely many of the maps `p t`, then
so does every alternating map `z` on the finite-dimensional space `L`: the map `p t ∘ z`
vanishes as soon as `p t` kills the values of `z` on the tuples of a basis. -/
theorem finite_compAlternatingMap_ne_zero {T : Type*} {N : T → Type*}
    [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)] (p : ∀ t, V →ₗ[ℂ] N t)
    (hp : ∀ v, Set.Finite {t | p t v ≠ 0}) {q : ℕ} (z : L [⋀^Fin q]→ₗ[ℂ] V) :
    Set.Finite {t | (p t).compAlternatingMap z ≠ 0} := by
  let b := Module.finBasis ℂ L
  refine (Set.finite_iUnion fun f : Fin q → Fin (Module.finrank ℂ L) =>
    hp (z fun i => b (f i))).subset ?_
  intro t ht
  by_contra hS
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hS
  apply ht
  refine Module.Basis.ext_alternating b fun f _ => ?_
  simp only [LinearMap.compAlternatingMap_apply, zero_apply]
  exact hS f

end FiniteSupport

section LocallyFinite

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V]
  (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
  {ρN : ∀ t, Representation ℂ K (N t)} {πN : ∀ t, L →ₗ⁅ℂ⁆ Module.End ℂ (N t)}

/-- A locally finite decomposition of a coefficient module `V` into the modules `N t`: coefficient
intertwiners `i t : N t → V` and `p t : V → N t` with `p t ∘ i t = 1`, `p s ∘ i t = 0` for
`s ≠ t`, such that every `v` has a finite set `S` of indices outside of which `p t v = 0` and with
`v = ∑_{t ∈ S} i t (p t v)`. -/
structure LocallyFiniteDecomposition (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρN : ∀ t, Representation ℂ K (N t)) (πN : ∀ t, L →ₗ⁅ℂ⁆ Module.End ℂ (N t)) where
  /-- The inclusions of the summands. -/
  inclusion : ∀ t, coefficientIntertwiners (ρN t) (πN t) ρ π
  /-- The projections to the summands. -/
  projection : ∀ t, coefficientIntertwiners ρ π (ρN t) (πN t)
  projection_inclusion : ∀ t, (projection t).1 ∘ₗ (inclusion t).1 = LinearMap.id
  projection_inclusion_ne : ∀ s t, s ≠ t → (projection s).1 ∘ₗ (inclusion t).1 = 0
  exists_sum : ∀ v : V, ∃ S : Finset T, (∀ t ∉ S, (projection t).1 v = 0) ∧
    ∑ t ∈ S, (inclusion t).1 ((projection t).1 v) = v

namespace LocallyFiniteDecomposition

variable {P}
variable (d : LocallyFiniteDecomposition (T := T) (N := N) ρ π ρN πN)

theorem finite_projection_ne_zero (v : V) : Set.Finite {t | (d.projection t).1 v ≠ 0} := by
  obtain ⟨S, hS, -⟩ := d.exists_sum v
  refine S.finite_toSet.subset fun t ht => ?_
  by_contra h
  exact ht (hS t h)

/-- The sum over any finite set containing the support of `v`. -/
theorem sum_eq_of_support_subset (v : V) (S : Finset T)
    (hS : ∀ t ∉ S, (d.projection t).1 v = 0) :
    ∑ t ∈ S, (d.inclusion t).1 ((d.projection t).1 v) = v := by
  classical
  obtain ⟨S₀, hS₀, hsum⟩ := d.exists_sum v
  calc ∑ t ∈ S, (d.inclusion t).1 ((d.projection t).1 v)
      = ∑ t ∈ S ∪ S₀, (d.inclusion t).1 ((d.projection t).1 v) := by
        refine Finset.sum_subset Finset.subset_union_left fun t _ ht => ?_
        rw [hS t ht, map_zero]
    _ = ∑ t ∈ S₀, (d.inclusion t).1 ((d.projection t).1 v) := by
        refine (Finset.sum_subset Finset.subset_union_right fun t _ ht => ?_).symm
        rw [hS₀ t ht, map_zero]
    _ = v := hsum

variable (P) in
/-- The sum of the maps `H^q(N t) → H^q(V)` induced by the inclusions. -/
def cohomologySum [DecidableEq T] (q : ℕ) :
    (⨁ t, P.cohomology (ρN t) (πN t) q) →ₗ[ℂ] P.cohomology ρ π q :=
  DirectSum.toModule ℂ T _ fun t => P.cohomologyMap (d.inclusion t) q

theorem cohomologySum_lof [DecidableEq T] (q : ℕ) (t : T)
    (c : P.cohomology (ρN t) (πN t) q) :
    d.cohomologySum P q (DirectSum.lof ℂ T _ t c) = P.cohomologyMap (d.inclusion t) q c := by
  unfold cohomologySum
  exact DirectSum.toModule_lof (M := fun t => P.cohomology (ρN t) (πN t) q) ℂ t c

/-- The projection `p s` kills the image of the inclusion `i t` on cohomology for `s ≠ t` and
inverts it for `s = t`. -/
theorem cohomologyMap_projection_cohomologySum [DecidableEq T] (q : ℕ) (s : T)
    (x : ⨁ t, P.cohomology (ρN t) (πN t) q) :
    P.cohomologyMap (d.projection s) q (d.cohomologySum P q x) = x s := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of t c =>
    rw [← DirectSum.lof_eq_of ℂ, cohomologySum_lof, ← LinearMap.comp_apply,
      ← cohomologyMap_comp]
    by_cases hst : s = t
    · subst hst
      have h : coefficientIntertwinersComp (d.inclusion s) (d.projection s) =
          coefficientIntertwinersId (ρN s) (πN s) := Subtype.ext (d.projection_inclusion s)
      rw [h, cohomologyMap_id, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rfl
    · have h : coefficientIntertwinersComp (d.inclusion t) (d.projection s) = 0 :=
        Subtype.ext (d.projection_inclusion_ne s t hst)
      rw [h, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hst]
      change (P.cohomologyMapLinear q) 0 c = 0
      rw [map_zero]
      rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]

theorem cohomologySum_injective [DecidableEq T] (q : ℕ) :
    Function.Injective (d.cohomologySum P q) := by
  intro x y h
  ext s
  rw [← d.cohomologyMap_projection_cohomologySum q s x,
    ← d.cohomologyMap_projection_cohomologySum q s y, h]

theorem cohomologySum_surjective [DecidableEq T] [Module.Finite ℂ L] (q : ℕ) :
    Function.Surjective (d.cohomologySum P q) := by
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hfin := finite_compAlternatingMap_ne_zero (fun t => (d.projection t).1)
    d.finite_projection_ne_zero (z : L [⋀^Fin q]→ₗ[ℂ] V)
  let S := hfin.toFinset
  refine ⟨∑ t ∈ S, DirectSum.lof ℂ T _ t
    (P.cohomologyMap (d.projection t) q (Submodule.Quotient.mk z)), ?_⟩
  rw [map_sum]
  have hcomp : ∀ t, d.cohomologySum P q (DirectSum.lof ℂ T _ t
      (P.cohomologyMap (d.projection t) q (Submodule.Quotient.mk z))) =
      P.cohomologyMapLinear q (coefficientIntertwinersComp (d.projection t) (d.inclusion t))
        (Submodule.Quotient.mk z) := by
    intro t
    rw [cohomologySum_lof]
    change _ = P.cohomologyMap (coefficientIntertwinersComp (d.projection t) (d.inclusion t)) q _
    rw [cohomologyMap_comp]
    rfl
  simp only [hcomp]
  rw [← LinearMap.sum_apply, ← map_sum]
  apply P.cohomologyMap_mk_eq_self
  intro x
  have hS : ∀ t ∉ S, (d.projection t).1 ((z : L [⋀^Fin q]→ₗ[ℂ] V) x) = 0 := by
    intro t ht
    have h0 : (d.projection t).1.compAlternatingMap (z : L [⋀^Fin q]→ₗ[ℂ] V) = 0 := by
      by_contra h
      exact ht (hfin.mem_toFinset.mpr h)
    exact congrArg (fun f : L [⋀^Fin q]→ₗ[ℂ] N t => f x) h0
  rw [Submodule.coe_sum, LinearMap.sum_apply]
  exact d.sum_eq_of_support_subset _ S hS

variable (P) in
/-- **Relative cohomology of a locally finite direct sum of coefficients.** For `𝔤`
finite-dimensional, `H^q(𝔤, K; V) ≅ ⨁_t H^q(𝔤, K; N t)`, the inverse being the sum of the maps
induced by the inclusions. -/
def cohomologyEquivDirectSum [DecidableEq T] [Module.Finite ℂ L] (q : ℕ) :
    (⨁ t, P.cohomology (ρN t) (πN t) q) ≃ₗ[ℂ] P.cohomology ρ π q :=
  LinearEquiv.ofBijective (d.cohomologySum P q)
    ⟨d.cohomologySum_injective q, d.cohomologySum_surjective q⟩

/-! ### Tensor products with a coefficient module -/

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- A locally finite decomposition of `V` gives one of `V ⊗ E`. -/
def tensorRight : LocallyFiniteDecomposition (T := T) (N := fun t => N t ⊗[ℂ] E)
    (ρ.tprod ξK) (lieTensorRepresentation π ξL) (fun t => (ρN t).tprod ξK)
    (fun t => lieTensorRepresentation (πN t) ξL) where
  inclusion t := tensorRightCoefficientIntertwiners ξK ξL (d.inclusion t)
  projection t := tensorRightCoefficientIntertwiners ξK ξL (d.projection t)
  projection_inclusion t :=
    tensorRightCoefficientIntertwiners_retraction ξK ξL _ _ (d.projection_inclusion t)
  projection_inclusion_ne s t hst := by
    apply TensorProduct.ext'
    intro v e
    simp only [LinearMap.comp_apply, tensorRightCoefficientIntertwiners_apply_tmul,
      LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (d.projection s).1, d.projection_inclusion_ne s t hst,
      LinearMap.zero_apply, TensorProduct.zero_tmul]
  exists_sum x := by
    classical
    have key : ∀ x : V ⊗[ℂ] E, ∃ S : Finset T, ∀ S' : Finset T, S ⊆ S' →
        (∀ t ∉ S', (tensorRightCoefficientIntertwiners ξK ξL (d.projection t)).1 x = 0) ∧
        ∑ t ∈ S', (tensorRightCoefficientIntertwiners ξK ξL (d.inclusion t)).1
          ((tensorRightCoefficientIntertwiners ξK ξL (d.projection t)).1 x) = x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul v e =>
        obtain ⟨S, hS, -⟩ := d.exists_sum v
        refine ⟨S, fun S' hSS' => ⟨fun t ht => ?_, ?_⟩⟩
        · rw [tensorRightCoefficientIntertwiners_apply_tmul, hS t (fun h => ht (hSS' h)),
            TensorProduct.zero_tmul]
        · simp only [tensorRightCoefficientIntertwiners_apply_tmul]
          rw [← TensorProduct.sum_tmul, d.sum_eq_of_support_subset v S'
            (fun t ht => hS t (fun h => ht (hSS' h)))]
      | add x y hx hy =>
        obtain ⟨Sx, hSx⟩ := hx
        obtain ⟨Sy, hSy⟩ := hy
        refine ⟨Sx ∪ Sy, fun S' hS' => ?_⟩
        obtain ⟨hx0, hxs⟩ := hSx S' (Finset.union_subset_left hS')
        obtain ⟨hy0, hys⟩ := hSy S' (Finset.union_subset_right hS')
        refine ⟨fun t ht => by rw [map_add, hx0 t ht, hy0 t ht, add_zero], ?_⟩
        simp only [map_add, Finset.sum_add_distrib, hxs, hys]
    obtain ⟨S, hS⟩ := key x
    exact ⟨S, hS S subset_rfl⟩

variable (P) in
/-- **Relative cohomology with coefficients `V ⊗ E` of a locally finite direct sum.** For `𝔤`
finite-dimensional, `H^q(𝔤, K; V ⊗ E) ≅ ⨁_t H^q(𝔤, K; N t ⊗ E)`. -/
def tensorCohomologyEquivDirectSum [DecidableEq T] [Module.Finite ℂ L] (q : ℕ) :
    (⨁ t, P.tensorCohomology (ρN t) (πN t) ξK ξL q) ≃ₗ[ℂ] P.tensorCohomology ρ π ξK ξL q :=
  (d.tensorRight ξK ξL).cohomologyEquivDirectSum P q

theorem tensorCohomologyEquivDirectSum_lof [DecidableEq T] [Module.Finite ℂ L] (q : ℕ) (t : T)
    (c : P.tensorCohomology (ρN t) (πN t) ξK ξL q) :
    d.tensorCohomologyEquivDirectSum P ξK ξL q (DirectSum.lof ℂ T _ t c) =
      P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL (d.inclusion t)) q c :=
  (d.tensorRight ξK ξL).cohomologySum_lof q t c

end LocallyFiniteDecomposition

end LocallyFinite

end Langlands.Archimedean.HarishChandraPair
