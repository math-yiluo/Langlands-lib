import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Langlands.Representation.Archimedean.BGChaseReps
import Langlands.Representation.FiniteVectors
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Basic

/-! # Relative cohomology with coefficients in finite vectors

For a finite-dimensional Lie algebra, every value of a `K`-equivariant cochain is a
`K`-finite vector. Tensoring with a finite-dimensional module keeps the finite vectors in
the tensor product of the finite vectors. Consequently an injective coefficient intertwiner
whose image contains every finite vector induces a bijection of relative cohomologies with
coefficients tensored by a finite-dimensional module (Borel–Wallach I.2.2 and I.5.1). -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Restrict

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- The restriction of a Lie algebra action to an invariant subspace. -/
def restrictLieAction (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Submodule ℂ V)
    (hS : ∀ X, ∀ v ∈ S, π X v ∈ S) : L →ₗ⁅ℂ⁆ Module.End ℂ S :=
  Langlands.Archimedean.BGChase.restrictLie π S hS

@[simp]
theorem restrictLieAction_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Submodule ℂ V)
    (hS : ∀ X, ∀ v ∈ S, π X v ∈ S) (X : L) (v : S) :
    ((restrictLieAction π S hS X v : S) : V) = π X v :=
  rfl

end Restrict

variable {K L V V' W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
  (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρ' : Representation ℂ K V'} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ V'}

/-- Tensoring a coefficient intertwiner with the identity of a second coefficient module. -/
def tensorCoefficientIntertwiners (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (f : coefficientIntertwiners ρ' π' ρ π) :
    coefficientIntertwiners (ρ'.tprod σK) (lieTensorRepresentation π' σ)
      (ρ.tprod σK) (lieTensorRepresentation π σ) :=
  ⟨f.1.rTensor W, mem_coefficientIntertwiners.mpr
    ⟨fun k v => by
      induction v using TensorProduct.inductionOn with
      | tmul x w =>
        simp [Representation.tprod_apply, (mem_coefficientIntertwiners.mp f.2).1]
      | add x y hx hy => simp only [map_add, hx, hy],
    fun X v => by
      induction v using TensorProduct.inductionOn with
      | tmul x w => simp [(mem_coefficientIntertwiners.mp f.2).2]
      | add x y hx hy => simp only [map_add, hx, hy]⟩⟩

@[simp]
theorem tensorCoefficientIntertwiners_coe (σK : Representation ℂ K W)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (f : coefficientIntertwiners ρ' π' ρ π) :
    (tensorCoefficientIntertwiners σK σ f).1 = f.1.rTensor W :=
  rfl

/-- The Chevalley–Eilenberg differential commutes with postcomposition by a coefficient
intertwiner. -/
theorem chevalleyEilenbergDifferential_compAlternatingMap
    (f : coefficientIntertwiners ρ' π' ρ π) (q : ℕ) (z : L [⋀^Fin q]→ₗ[ℂ] V')
    (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (f.1.compAlternatingMap z) x =
      f.1 (chevalleyEilenbergDifferential π' q z x) := by
  simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply,
    map_add, map_sum, map_zsmul, (mem_coefficientIntertwiners.mp f.2).2]

/-- Postcomposition by a coefficient intertwiner preserves cochains. -/
theorem compAlternatingMap_mem_cochains (f : coefficientIntertwiners ρ' π' ρ π) (q : ℕ)
    {z : L [⋀^Fin q]→ₗ[ℂ] V'} (hz : z ∈ P.cochains ρ' π' q) :
    f.1.compAlternatingMap z ∈ P.cochains ρ π q := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    simp only [LinearMap.compAlternatingMap_apply, hz.1.1 x i hi, map_zero]
  · intro y hy x
    change π y (f.1 (z x)) = ∑ i, f.1 (z (Function.update x i ⁅y, x i⁆))
    rw [← hL, hz.1.2 y hy, map_sum]
  · intro k x
    change f.1 (z (fun i => P.ad k (x i))) = ρ k (f.1 (z x))
    rw [hz.2 k x, hK]

/-- Postcomposition with a coefficient intertwiner maps cocycles to cocycles. -/
theorem compAlternatingMap_mem_cocycles {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {ρ' : Representation ℂ K V'} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ V'}
    (f : coefficientIntertwiners ρ' π' ρ π) {q : ℕ} {z : L [⋀^Fin q]→ₗ[ℂ] V'}
    (hz : z ∈ P.cocycles ρ' π' q) : f.1.compAlternatingMap z ∈ P.cocycles ρ π q := by
  refine ⟨P.compAlternatingMap_mem_cochains f q hz.1, ?_⟩
  have h0 : chevalleyEilenbergDifferential π' q z = 0 := hz.2
  show chevalleyEilenbergDifferential π q (f.1.compAlternatingMap z) = 0
  funext x
  rw [chevalleyEilenbergDifferential_compAlternatingMap, h0]
  simp

/-- An alternating map whose composite with an injective coefficient intertwiner is a
cochain is itself a cochain. -/
theorem mem_cochains_of_compAlternatingMap (f : coefficientIntertwiners ρ' π' ρ π)
    (hf : Function.Injective f.1) {q : ℕ} {z : L [⋀^Fin q]→ₗ[ℂ] V'}
    (hz : f.1.compAlternatingMap z ∈ P.cochains ρ π q) : z ∈ P.cochains ρ' π' q := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  refine ⟨⟨fun x i hi => hf ?_, fun y hy x => hf ?_⟩, fun k x => hf ?_⟩
  · rw [map_zero]
    exact hz.1.1 x i hi
  · rw [hL, map_sum]
    exact hz.1.2 y hy x
  · rw [hK]
    exact hz.2 k x

/-- The class of a cocycle maps to the class of its composite with the intertwiner. -/
theorem cohomologyMap_mk (f : coefficientIntertwiners ρ' π' ρ π) (q : ℕ)
    (z : P.cocycles ρ' π' q)
    (hz : f.1.compAlternatingMap (z : L [⋀^Fin q]→ₗ[ℂ] V') ∈ P.cocycles ρ π q) :
    P.cohomologyMap f q (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩ :=
  rfl

/-- The values of an alternating map on a finite-dimensional space span a
finite-dimensional subspace. -/
theorem finite_span_range_alternatingMap [Module.Finite ℂ L] {M : Type*} [AddCommGroup M]
    [Module ℂ M] {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] M) :
    Module.Finite ℂ (Submodule.span ℂ (Set.range c)) := by
  classical
  let b := Module.finBasis ℂ L
  let T : Set M := Set.range fun r : Fin q → Fin (Module.finrank ℂ L) => c fun i => b (r i)
  have hT : T.Finite := Set.finite_range _
  have hle : Submodule.span ℂ (Set.range c) ≤ Submodule.span ℂ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have hx : x = fun i => ∑ j, b.repr (x i) j • b j := funext fun i => (b.sum_repr (x i)).symm
    rw [hx]
    change c.toMultilinearMap (fun i => ∑ j, b.repr (x i) j • b j) ∈ _
    rw [MultilinearMap.map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ T) := FiniteDimensional.span_of_finite ℂ hT
  exact Submodule.finiteDimensional_of_le hle

/-- Every value of a `K`-equivariant alternating map on a finite-dimensional Lie algebra
is a `K`-finite vector. -/
theorem isFiniteVector_of_mem_equivariantCochains [Module.Finite ℂ L] {q : ℕ}
    {c : L [⋀^Fin q]→ₗ[ℂ] V} (hc : c ∈ P.equivariantCochains ρ q) (x : Fin q → L) :
    FiniteVectors.IsFiniteVector ρ (c x) := by
  have := finite_span_range_alternatingMap c
  have hle : FiniteVectors.orbitSpan ρ (c x) ≤ Submodule.span ℂ (Set.range c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨fun i => P.ad k (x i), hc k x⟩
  exact Submodule.finiteDimensional_of_le hle

/-- A finite vector of `V ⊗ W`, for a finite-dimensional `W`, lies in the image of the
tensor product of any linear map whose image contains the finite vectors of `V`. -/
theorem mem_range_rTensor_of_isFiniteVector [Module.Finite ℂ W]
    (σK : Representation ℂ K W) (ι : V' →ₗ[ℂ] V)
    (hι : ∀ v, FiniteVectors.IsFiniteVector ρ v → v ∈ LinearMap.range ι)
    {u : V ⊗[ℂ] W} (hu : FiniteVectors.IsFiniteVector (ρ.tprod σK) u) :
    u ∈ LinearMap.range (ι.rTensor W) := by
  classical
  let b := Module.finBasis ℂ W
  let c : Fin (Module.finrank ℂ W) → (V ⊗[ℂ] W →ₗ[ℂ] V) := fun j =>
    (TensorProduct.rid ℂ V).toLinearMap ∘ₗ (b.coord j).lTensor V
  have hc_tmul (j) (v : V) (w : W) : c j (v ⊗ₜ w) = b.coord j w • v := by
    simp [c]
  have hdecomp (y : V ⊗[ℂ] W) : y = ∑ j, c j y ⊗ₜ b j := by
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [hc_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
        Module.Basis.coord_apply]
      rw [b.sum_repr]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  -- The finite span of the orbit of `u`, enlarged by all endomorphisms of `W`.
  have hU : Module.Finite ℂ (FiniteVectors.orbitSpan (ρ.tprod σK) u) := hu
  let B : Module.End ℂ W →ₗ[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] (V ⊗[ℂ] W) := LinearMap.lTensorHom V
  let U' := Submodule.map₂ B ⊤ (FiniteVectors.orbitSpan (ρ.tprod σK) u)
  have hU' : Module.Finite ℂ U' := by
    rw [show U' = _ from TensorProduct.map₂_eq_range_lift_comp_mapIncl B ⊤ _]
    infer_instance
  have hmem (k : K) : (ρ k).rTensor W u ∈ U' := by
    have he : (ρ k).rTensor W u = B (σK k⁻¹) ((ρ.tprod σK) k u) := by
      change _ = (σK k⁻¹).lTensor V (TensorProduct.map (ρ k) (σK k) u)
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, ← Module.End.mul_eq_comp,
        ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [he]
    exact Submodule.apply_mem_map₂ B Submodule.mem_top
      (FiniteVectors.action_mem_orbitSpan _ k u)
  have hfin (j) : FiniteVectors.IsFiniteVector ρ (c j u) := by
    have hcomm (k : K) : c j ((ρ k).rTensor W u) = ρ k (c j u) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (ρ k)]
      congr 1
      apply TensorProduct.ext'
      intro v w
      simp [hc_tmul]
    have hle : FiniteVectors.orbitSpan ρ (c j u) ≤ U'.map (c j) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact ⟨_, hmem k, hcomm k⟩
    exact Submodule.finiteDimensional_of_le hle
  rw [hdecomp u]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨v, hv⟩ := hι _ (hfin j)
  exact ⟨v ⊗ₜ b j, by rw [LinearMap.rTensor_tmul, hv]⟩

section Reduction

variable [Module.Finite ℂ L] [Module.Finite ℂ W]
  (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (ι : coefficientIntertwiners ρ' π' ρ π) (hι : Function.Injective ι.1)
  (hrange : ∀ v, FiniteVectors.IsFiniteVector ρ v → v ∈ LinearMap.range ι.1)

omit [Module.Finite ℂ L] [Module.Finite ℂ W] in
include hι in
theorem injective_tensorCoefficientIntertwiners :
    Function.Injective (tensorCoefficientIntertwiners σK σ ι).1 :=
  Module.Flat.rTensor_preserves_injective_linearMap ι.1 hι

include hι hrange in
/-- Every cochain with coefficients in `V ⊗ W` factors through `V' ⊗ W`. -/
theorem exists_cochain_factor {m : ℕ} {c : L [⋀^Fin m]→ₗ[ℂ] V ⊗[ℂ] W}
    (hc : c ∈ P.cochains (ρ.tprod σK) (lieTensorRepresentation π σ) m) :
    ∃ c' ∈ P.cochains (ρ'.tprod σK) (lieTensorRepresentation π' σ) m,
      (tensorCoefficientIntertwiners σK σ ι).1.compAlternatingMap c' = c := by
  let j := tensorCoefficientIntertwiners σK σ ι
  have hj : Function.Injective j.1 := injective_tensorCoefficientIntertwiners σK σ ι hι
  have hcr : ∀ x, c x ∈ LinearMap.range j.1 := fun x =>
    mem_range_rTensor_of_isFiniteVector σK ι.1 hrange
      (P.isFiniteVector_of_mem_equivariantCochains hc.2 x)
  let e := LinearEquiv.ofInjective j.1 hj
  let c' : L [⋀^Fin m]→ₗ[ℂ] V' ⊗[ℂ] W :=
    e.symm.toLinearMap.compAlternatingMap (c.codRestrict (LinearMap.range j.1) hcr)
  have hc' : j.1.compAlternatingMap c' = c := by
    ext x
    change j.1 ((LinearEquiv.ofInjective j.1 hj).symm _) = c x
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  refine ⟨c', P.mem_cochains_of_compAlternatingMap j hj ?_, hc'⟩
  rw [hc']
  exact hc

include hι hrange in
/-- An injective coefficient intertwiner whose image contains every `K`-finite vector induces
a bijection on relative cohomology with coefficients tensored by a finite-dimensional module. -/
theorem cohomologyMap_tensor_bijective (q : ℕ) :
    Function.Bijective (P.cohomologyMap (tensorCoefficientIntertwiners σK σ ι) q) := by
  let j := tensorCoefficientIntertwiners σK σ ι
  have hj : Function.Injective j.1 := injective_tensorCoefficientIntertwiners σK σ ι hι
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hz : j.1.compAlternatingMap (z : L [⋀^Fin q]→ₗ[ℂ] V' ⊗[ℂ] W) ∈
        P.cocycles (ρ.tprod σK) (lieTensorRepresentation π σ) q :=
      ⟨P.compAlternatingMap_mem_cochains j q z.2.1, by
        refine LinearMap.mem_ker.mpr ?_
        funext x
        rw [chevalleyEilenbergDifferential_compAlternatingMap j,
          show chevalleyEilenbergDifferential _ q (z : L [⋀^Fin q]→ₗ[ℂ] V' ⊗[ℂ] W) = 0 from
            LinearMap.mem_ker.mp z.2.2]
        exact j.1.map_zero⟩
    rw [P.cohomologyMap_mk j q z hz, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    cases q with
    | zero =>
      change _ ∈ (⊥ : Submodule ℂ _) at hx
      change _ ∈ (⊥ : Submodule ℂ _)
      rw [Submodule.mem_bot] at hx ⊢
      apply Subtype.ext
      ext x
      apply hj
      have h1 : j.1.compAlternatingMap (z : L [⋀^Fin 0]→ₗ[ℂ] V' ⊗[ℂ] W) = 0 :=
        congrArg Subtype.val hx
      have h2 := congrArg (fun w : L [⋀^Fin 0]→ₗ[ℂ] V ⊗[ℂ] W => w x) h1
      simpa using h2
    | succ m =>
      obtain ⟨h, hh, hdh⟩ := hx
      obtain ⟨h', hh', rfl⟩ := P.exists_cochain_factor σK σ ι hι hrange hh
      refine ⟨h', hh', ?_⟩
      funext x
      apply hj
      rw [← chevalleyEilenbergDifferential_compAlternatingMap j]
      exact congrFun hdh x
  · intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z', hz', hzz⟩ := P.exists_cochain_factor σK σ ι hι hrange z.2.1
    have hdz' : chevalleyEilenbergDifferential (lieTensorRepresentation π' σ) q z' = 0 := by
      funext x
      apply hj
      rw [← chevalleyEilenbergDifferential_compAlternatingMap j, hzz,
        show chevalleyEilenbergDifferential _ q (z : L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] W) = 0 from
          LinearMap.mem_ker.mp z.2.2]
      exact (j.1.map_zero).symm
    let w : P.cocycles (ρ'.tprod σK) (lieTensorRepresentation π' σ) q :=
      ⟨z', hz', LinearMap.mem_ker.mpr hdz'⟩
    have hw : j.1.compAlternatingMap (w : L [⋀^Fin q]→ₗ[ℂ] V' ⊗[ℂ] W) ∈
        P.cocycles (ρ.tprod σK) (lieTensorRepresentation π σ) q := by
      change j.1.compAlternatingMap z' ∈ _
      rw [hzz]
      exact z.2
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [P.cohomologyMap_mk j q w hw]
    congr 1
    exact Subtype.ext hzz

/-- The relative cohomology with coefficients `V' ⊗ W` and `V ⊗ W` agree when `V'` maps
injectively onto a subspace of `V` containing every `K`-finite vector. -/
def cohomologyTensorEquivOfFiniteVectors (q : ℕ) :
    P.tensorCohomology ρ' π' σK σ q ≃ₗ[ℂ] P.tensorCohomology ρ π σK σ q :=
  LinearEquiv.ofBijective (P.cohomologyMap (tensorCoefficientIntertwiners σK σ ι) q)
    (P.cohomologyMap_tensor_bijective σK σ ι hι hrange q)

end Reduction

end Langlands.Archimedean.HarishChandraPair
