import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionGrowth

/-!
# Holomorphy of composite chart numerators

If the compact picture of the `K`-finite functions of a block induction does not depend on the
parameter and the block inductions of admissible blocks are admissible, then the numerators of a
family of maps of `(𝔤, K)`-modules carry the compact picture of a fixed `K`-finite function into
one finite-dimensional space. Hence the composite of two chart numerators, cut down to the image
of the compact picture, is entire in the parameter at every input and every point.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

/-! ### Orbit coordinates of a finite vector -/

section Orbit

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

/-- A finite vector `w` of a representation is the value at some `x₀` of a linear map
`T : ℂ^d → V` intertwining a matrix representation `τ` with `ρ`, whose matrix coefficients
are `τ(k)_{ij} = λ_i(ρ(k) v_j)` for vectors `v_j` and linear functionals `λ_i`. -/
theorem exists_intertwiner_of_isFiniteVector (w : V)
    (hw : Langlands.FiniteVectors.IsFiniteVector ρ w) :
    ∃ (d : ℕ) (τ : G →* Matrix (Fin d) (Fin d) ℂ) (T : (Fin d → ℂ) →ₗ[ℂ] V)
      (x₀ : Fin d → ℂ) (vec : Fin d → V) (coord : Fin d → V →ₗ[ℂ] ℂ),
      (∀ k i j, τ k i j = coord i (ρ k (vec j))) ∧
      (∀ k x, T (τ k *ᵥ x) = ρ k (T x)) ∧ T x₀ = w := by
  classical
  let W := Langlands.FiniteVectors.orbitSpan ρ w
  have : Module.Finite ℂ W := hw
  let e := Module.finBasis ℂ W
  have hext : ∀ i, ∃ g : V →ₗ[ℂ] ℂ, g.comp W.subtype = e.coord i :=
    fun i => LinearMap.exists_extend (e.coord i)
  choose coord hcoord using hext
  have hgx : ∀ i (x : W), coord i x = e.repr x i := by
    intro i x
    have := congrArg (fun f : W →ₗ[ℂ] ℂ => f x) (hcoord i)
    simpa using this
  let d := Module.finrank ℂ W
  let vec : Fin d → V := fun j => (e j : V)
  have hvec : ∀ j, vec j ∈ W := fun j => (e j).2
  have hsum : ∀ x ∈ W, ∑ i, coord i x • vec i = x := by
    intro x hx
    have h2 : ∑ i, ((e.repr ⟨x, hx⟩ i • e i : W) : V) = x := by
      rw [← Submodule.coe_sum, e.sum_repr]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [Submodule.coe_smul, show coord i x = e.repr ⟨x, hx⟩ i from hgx i ⟨x, hx⟩]
  have hcv : ∀ i j, coord i (vec j) = if i = j then 1 else 0 := by
    intro i j
    rw [hgx i (e j), Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hmem : ∀ (k : G) j, ρ k (vec j) ∈ W := fun k j =>
    (Langlands.FiniteVectors.orbitSubrepresentation ρ w).apply_mem_toSubmodule k (hvec j)
  have hrv : ∀ (k : G) j, ρ k (vec j) = ∑ i, coord i (ρ k (vec j)) • vec i :=
    fun k j => (hsum _ (hmem k j)).symm
  let M : G → Matrix (Fin d) (Fin d) ℂ := fun k => Matrix.of fun i j => coord i (ρ k (vec j))
  have hM1 : M 1 = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, map_one, Module.End.one_apply, hcv, Matrix.one_apply]
  have hMmul : ∀ k k', M (k * k') = M k * M k' := by
    intro k k'
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.of_apply, map_mul, Module.End.mul_apply]
    conv_lhs => rw [hrv k' j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  let τ : G →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := M
      map_one' := hM1
      map_mul' := hMmul }
  let T : (Fin d → ℂ) →ₗ[ℂ] V :=
    { toFun := fun x => ∑ j, x j • vec j
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨d, τ, T, fun j => coord j w, vec, coord, fun k i j => rfl, fun k x => ?_, ?_⟩
  · change ∑ i, (M k *ᵥ x) i • vec i = ρ k (∑ j, x j • vec j)
    rw [map_sum]
    have h : ∀ j, ρ k (x j • vec j) = ∑ i, (x j * M k i j) • vec i := by
      intro j
      rw [map_smul, hrv k j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      rfl
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  · exact hsum w (Langlands.FiniteVectors.self_mem_orbitSpan ρ w)

end Orbit

/-! ### Differentiability through a finite-dimensional space -/

/-- If `v t` stays in a finite-dimensional space `V` on which a family of linear functionals
`e i` separates vectors, each `e i (v t)` is differentiable in `t`, and `t ↦ L t w` is
differentiable for each `w ∈ V`, then `t ↦ L t (v t)` is differentiable. -/
theorem differentiable_apply_of_mem_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ι : Type*} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : ι → W →ₗ[ℂ] ℂ) (V : Submodule ℂ W) [FiniteDimensional ℂ V]
    (he : ∀ v ∈ V, (∀ i, e i v = 0) → v = 0) (v : E → W) (hv : ∀ t, v t ∈ V)
    (hdv : ∀ i, Differentiable ℂ fun t => e i (v t)) (L : E → W →ₗ[ℂ] ℂ)
    (hL : ∀ w ∈ V, Differentiable ℂ fun t => L t w) :
    Differentiable ℂ fun t => L t (v t) := by
  classical
  let b := Module.finBasis ℂ V
  have hext : ∀ c, ∃ g : W →ₗ[ℂ] ℂ, g.comp V.subtype = b.coord c :=
    fun c => LinearMap.exists_extend (b.coord c)
  choose ℓ hℓ using hext
  have hℓx : ∀ c (x : V), ℓ c x = b.repr x c := by
    intro c x
    have := congrArg (fun f : V →ₗ[ℂ] ℂ => f x) (hℓ c)
    simpa using this
  choose m p a hpa using fun c => Langlands.Archimedean.exists_sum_of_separating e V he (ℓ c)
  have hexp : ∀ t, v t = ∑ c, ℓ c (v t) • (b c : W) := by
    intro t
    have h2 : ∑ c, ((b.repr ⟨v t, hv t⟩ c • b c : V) : W) = v t := by
      rw [← Submodule.coe_sum, b.sum_repr]
    refine (Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h2).symm
    rw [Submodule.coe_smul, hℓx c ⟨v t, hv t⟩]
  have hfun : (fun t => L t (v t)) =
      fun t => ∑ c, (∑ i, a c i * e (p c i) (v t)) * L t (b c) := by
    funext t
    conv_lhs => rw [hexp t]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul, hpa c (v t) (hv t)]
  rw [hfun]
  refine Differentiable.fun_sum fun c _ => Differentiable.mul ?_ (hL _ (b c).2)
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hdv _)

/-! ### Transport between parameters -/

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The compact picture of the right translate of `f` by `k ∈ K` is the compact picture of `f`
translated by `k` on the right on `K`. -/
theorem compactRestriction_inducedRep_apply {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : Matrix.unitaryGroup (Fin N) F) (k' : unitaryCompact F N)
    (m : B.Levi F) :
    compactRestriction (inducedRep π s k f) k' m =
      compactRestriction f (k' * ⟨Unitary.toUnits k, k.2⟩) m := by
  rw [compactRestriction_apply', compactRestriction_apply']
  change _ * (f : Langlands.GeneralLinear N F → ℂ)
      (B.leviEmbedding F m * (k' : Langlands.GeneralLinear N F) * Unitary.toUnits k) =
    _ * (f : Langlands.GeneralLinear N F → ℂ)
      (B.leviEmbedding F m * ((k' : Langlands.GeneralLinear N F) * Unitary.toUnits k))
  rw [mul_assoc]

/-- Evaluation of a function on `K × M` at a point. -/
def chartEval (k : unitaryCompact F N) (m : B.Levi F) : CompactChart F B →ₗ[ℂ] ℂ where
  toFun φ := φ k m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Transport

variable (hB : CompactPictureParameterIndependenceFor F)

/-- The linear isomorphism from the `K`-finite functions of `I(π, s)` to those of `I(π, t)`
with the same compact picture. -/
def flatTransport (π : Blocks F B) (s t : Fin B.length → ℂ) :
    inducedKFinite π s →ₗ[ℂ] inducedKFinite π t :=
  (compactRestrictionEquivRange π t).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ (hB N B π s t)).toLinearMap ∘ₗ
      (compactRestrictionEquivRange π s).toLinearMap

/-- Flat transport keeps the compact picture. -/
theorem compactRestriction_flatTransport (π : Blocks F B) (s t : Fin B.length → ℂ)
    (f : inducedKFinite π s) :
    compactRestriction (flatTransport hB π s t f) = compactRestriction f :=
  congrArg Subtype.val ((compactRestrictionEquivRange π t).apply_symm_apply
    (LinearEquiv.ofEq _ _ (hB N B π s t) (compactRestrictionEquivRange π s f)))

/-- Flat transport commutes with the action of `K`. -/
theorem flatTransport_inducedRep (π : Blocks F B) (s t : Fin B.length → ℂ)
    (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    flatTransport hB π s t (inducedRep π s k f) = inducedRep π t k (flatTransport hB π s t f) := by
  apply compactRestriction_injective t
  funext k' m
  rw [compactRestriction_flatTransport, compactRestriction_inducedRep_apply,
    compactRestriction_inducedRep_apply, compactRestriction_flatTransport]

include hB in
/-- The numerators `T t` of a family of `(𝔤, K)`-maps out of `I(π, θ t)` carry the functions
with the compact picture of a fixed `f₀` to functions whose compact pictures lie in one
finite-dimensional space. -/
theorem exists_finiteDimensional_compactRestriction_family (hC : InducedAdmissibilityFor F)
    {B' : BlockShape N} (π : Blocks F B) (π' : Blocks F B')
    (hπ' : ∀ i, IsAdmissibleGKModule (π' i).gkRep) {ι : Type*} (θ : ι → Fin B.length → ℂ)
    (θ' : ι → Fin B'.length → ℂ) (T : ∀ t, InducedMap π (θ t) π' (θ' t))
    (s₀ : Fin B.length → ℂ) (f₀ : inducedKFinite π s₀) :
    ∃ V : Submodule ℂ (CompactChart F B'), FiniteDimensional ℂ V ∧
      ∀ t (f : inducedKFinite π (θ t)), compactRestriction f = compactRestriction f₀ →
        compactRestriction
          ((T t : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite π' (θ' t)) f) ∈ V := by
  obtain ⟨d, τ, E, x₀, vec, coord, hτ, hE, hx₀⟩ :=
    exists_intertwiner_of_isFiniteVector (inducedRep π s₀) f₀
      (kFiniteRep_isFiniteVector (inducedSpace π s₀)
        (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) f₀)
  have hτc : Continuous τ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h : (fun k => τ k i j) = fun k => coord i (inducedRep π s₀ k (vec j)) :=
      funext fun k => hτ k i j
    rw [h]
    exact kFiniteRep_continuous (inducedSpace π s₀) (fun _ hf => hf.1)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) (vec j) (coord i)
  have hH := hC N B' π' hπ' 0 d τ hτc
  let ev : ((Fin d → ℂ) →ₗ[ℂ] inducedKFinite π' 0) →ₗ[ℂ] CompactChart F B' :=
    (compactRestriction (π := π') (s := 0)).comp (LinearMap.applyₗ x₀)
  refine ⟨(gkIntertwiners (inducedRep π' 0) d τ).map ev, Module.Finite.map _ ev,
    fun t f hf => ?_⟩
  let G : (Fin d → ℂ) →ₗ[ℂ] inducedKFinite π' 0 :=
    flatTransport hB π' (θ' t) 0 ∘ₗ
      (T t : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite π' (θ' t)) ∘ₗ
        flatTransport hB π s₀ (θ t) ∘ₗ E
  have hG : G ∈ gkIntertwiners (inducedRep π' 0) d τ := by
    intro k x
    simp only [G, LinearMap.comp_apply]
    rw [hE, flatTransport_inducedRep, (HarishChandraPair.mem_coefficientIntertwiners.mp (T t).2).1,
      flatTransport_inducedRep]
  have hf₀ : flatTransport hB π s₀ (θ t) f₀ = f :=
    compactRestriction_injective _ (by rw [compactRestriction_flatTransport, hf])
  refine ⟨G, hG, ?_⟩
  change compactRestriction (G x₀) = _
  simp only [G, LinearMap.comp_apply]
  rw [hx₀, hf₀, compactRestriction_flatTransport]

include hB in
/-- The composite `t ↦ L₁(α t) (L₂(t) ψ)` of two chart numerators is entire at every point
of `K × M` when `ψ` is the compact picture of a `K`-finite function and the target blocks of
the second presentation are admissible. -/
theorem differentiable_chartNumerator_comp (hC : InducedAdmissibilityFor F)
    {B' B'' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'} {π'' : Blocks F B''}
    (hπ' : ∀ i, IsAdmissibleGKModule (π' i).gkRep) {ι κ : Type} [Fintype ι] [Fintype κ]
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    {θ₁ : (κ → ℂ) → Fin B'.length → ℂ} {θ₁' : (κ → ℂ) → Fin B''.length → ℂ}
    (P₂ : MeromorphicFamily π π' θ θ') (P₁ : MeromorphicFamily π' π'' θ₁ θ₁')
    (α : (ι → ℂ) → κ → ℂ) (hα : Differentiable ℂ α) (s₀ : Fin B.length → ℂ)
    {ψ : CompactChart F B} (hψ : ψ ∈ LinearMap.range (compactRestriction (π := π) (s := s₀)))
    (k : unitaryCompact F N) (m : B''.Levi F) :
    Differentiable ℂ fun t => P₁.chartNumerator (α t) (P₂.chartNumerator t ψ) k m := by
  obtain ⟨f₀, rfl⟩ := hψ
  obtain ⟨V, hVfin, hV⟩ := exists_finiteDimensional_compactRestriction_family hB hC π π' hπ'
    θ θ' P₂.num s₀ f₀
  have hv : ∀ t, P₂.chartNumerator t (compactRestriction f₀) ∈ V := by
    intro t
    have hmem : compactRestriction f₀ ∈
        LinearMap.range (compactRestriction (π := π) (s := θ t)) := by
      rw [← hB N B π s₀ (θ t)]
      exact LinearMap.mem_range_self _ f₀
    obtain ⟨f, hf⟩ := hmem
    rw [← hf, ← P₂.chart t f]
    exact hV t f hf
  refine differentiable_apply_of_mem_finiteDimensional
    (fun p : unitaryCompact F N × B'.Levi F => chartEval p.1 p.2) V ?_
    (fun t => P₂.chartNumerator t (compactRestriction f₀)) hv
    (fun p : unitaryCompact F N × B'.Levi F => P₂.chartNumerator_differentiable _ p.1 p.2)
    (fun t => (chartEval k m).comp (P₁.chartNumerator (α t)))
    (fun w _ => (P₁.chartNumerator_differentiable w k m).comp hα)
  intro v _ hv0
  funext k' m'
  exact hv0 (k', m')

end Transport

end Langlands.NormalizedIntertwining.Archimedean
