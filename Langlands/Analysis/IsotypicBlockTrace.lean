import Langlands.Analysis.CompactAveragedInner
import Langlands.Analysis.HilbertSumTraceProof
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-!
# Traces along a decomposition into finite-dimensional invariant blocks

Let a compact group `K` act on a complex Hilbert space `E` by a jointly continuous
representation `σ`, let `M ⊆ E` be a dense `σ`-stable subspace with the restricted
representation `ρ`, and let `p i` (`i ∈ I`) be a family of pairwise orthogonal idempotents on
`M` with finite-dimensional ranges, commuting with `ρ`, mapping every `ρ`-stable subspace into
itself and summing to the identity on every vector (finitely many nonzero terms). The model
case is the family of projections of the space of `K`-finite vectors onto its isotypic
components.

The ranges of the `p i` are not orthogonal for the inner product of `E`, but they are for the
`K`-averaged inner product (`Langlands.Analysis.CompactAveragedInner`): the orthogonal
projection onto the range of `p i` for the averaged inner product restricts to `p i` on `M`
(`starProjection_map_range_apply`). Hence they form a Hilbert sum for the averaged inner
product, and for every trace-class `T` on `E` there are bounded maps `ℓ i : E → range (p i)`
extending the `p i` such that the traces of the finite-dimensional blocks
`ℓ i ∘ T ∘ (inclusion of range (p i))` sum to the operator trace of `T`
(`exists_hasSum_blockTrace`).
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Analysis.CompactAveragedInner
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.IsotypicBlockTrace

section Projection

variable {K : Type*} [Group K] {V F : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (ρ : Representation ℂ K V) (J : V →ₗ[ℂ] F) (τ : K → F →L[ℂ] F)

/-- Let `J : V → F` intertwine a representation `ρ` with operators `τ k` preserving the inner
product of `F`. For an idempotent `p` commuting with `ρ` and mapping every `ρ`-stable subspace
into itself, the orthogonal projection onto `J (range p)` sends `J v` to `J (p v)`. -/
theorem starProjection_map_range_apply
    (hτ : ∀ k x y, ⟪τ k x, τ k y⟫_ℂ = ⟪x, y⟫_ℂ) (hJτ : ∀ k v, J (ρ k v) = τ k (J v))
    (p : V →ₗ[ℂ] V) (hidem : ∀ v, p (p v) = p v) (hcomm : ∀ k v, p (ρ k v) = ρ k (p v))
    (hsub : ∀ N : Submodule ℂ V, (∀ k, ∀ v ∈ N, ρ k v ∈ N) → ∀ v ∈ N, p v ∈ N)
    [((LinearMap.range p).map J).HasOrthogonalProjection] (v : V) :
    ((LinearMap.range p).map J).starProjection (J v) = J (p v) := by
  set S := (LinearMap.range p).map J with hS
  have hrange : ∀ k, ∀ w ∈ LinearMap.range p, ρ k w ∈ LinearMap.range p := by
    rintro k _ ⟨u, rfl⟩
    exact ⟨ρ k u, hcomm k u⟩
  let N : Submodule ℂ V := Sᗮ.comap J
  have hN : ∀ k, ∀ u ∈ N, ρ k u ∈ N := by
    intro k u hu
    change J (ρ k u) ∈ Sᗮ
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, hw, rfl⟩
    have hkw : ρ k (ρ k⁻¹ w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hw' : J w = τ k (J (ρ k⁻¹ w)) := by rw [← hJτ, hkw]
    rw [hJτ, hw', hτ]
    exact Submodule.inner_right_of_mem_orthogonal
      (show J (ρ k⁻¹ w) ∈ S from ⟨ρ k⁻¹ w, hrange _ _ hw, rfl⟩) hu
  obtain ⟨z, hz, hzS⟩ := Submodule.mem_map.mp (S.starProjection_apply_mem (J v))
  obtain ⟨z', rfl⟩ := hz
  have hvz : v - p z' ∈ N := by
    change J (v - p z') ∈ Sᗮ
    rw [map_sub, hzS]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hp : p v - p z' ∈ N := by
    have := hsub N hN _ hvz
    rwa [map_sub, hidem] at this
  have hmem : J (p v - p z') ∈ S :=
    ⟨p v - p z', (LinearMap.range p).sub_mem (LinearMap.mem_range_self p v)
      (LinearMap.mem_range_self p z'), rfl⟩
  have h0 : J (p v - p z') = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem hp)
  rw [map_sub, sub_eq_zero] at h0
  rw [← hzS, h0]

/-- Under the hypotheses of `starProjection_map_range_apply`, if `p ∘ q = 0` then
`J (range p)` and `J (range q)` are orthogonal. -/
theorem isOrtho_map_range
    (hτ : ∀ k x y, ⟪τ k x, τ k y⟫_ℂ = ⟪x, y⟫_ℂ) (hJτ : ∀ k v, J (ρ k v) = τ k (J v))
    (p q : V →ₗ[ℂ] V) (hidem : ∀ v, p (p v) = p v) (hcomm : ∀ k v, p (ρ k v) = ρ k (p v))
    (hsub : ∀ N : Submodule ℂ V, (∀ k, ∀ v ∈ N, ρ k v ∈ N) → ∀ v ∈ N, p v ∈ N)
    [((LinearMap.range p).map J).HasOrthogonalProjection] (hpq : ∀ v, p (q v) = 0) :
    (LinearMap.range p).map J ⟂ (LinearMap.range q).map J := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [← Submodule.starProjection_apply_eq_zero_iff,
    starProjection_map_range_apply ρ J τ hτ hJτ p hidem hcomm hsub, hpq, map_zero]

/-- A family of idempotents `p i` on `V` adapted to a representation `ρ`: pairwise orthogonal,
with finite-dimensional ranges, commuting with `ρ`, mapping every `ρ`-stable subspace into itself,
and summing to the identity on each vector with finitely many nonzero terms. -/
structure IsBlockFamily {I : Type*} (p : I → V →ₗ[ℂ] V) : Prop where
  idem : ∀ i v, p i (p i v) = p i v
  orth : ∀ i j, i ≠ j → ∀ v, p i (p j v) = 0
  fin : ∀ i, FiniteDimensional ℂ (LinearMap.range (p i))
  comm : ∀ i k v, p i (ρ k v) = ρ k (p i v)
  sub : ∀ i (N : Submodule ℂ V), (∀ k, ∀ v ∈ N, ρ k v ∈ N) → ∀ v ∈ N, p i v ∈ N
  sum : ∀ v, ∃ s : Finset I, v = ∑ i ∈ s, p i v

omit [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
/-- The range of a conjugate `e ∘ f ∘ e⁻¹` is the image of the range of `f`. -/
theorem range_conj {V' : Type*} [AddCommGroup V'] [Module ℂ V'] (e : V ≃ₗ[ℂ] V')
    (f : V →ₗ[ℂ] V) : LinearMap.range (e.conj f) = (LinearMap.range f).map (e : V →ₗ[ℂ] V') := by
  rw [LinearEquiv.conj_apply, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_comp]

omit [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
variable {ρ} in
/-- A block family transported along an equivariant linear equivalence. -/
theorem IsBlockFamily.conj {I : Type*} {p : I → V →ₗ[ℂ] V} (hp : IsBlockFamily ρ p)
    {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {ρ' : Representation ℂ K V'} (e : V ≃ₗ[ℂ] V')
    (he : ∀ k v, e (ρ k v) = ρ' k (e v)) : IsBlockFamily ρ' fun i => e.conj (p i) := by
  have he' : ∀ k v', e.symm (ρ' k v') = ρ k (e.symm v') := fun k v' =>
    e.injective (by rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  refine ⟨fun i v => ?_, fun i j hij v => ?_, fun i => ?_, fun i k v => ?_, fun i N hN v hv => ?_,
    fun v => ?_⟩
  · simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hp.idem]
  · simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hp.orth i j hij,
      map_zero]
  · have := hp.fin i
    rw [range_conj]
    exact Module.Finite.map _ _
  · simp only [LinearEquiv.conj_apply_apply, he', hp.comm, he]
  · have hN' : ∀ k, ∀ u ∈ N.comap (e : V →ₗ[ℂ] V'), ρ k u ∈ N.comap (e : V →ₗ[ℂ] V') := by
      intro k u hu
      change e (ρ k u) ∈ N
      rw [he]
      exact hN k _ hu
    have hmem : e.symm v ∈ N.comap (e : V →ₗ[ℂ] V') := by
      change e (e.symm v) ∈ N
      rwa [LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.conj_apply_apply]
    exact hp.sub i _ hN' _ hmem
  · obtain ⟨s, hs⟩ := hp.sum (e.symm v)
    refine ⟨s, ?_⟩
    simp only [LinearEquiv.conj_apply_apply]
    rw [← map_sum, ← hs, LinearEquiv.apply_symm_apply]

end Projection

section Main

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Block decomposition of the trace.** Let `σ` be a jointly continuous representation of a
compact group `K` on a complex Hilbert space `E`, `μ` a left-invariant probability measure on
`K`, `M` a dense subspace with a representation `ρ` restricting `σ`, and `p` a block family for
`ρ` (`IsBlockFamily`). For every trace-class
`T` on `E` there are bounded maps `ℓ i : E → range (p i)` restricting to `p i` on `M` such that
the traces of the blocks `ℓ i ∘ T` on `range (p i)` sum to the operator trace of `T`. -/
theorem exists_hasSum_blockTrace (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (σ : K →* (E →L[ℂ] E)) (hσ : Continuous fun p : K × E => σ p.1 p.2)
    (M : Submodule ℂ E) (hM : Dense (M : Set E)) (ρ : Representation ℂ K M)
    (hρ : ∀ k m, ((ρ k m : M) : E) = σ k m)
    {I : Type*} (p : I → M →ₗ[ℂ] M) (hp : IsBlockFamily ρ p)
    (T : E →L[ℂ] E) (hT : IsTraceClass T) :
    ∃ ℓ : ∀ i, E →L[ℂ] LinearMap.range (p i),
      (∀ i (m : M), ((ℓ i m : LinearMap.range (p i)) : M) = p i m) ∧
      HasSum (fun i => LinearMap.trace ℂ (LinearMap.range (p i))
          ((ℓ i : E →ₗ[ℂ] LinearMap.range (p i)) ∘ₗ (T : E →ₗ[ℂ] E) ∘ₗ M.subtype ∘ₗ
            (LinearMap.range (p i)).subtype))
        (operatorTrace T) := by
  have : Fact (Continuous fun p : K × E => σ p.1 p.2) := ⟨hσ⟩
  have hfin := hp.fin
  let A : E ≃L[ℂ] AveragedSpace σ μ := toAveragedL
  let J : M →ₗ[ℂ] AveragedSpace σ μ := (A : E →ₗ[ℂ] AveragedSpace σ μ) ∘ₗ M.subtype
  have hJ : Function.Injective J := A.injective.comp Subtype.val_injective
  let τ : K → AveragedSpace σ μ →L[ℂ] AveragedSpace σ μ := fun k =>
    (A : E →L[ℂ] AveragedSpace σ μ) ∘L σ k ∘L (A.symm : AveragedSpace σ μ →L[ℂ] E)
  have hτ : ∀ k x y, ⟪τ k x, τ k y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro k x y
    obtain ⟨x, rfl⟩ := A.surjective x
    obtain ⟨y, rfl⟩ := A.surjective y
    simp only [τ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    exact inner_toAveraged_map k x y
  have hJτ : ∀ k m, J (ρ k m) = τ k (J m) := by
    intro k m
    simp only [J, τ, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hρ]
    rfl
  let S : I → Submodule ℂ (AveragedSpace σ μ) := fun i => (LinearMap.range (p i)).map J
  have : ∀ i, FiniteDimensional ℂ (S i) := fun i => Module.Finite.map _ _
  have : ∀ i, CompleteSpace (S i) := fun i => FiniteDimensional.complete ℂ _
  have hproj : ∀ i m, (S i).starProjection (J m) = J (p i m) := fun i m =>
    starProjection_map_range_apply ρ J τ hτ hJτ (p i) (hp.idem i) (hp.comm i) (hp.sub i) m
  have hW : IsHilbertSum ℂ (fun i => S i) (fun i => (S i).subtypeₗᵢ) := by
    refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr fun i j hij => ?_) ?_
    · exact isOrtho_map_range ρ J τ hτ hJτ (p i) (p j) (hp.idem i) (hp.comm i) (hp.sub i)
        (hp.orth i j hij)
    · have h1 : M.map (A : E →ₗ[ℂ] AveragedSpace σ μ) ≤ ⨆ i, S i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs⟩ := hp.sum ⟨x, hx⟩
        have hAx : (A : E →ₗ[ℂ] AveragedSpace σ μ) x = J ⟨x, hx⟩ := rfl
        rw [hAx, hs, map_sum]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.mem_iSup_of_mem i ⟨p i _, LinearMap.mem_range_self _ _, rfl⟩
      have h2 : (M.map (A : E →ₗ[ℂ] AveragedSpace σ μ)).topologicalClosure = ⊤ := by
        rw [← Submodule.dense_iff_topologicalClosure_eq_top, Submodule.map_coe]
        exact A.surjective.denseRange.dense_image A.continuous hM
      rw [← h2]
      exact Submodule.topologicalClosure_mono h1
  let B : AveragedSpace σ μ →L[ℂ] AveragedSpace σ μ :=
    ((A : E →L[ℂ] AveragedSpace σ μ).comp T).comp (A.symm : AveragedSpace σ μ →L[ℂ] E)
  have hcyc := operatorTraceCyclicity E (AveragedSpace σ μ) T A A.symm hT
  have hB : IsTraceClass B := hcyc.1
  have htrB : operatorTrace B = operatorTrace T := by
    rw [hcyc.2.2, ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.comp_id]
  obtain ⟨-, hsumB⟩ := hilbertSum_trace_hasSum S hW B hB
  let φ : ∀ i, LinearMap.range (p i) ≃ₗ[ℂ] S i := fun i =>
    Submodule.equivMapOfInjective J hJ _
  let ℓ : ∀ i, E →L[ℂ] LinearMap.range (p i) := fun i =>
    ((φ i).symm.toContinuousLinearEquiv : S i →L[ℂ] LinearMap.range (p i)) ∘L
      (S i).orthogonalProjectionOnto ∘L (A : E →L[ℂ] AveragedSpace σ μ)
  have hℓ : ∀ i (m : M), ((ℓ i m : LinearMap.range (p i)) : M) = p i m := by
    intro i m
    have h : (S i).orthogonalProjectionOnto (A m) = φ i ⟨p i m, LinearMap.mem_range_self _ _⟩ :=
      Subtype.ext (hproj i m)
    change (((φ i).symm ((S i).orthogonalProjectionOnto (A m)) : LinearMap.range (p i)) : M) = _
    rw [h, LinearEquiv.symm_apply_apply]
  refine ⟨ℓ, hℓ, ?_⟩
  rw [← htrB]
  convert hsumB using 1
  funext i
  rw [Langlands.TraceFormula.IsotypicTrace.operatorTrace_eq_linearMap_trace,
    ← LinearMap.trace_conj' _ (φ i)]
  congr 1
  apply LinearMap.ext
  intro s
  obtain ⟨v, rfl⟩ := (φ i).surjective s
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change (φ i) ((φ i).symm ((S i).orthogonalProjectionOnto (A (T ((v : M) : E))))) =
    (S i).orthogonalProjectionOnto (A (T (A.symm (A ((v : M) : E)))))
  rw [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

end Main

section Compare

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

/-- **Comparison of blocks.** Let `q₁`, `q₂` be endomorphisms with finite-dimensional ranges of
subspaces `M₁ ⊆ E₁`, `M₂ ⊆ E₂` of two inner product spaces, matched by a linear isomorphism
`e : M₁ ≃ M₂` (`q₂ ∘ e = e ∘ q₁`), and let `ℓ₁`, `ℓ₂` be bounded maps onto their ranges
restricting to `q₁`, `q₂`. If bounded operators `T₁`, `T₂` satisfy `ψ₁ (T₁ m) = ψ₂ (T₂ (e m))`
for `m ∈ M₁` whenever the continuous functionals `ψ₁`, `ψ₂` satisfy `ψ₁ m = ψ₂ (e m)` on `M₁`,
then the blocks `ℓ₁ ∘ T₁` and `ℓ₂ ∘ T₂` on the ranges of `q₁` and `q₂` have equal traces. -/
theorem trace_block_eq {M₁ : Submodule ℂ E₁} {M₂ : Submodule ℂ E₂}
    (q₁ : M₁ →ₗ[ℂ] M₁) (q₂ : M₂ →ₗ[ℂ] M₂) [FiniteDimensional ℂ (LinearMap.range q₁)]
    [FiniteDimensional ℂ (LinearMap.range q₂)] (e : M₁ ≃ₗ[ℂ] M₂)
    (hq : ∀ m, q₂ (e m) = e (q₁ m))
    (ℓ₁ : E₁ →L[ℂ] LinearMap.range q₁) (ℓ₂ : E₂ →L[ℂ] LinearMap.range q₂)
    (hℓ₁ : ∀ m : M₁, ((ℓ₁ m : LinearMap.range q₁) : M₁) = q₁ m)
    (hℓ₂ : ∀ m : M₂, ((ℓ₂ m : LinearMap.range q₂) : M₂) = q₂ m)
    (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂)
    (hT : ∀ (ψ₁ : E₁ →L[ℂ] ℂ) (ψ₂ : E₂ →L[ℂ] ℂ), (∀ m : M₁, ψ₁ m = ψ₂ (e m)) →
      ∀ m : M₁, ψ₁ (T₁ m) = ψ₂ (T₂ (e m))) :
    LinearMap.trace ℂ (LinearMap.range q₁)
        ((ℓ₁ : E₁ →ₗ[ℂ] LinearMap.range q₁) ∘ₗ (T₁ : E₁ →ₗ[ℂ] E₁) ∘ₗ M₁.subtype ∘ₗ
          (LinearMap.range q₁).subtype) =
      LinearMap.trace ℂ (LinearMap.range q₂)
        ((ℓ₂ : E₂ →ₗ[ℂ] LinearMap.range q₂) ∘ₗ (T₂ : E₂ →ₗ[ℂ] E₂) ∘ₗ M₂.subtype ∘ₗ
          (LinearMap.range q₂).subtype) := by
  have hcomp : q₂ ∘ₗ (e : M₁ →ₗ[ℂ] M₂) = (e : M₁ →ₗ[ℂ] M₂) ∘ₗ q₁ := LinearMap.ext hq
  have hrange : (LinearMap.range q₁).map (e : M₁ →ₗ[ℂ] M₂) = LinearMap.range q₂ := by
    rw [← LinearMap.range_comp, ← hcomp,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
  let ec := e.ofSubmodules _ _ hrange
  have hec : ∀ x, ((ec x : LinearMap.range q₂) : M₂) = e x := fun x => rfl
  rw [← LinearMap.trace_conj' _ ec]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := ec.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  let ψ₁ : E₁ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (φ ∘ₗ ec.toLinearMap) ∘L ℓ₁
  let ψ₂ : E₂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap φ ∘L ℓ₂
  have hkey : ∀ m : M₁, ψ₁ m = ψ₂ (e m) := by
    intro m
    change φ (ec (ℓ₁ m)) = φ (ℓ₂ (e m : E₂))
    congr 1
    apply Subtype.ext
    rw [hec, hℓ₁ m, hℓ₂ (e m), hq]
  have h := hT ψ₁ ψ₂ hkey x
  change φ (ec (ℓ₁ (T₁ ((x : M₁) : E₁)))) = φ (ℓ₂ (T₂ ((e x : M₂) : E₂))) at h
  rw [← hec] at h
  exact h

end Compare

end Langlands.Analysis.IsotypicBlockTrace
