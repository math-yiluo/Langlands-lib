import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.CompactCentreTraceTransfer

/-! # The limit datum of a connected group -/

noncomputable section

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

section Equivalent

variable {π π' : FrechetRepresentation.{v, w} G} (e : π.Space ≃L[ℂ] π'.Space)
  (he : ∀ (g : G) (x : π.Space), e (π.action g x) = π'.action g (e x))

include he

private theorem hasLieDerivative_of_intertwiner {X : R.lieAlgebra} {x dx : π.Space}
    (h : HasLieDerivativeFrechet R π X x dx) :
    HasLieDerivativeFrechet R π' X (e x) (e dx) := by
  have ht := (e.continuous.tendsto dx).comp h
  apply ht.congr
  intro t
  let eR : π.Space →L[ℝ] π'.Space := e.toContinuousLinearMap.restrictScalars ℝ
  change eR (t⁻¹ • (π.action (R.exp (t • X)) x - x)) =
    t⁻¹ • (π'.action (R.exp (t • X)) (e x) - e x)
  rw [map_smul]
  change t⁻¹ • e (π.action (R.exp (t • X)) x - x) = _
  rw [map_sub, he]

private theorem map_mem_harishChandraSpace {x : π.Space}
    (hx : x ∈ harishChandraSpace R π) :
    e x ∈ harishChandraSpace R π' := by
  let T : Representation.IntertwiningMap (π.linearRepresentation.comp R.maximalCompact.subtype)
      (π'.linearRepresentation.comp R.maximalCompact.subtype) :=
    ⟨e.toLinearEquiv.toLinearMap, fun k => LinearMap.ext (he (k : G))⟩
  refine (mem_harishChandraSpace_iff R π' (e x)).mpr ⟨(HarishChandraSpace.kFinite hx).map T, ?_⟩
  have hs := (mem_smoothVectorsFrechet_iff R π x).mp (HarishChandraSpace.smooth hx)
  apply (mem_smoothVectorsFrechet_iff R π' (e x)).mpr
  have hi (Xs : List R.lieAlgebra) : iteratedLieDerivativeFrechet R π' Xs (e x) =
      e (iteratedLieDerivativeFrechet R π Xs x) := by
    induction Xs with
    | nil => rfl
    | cons X Xs ih =>
      rw [iteratedLieDerivativeFrechet_cons, ih]
      exact (hasLieDerivative_of_intertwiner R e he ((hs Xs).1 X)).lieDerivativeFrechet_eq
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · rw [hi, hi]
    exact hasLieDerivative_of_intertwiner R e he ((hs Xs).1 X)
  · rw [hi]
    simpa only [Function.comp_def, he] using e.continuous.comp (hs Xs).2

omit [IsTopologicalGroup G] in
private theorem symm_intertwiner (g : G) (x : π'.Space) :
    e.symm (π'.action g x) = π.action g (e.symm x) := by
  apply e.injective
  simp [he]

private def harishChandraEquiv :
    harishChandraSpace R π ≃ₗ[ℂ] harishChandraSpace R π' :=
  e.toLinearEquiv.ofSubmodules _ _ (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact map_mem_harishChandraSpace R e he hy
    · intro hx
      exact ⟨e.symm x, map_mem_harishChandraSpace R e.symm (symm_intertwiner e he) hx,
        e.apply_symm_apply x⟩)

private theorem harishChandraEquiv_K
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hHC : IsHarishChandraModuleOf R π ρ d) (k : R.maximalCompact)
    (x : harishChandraSpace R π) :
    harishChandraEquiv R e he (ρ k x) =
      harishChandraKAction R π' k (harishChandraEquiv R e he x) := by
  apply Subtype.ext
  change e (ρ k x : π.Space) = π'.action (k : G) (e x)
  rw [hHC.1, he]

private theorem harishChandraEquiv_lie
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hHC : IsHarishChandraModuleOf R π ρ d) (Y : R.complexLieAlgebra)
    (x : harishChandraSpace R π) :
    harishChandraEquiv R e he (d Y x) =
      harishChandraLieAction R π' Y (harishChandraEquiv R e he x) := by
  have h (X : R.lieAlgebra) :
      harishChandraEquiv R e he (d ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
        harishChandraLieAction R π' ((1 : ℂ) ⊗ₜ[ℝ] X)
          (harishChandraEquiv R e he x) := by
    apply Subtype.ext
    rw [harishChandraLieAction_tmul, one_smul, coe_harishChandraLieOperator]
    change e (d ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) = _
    rw [hHC.2.1]
    exact (hasLieDerivative_of_intertwiner R e he
      (hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth x.2) X)).lieDerivativeFrechet_eq.symm
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    rw [show z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, h X]
  | add Y Z hY hZ => simp only [map_add, LinearMap.add_apply, hY, hZ]

end Equivalent

/-- The limit predicate depends only on the Hilbert representation up to continuous
complex-linear equivalence. -/
theorem isLimitOfDiscreteSeries_of_equivalent {π π' : HilbertRepresentation.{v, w} G}
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (heq : π.IsEquivalent π')
    (h : R.IsLimitOfDiscreteSeries 𝔱 lam Δ π) : R.IsLimitOfDiscreteSeries 𝔱 lam Δ π' := by
  obtain ⟨e, he⟩ := heq
  obtain ⟨ht, hlam, hΔ, hdom, mu, hmu, hmudom, hreg, ms, bs, m, σ, hσ,
    F, hF, hirr, χ, hχ, ρ, d, ρσ, dσ, ρF, dF, hHC, hHCσ, hHCF, hf, hT⟩ := h
  let E := harishChandraEquiv (π := π.toFrechet) (π' := π'.toFrechet) R e he
  refine ⟨ht, hlam, hΔ, hdom, mu, hmu, hmudom, hreg, ms, bs, m, σ, hσ, F, hF, hirr,
    χ, hχ, harishChandraKAction R π'.toFrechet, harishChandraLieAction R π'.toFrechet,
    ρσ, dσ, ρF, dF, isHarishChandraModuleOf_harishChandra R π'.toFrechet, hHCσ, hHCF, hf, ?_⟩
  obtain ⟨T, hinj, hK, hlie, hrange⟩ := hT
  refine ⟨T.comp E.symm.toLinearMap, hinj.comp E.symm.injective, ?_, ?_, ?_⟩
  · intro k x
    obtain ⟨y, rfl⟩ := E.surjective x
    change T (E.symm (harishChandraKAction R π'.toFrechet k (E y))) =
      tensorKRepresentation ρσ ρF k (T (E.symm (E y)))
    have hcov : E (ρ k y) = harishChandraKAction R π'.toFrechet k (E y) :=
      harishChandraEquiv_K (π := π.toFrechet) (π' := π'.toFrechet) R e he hHC k y
    rw [← hcov, E.symm_apply_apply, E.symm_apply_apply, hK]
  · intro Y x
    obtain ⟨y, rfl⟩ := E.surjective x
    change T (E.symm (harishChandraLieAction R π'.toFrechet Y (E y))) =
      tensorLieAction dσ dF Y (T (E.symm (E y)))
    have hcov : E (d Y y) = harishChandraLieAction R π'.toFrechet Y (E y) :=
      harishChandraEquiv_lie (π := π.toFrechet) (π' := π'.toFrechet) R e he hHC Y y
    rw [← hcov, E.symm_apply_apply, E.symm_apply_apply, hlie]
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr E.symm.surjective,
      Submodule.map_top, hrange]

/-- When the group is connected, the nonzero summand in the definition of a
nondegenerate limit fills the representation space. -/
theorem exists_limitOfDiscreteSeries_of_connected [ConnectedSpace G]
    {δ : HilbertRepresentation.{v, w} G} (h : R.IsNondegenerateLimit δ) :
    ∃ (𝔱 : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ)
      (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
      R.identityComponent.IsLimitOfDiscreteSeries 𝔱 lam Δ
        (δ.restrict (Subgroup.connectedComponentOfOne G)) := by
  classical
  obtain ⟨hirr, n, V, hsum, hdata⟩ := h
  have hn : ∃ i, V i ≠ ⊥ := by
    let : Nontrivial δ.Space := hirr.1
    by_contra! hbot
    have ht := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mp hsum
    exact bot_ne_top ((iSup_eq_bot.mpr hbot).symm.trans ht.2)
  obtain ⟨i, hi⟩ := hn
  obtain ⟨hclosed, hinv, 𝔱, lam, Δ, hlimit, _⟩ := hdata i
  have htop : V i = ⊤ := (hirr.2 (V i) hclosed (fun g => hinv g (by
    change g ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial))).resolve_left hi
  let incl : V i ≃L[ℂ] δ.Space :=
    { toLinearEquiv :=
        { (V i).subtype with
          invFun := fun x => ⟨x, htop.symm ▸ Submodule.mem_top⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl }
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact ⟨𝔱, lam, Δ, isLimitOfDiscreteSeries_of_equivalent R.identityComponent
    ⟨incl, fun _ _ => rfl⟩ hlimit⟩

end Langlands.RealReductive
