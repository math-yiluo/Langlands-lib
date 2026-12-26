import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Continuous functionals on smooth vectors along unitary orbits -/

noncomputable section

/-- The coordinates of a basis are bounded by the norm of any injective linear image
in a finite-dimensional normed space. -/
theorem Module.Basis.exists_sum_abs_repr_le_norm {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
    (b : Module.Basis ι ℝ E) (j : E →ₗ[ℝ] F) (hj : Function.Injective j) :
    ∃ L : ℝ, ∀ Y : E, ∑ i, |b.repr Y i| ≤ L * ‖j Y‖ := by
  let e := LinearEquiv.ofInjective j hj
  let f (i : ι) : LinearMap.range j →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((b.coord i).comp e.symm.toLinearMap)
  refine ⟨∑ i, ‖f i‖, fun Y => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hY : f i (e Y) = b.repr Y i := by
    change b.coord i (e.symm (e Y)) = b.repr Y i
    rw [LinearEquiv.symm_apply_apply, Module.Basis.coord_apply]
  have hn : ‖e Y‖ = ‖j Y‖ := rfl
  have h := (f i).le_opNorm (e Y)
  rwa [hY, hn, Real.norm_eq_abs] at h

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Frechet

variable {π : FrechetRepresentation.{v, w} G}

theorem iteratedLieDerivativeFrechet_append (Ps Qs : List R.lieAlgebra) (v : π.Space) :
    iteratedLieDerivativeFrechet R π (Ps ++ Qs) v =
      iteratedLieDerivativeFrechet R π Ps (iteratedLieDerivativeFrechet R π Qs v) := by
  induction Ps with
  | nil => rfl
  | cons X Ps ih =>
    rw [List.cons_append, iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_cons, ih]

theorem iteratedLieDerivativeFrechet_mem {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R π Xs v ∈ smoothVectorsFrechet R π := by
  induction Xs with
  | nil => exact hv
  | cons X Xs ih => exact lieDerivativeFrechet_mem ih X

theorem iteratedLieDerivativeFrechet_add {v w : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (hw : w ∈ smoothVectorsFrechet R π) (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R π Xs (v + w) =
      iteratedLieDerivativeFrechet R π Xs v + iteratedLieDerivativeFrechet R π Xs w := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    rw [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_cons,
      iteratedLieDerivativeFrechet_cons, ih]
    exact lieDerivativeFrechet_add (iteratedLieDerivativeFrechet_mem hv Xs)
      (iteratedLieDerivativeFrechet_mem hw Xs) X

theorem iteratedLieDerivativeFrechet_smul {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (c : ℂ) (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R π Xs (c • v) = c • iteratedLieDerivativeFrechet R π Xs v := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    rw [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_cons, ih]
    exact lieDerivativeFrechet_smul (iteratedLieDerivativeFrechet_mem hv Xs) c X

/-- An iterated derivative as a complex-linear map on the smooth vectors. -/
def iteratedLieDerivativeSmooth (Xs : List R.lieAlgebra) :
    smoothVectorsFrechet R π →ₗ[ℂ] π.Space where
  toFun v := iteratedLieDerivativeFrechet R π Xs v
  map_add' v w := iteratedLieDerivativeFrechet_add v.2 w.2 Xs
  map_smul' c v := iteratedLieDerivativeFrechet_smul v.2 c Xs

theorem iteratedLieDerivativeFrechet_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {f : ι → π.Space} (hf : ∀ i, f i ∈ smoothVectorsFrechet R π) (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R π Xs (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, c i • iteratedLieDerivativeFrechet R π Xs (f i) := by
  have hx : ((∑ i ∈ s, c i • (⟨f i, hf i⟩ : smoothVectorsFrechet R π) :
      smoothVectorsFrechet R π) : π.Space) = ∑ i ∈ s, c i • f i := by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [← hx]
  exact (map_sum (iteratedLieDerivativeSmooth (R := R) (π := π) Xs) _ s).trans
    (Finset.sum_congr rfl fun i _ => map_smul _ _ _)

/-- A derivative at a smooth vector expands in the coordinates of a basis. -/
theorem lieDerivativeFrechet_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ R.lieAlgebra) {w : π.Space} (hw : w ∈ smoothVectorsFrechet R π)
    (Y : R.lieAlgebra) :
    lieDerivativeFrechet R π Y w =
      ∑ i, ((b.repr Y i : ℝ) : ℂ) • lieDerivativeFrechet R π (b i) w := by
  conv_lhs => rw [← b.sum_repr Y]
  rw [← lieDerivativeLinear_apply hw, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lieDerivativeLinear_apply, lieDerivativeFrechet_smul_left hw]

/-- Under a seminorm, an iterated derivative along a word is bounded by the product of
the absolute basis coordinates of the letters of a suffix times the sum over all basis words
of the same length replacing that suffix. -/
theorem seminorm_iteratedLieDerivativeFrechet_append_le {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ R.lieAlgebra) (q : Seminorm ℂ π.Space) {v : π.Space}
    (hv : v ∈ smoothVectorsFrechet R π) (Ys : List R.lieAlgebra) :
    ∀ Ps : List R.lieAlgebra,
      q (iteratedLieDerivativeFrechet R π (Ps ++ Ys) v) ≤
        (Ys.map fun Y => ∑ i, |b.repr Y i|).prod *
          ∑ J : Fin Ys.length → ι,
            q (iteratedLieDerivativeFrechet R π (Ps ++ List.ofFn fun k => b (J k)) v) := by
  induction Ys with
  | nil =>
    intro Ps
    simp
  | cons Y Ys ih =>
    intro Ps
    let κ : R.lieAlgebra → ℝ := fun Y => ∑ i, |b.repr Y i|
    set w := iteratedLieDerivativeFrechet R π Ys v
    have hw : w ∈ smoothVectorsFrechet R π := iteratedLieDerivativeFrechet_mem hv Ys
    have hexp : iteratedLieDerivativeFrechet R π (Ps ++ Y :: Ys) v =
        ∑ i, ((b.repr Y i : ℝ) : ℂ) •
          iteratedLieDerivativeFrechet R π ((Ps ++ [b i]) ++ Ys) v := by
      rw [iteratedLieDerivativeFrechet_append, iteratedLieDerivativeFrechet_cons,
        lieDerivativeFrechet_eq_sum_basis b hw,
        iteratedLieDerivativeFrechet_sum_smul _ _ (fun i => lieDerivativeFrechet_mem hw (b i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedLieDerivativeFrechet_append, iteratedLieDerivativeFrechet_append]
      rfl
    let T (i : ι) : ℝ := ∑ J : Fin Ys.length → ι,
      q (iteratedLieDerivativeFrechet R π ((Ps ++ [b i]) ++ List.ofFn fun k => b (J k)) v)
    have hκ (i : ι) : |b.repr Y i| ≤ κ Y :=
      Finset.single_le_sum (f := fun i => |b.repr Y i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    have hreindex : ∑ J : Fin (Y :: Ys).length → ι,
        q (iteratedLieDerivativeFrechet R π (Ps ++ List.ofFn fun k => b (J k)) v) =
          ∑ i, T i := by
      show ∑ J : Fin (Ys.length + 1) → ι,
        q (iteratedLieDerivativeFrechet R π (Ps ++ List.ofFn fun k => b (J k)) v) = _
      rw [← (Fin.consEquiv fun _ : Fin (Ys.length + 1) => ι).sum_comp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => ?_
      exact congrArg (fun Xs => q (iteratedLieDerivativeFrechet R π Xs v))
        (by simp [Fin.consEquiv, List.ofFn_succ])
    calc q (iteratedLieDerivativeFrechet R π (Ps ++ Y :: Ys) v)
        ≤ ∑ i, |b.repr Y i| * q (iteratedLieDerivativeFrechet R π ((Ps ++ [b i]) ++ Ys) v) := by
          rw [hexp]
          refine (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i, κ Y * ((Ys.map κ).prod * T i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (hκ i) (ih (Ps ++ [b i])) (apply_nonneg _ _)
            ((abs_nonneg _).trans (hκ i))
      _ = (((Y :: Ys).map κ).prod) * ∑ i, T i := by
          rw [List.map_cons, List.prod_cons, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
      _ = _ := by rw [hreindex]

end Frechet

section Hilbert

variable {σ : HilbertRepresentation.{v, w} G}

/-- A continuous functional on smooth vectors, evaluated along an orbit of a unitary
representation, is bounded by derivatives along adjoint-transformed words. -/
theorem exists_norm_action_le (hσ : σ.IsUnitary)
    {ℓ : smoothVectorsFrechet R σ.toFrechet →ₗ[ℂ] ℂ}
    (hℓ : IsContinuousOnSmoothVectorsFrechet R σ.toFrechet ℓ) :
    ∃ (S : Finset (List R.lieAlgebra)) (C : ℝ), 0 ≤ C ∧
      ∀ (g : G) (v : σ.Space) (hv : v ∈ smoothVectorsFrechet R σ.toFrechet),
        ‖ℓ ⟨σ.action g v, action_mem_smoothVectorsFrechet g hv⟩‖ ≤
          C * ∑ Xs ∈ S,
            @norm σ.Space _ (iteratedLieDerivativeFrechet R σ.toFrechet (Xs.map (R.adjoint g⁻¹)) v) := by
  obtain ⟨p, hp, S, C, hb⟩ := hℓ
  obtain ⟨Cp, hCp, hpb⟩ := Seminorm.bound_of_continuous_normedSpace (F := σ.Space) p hp
  refine ⟨S, max C 0 * Cp, by positivity, fun g v hv => ?_⟩
  have hnorm (x : σ.Space) : ‖σ.action g x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have h := hb ⟨σ.action g v, action_mem_smoothVectorsFrechet g hv⟩
  have hsum : 0 ≤ ∑ Xs ∈ S, p (iteratedLieDerivativeFrechet R σ.toFrechet Xs
      (σ.action g v)) := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  refine h.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) hsum).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right C 0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Xs _ => ?_
  change p (iteratedLieDerivativeFrechet R σ.toFrechet Xs (σ.toFrechet.action g v)) ≤ _
  rw [iteratedLieDerivativeFrechet_action g hv]
  refine (hpb _).trans (le_of_eq ?_)
  change Cp * ‖σ.action g _‖ = _
  exact congrArg (Cp * ·) (hnorm _)

end Hilbert

end Langlands.RealReductive
