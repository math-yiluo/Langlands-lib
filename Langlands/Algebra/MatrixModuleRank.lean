import Langlands.Algebra.MatrixProductModuleCharacters

/-!
# A finite module over a split matrix algebra is determined by its dimension
-/

noncomputable section

namespace Langlands.Algebra

variable {k I V W : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

local notation "M" => Matrix I I k
set_option quotPrecheck false in
local notation "E" => (fun i j : I => Matrix.single i j (1 : k))

omit [CharZero k] [Module.Finite k V] in
private theorem trace_diagMatrixUnit (ρ : M →ₐ[k] Module.End k V) (i j : I) :
    LinearMap.trace k V (ρ (E i i)) = LinearMap.trace k V (ρ (E j j)) := by
  have h := LinearMap.trace_mul_comm k (ρ (E i j)) (ρ (E j i))
  simpa only [← map_mul, Matrix.single_mul_single_same, mul_one] using h

omit [CharZero k] [Module.Finite k V] in
private theorem trace_offDiagMatrixUnit (ρ : M →ₐ[k] Module.End k V) {i j : I} (h : i ≠ j) :
    LinearMap.trace k V (ρ (E i j)) = 0 := by
  have he := LinearMap.trace_mul_comm k (ρ (E i i)) (ρ (E i j))
  simpa only [← map_mul, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    mul_one, map_zero] using he

private theorem trace_matrixAction (i₀ : I) (ρ : M →ₐ[k] Module.End k V) :
    ∀ x : M, LinearMap.trace k V (ρ x) =
      (Module.finrank k V : k) / (Fintype.card I : k) * Matrix.trace x := by
  let : Nonempty I := ⟨i₀⟩
  have hcard : (Fintype.card I : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let tr : M →ₗ[k] k := (LinearMap.trace k V).comp ρ.toLinearMap
  have hdiag : tr (E i₀ i₀) = (Module.finrank k V : k) / (Fintype.card I : k) := by
    apply (eq_div_iff hcard).mpr
    calc
      tr (E i₀ i₀) * (Fintype.card I : k) = ∑ i : I, tr (E i i) := by
        conv_rhs => simp only [show ∀ i : I, tr (E i i) = tr (E i₀ i₀) from
          fun i => trace_diagMatrixUnit ρ i i₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card I : k)]
      _ = _ := by
        rw [← map_sum, Matrix.sum_single_one]
        simp only [tr, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, LinearMap.trace_one]
  intro x
  change tr x = _
  calc
    tr x = tr (∑ i, ∑ j, Matrix.single i j (x i j)) :=
      congrArg (fun Z : M => tr Z) (Matrix.matrix_eq_sum_single x)
    _ = ∑ i, ∑ j, x i j • tr (E i j) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    _ = _ := by
      have hentry (i j : I) : tr (E i j) =
          if i = j then (Module.finrank k V : k) / (Fintype.card I : k) else 0 := by
        split_ifs with h
        · subst j
          exact (trace_diagMatrixUnit ρ i i₀).trans hdiag
        · exact trace_offDiagMatrixUnit ρ h
      simp only [hentry]
      simp_rw [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, smul_eq_mul, mul_comm]

/-- Two finite modules of equal dimension over the coefficient field of a split
matrix algebra are isomorphic as modules over the matrix algebra. -/
theorem exists_matrixEquiv_of_finrank_eq
    (i₀ : I) (ρ : M →ₐ[k] Module.End k V) (σ : M →ₐ[k] Module.End k W)
    (h : Module.finrank k V = Module.finrank k W) :
    ∃ e : V ≃ₗ[k] W, ∀ (x : M) y, e (ρ x y) = σ x (e y) := by
  let π := AlgEquiv.funUnique k Unit M
  have ht (x : Unit → M) :
      LinearMap.trace k V ((ρ.comp π.toAlgHom) x) =
        LinearMap.trace k W ((σ.comp π.toAlgHom) x) := by
    change LinearMap.trace k V (ρ (π x)) = LinearMap.trace k W (σ (π x))
    rw [trace_matrixAction i₀ ρ, trace_matrixAction i₀ σ, h]
  obtain ⟨e, he⟩ := exists_matrixProductEquiv_of_trace_eq
    (ρ.comp π.toAlgHom) i₀ (σ.comp π.toAlgHom) ht
  refine ⟨e, fun x y => ?_⟩
  have hxy := he (π.symm x) y
  change e (ρ (π (π.symm x)) y) = σ (π (π.symm x)) (e y) at hxy
  simpa only [AlgEquiv.apply_symm_apply] using hxy

/-- Choose the linear isomorphism intertwining the two split matrix actions. -/
def matrixEquivOfFinrankEq
    (i₀ : I) (ρ : M →ₐ[k] Module.End k V) (σ : M →ₐ[k] Module.End k W)
    (h : Module.finrank k V = Module.finrank k W) :
    {e : V ≃ₗ[k] W // ∀ (x : M) y, e (ρ x y) = σ x (e y)} :=
  Classical.indefiniteDescription _ (exists_matrixEquiv_of_finrank_eq i₀ ρ σ h)

end Langlands.Algebra
