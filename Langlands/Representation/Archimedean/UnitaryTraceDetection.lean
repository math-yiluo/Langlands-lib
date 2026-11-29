import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.UnitaryCommutant

noncomputable section

open scoped ENNReal InnerProductSpace

namespace Langlands.Archimedean

open Langlands.Analysis.OperatorIdeals

universe uG uE

variable {G : Type uG} {E : Type uE} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem memℓp_two {ι : Type*} (f : ι → E) :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (p := 2) (by norm_num) (f := f))

private def diagonal {ι : Type*} (B : E →L[ℂ] E) :
    lp (fun _ : ι => E) 2 →L[ℂ] lp (fun _ : ι => E) 2 := by
  have hbound (x : lp (fun _ : ι => E) 2) (i : ι) :
      ‖B (x i)‖ ≤ ‖((‖B‖ : ℂ) • x) i‖ := by
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg B)] using B.le_opNorm (x i)
  let A : lp (fun _ : ι => E) 2 →ₗ[ℂ] lp (fun _ : ι => E) 2 :=
    { toFun := fun x => ⟨fun i => B (x i),
        (lp.memℓp ((‖B‖ : ℂ) • x)).mono' (hbound x)⟩
      map_add' := fun x y => lp.ext (funext fun i => B.map_add (x i) (y i))
      map_smul' := fun c x => lp.ext (funext fun i => B.map_smul c (x i)) }
  refine A.mkContinuous ‖B‖ (fun x => ?_)
  have hnorm : ‖A x‖ ≤ ‖(‖B‖ : ℂ) • x‖ :=
    lp.norm_mono (by norm_num) (hbound x)
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg B)] using hnorm

omit [CompleteSpace E] in
private theorem diagonal_apply {ι : Type*} (B : E →L[ℂ] E)
    (x : lp (fun _ : ι => E) 2) (i : ι) : diagonal B x i = B (x i) := rfl

omit [CompleteSpace E] in
private theorem diagonal_single {ι : Type*} [DecidableEq ι] (B : E →L[ℂ] E) (i : ι) (v : E) :
    diagonal B (lp.single 2 i v) = lp.single 2 i (B v) := by
  apply lp.ext
  funext j
  by_cases h : j = i
  · subst j
    simp only [diagonal_apply, lp.single_apply_self]
  · rw [diagonal_apply, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

private theorem inner_diagonal_eq_zero
    (ρ : G →* (E →L[ℂ] E))
    (hunit : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (hirr : IsTopologicallyIrreducible ρ) {ι : Type*}
    (x y : lp (fun _ : ι => E) 2)
    (hzero : ∀ g, inner ℂ y (diagonal (ρ g) x) = 0) (B : E →L[ℂ] E) :
    inner ℂ y (diagonal B x) = 0 := by
  classical
  let H := lp (fun _ : ι => E) 2
  let O : Set H := Set.range fun g => diagonal (ρ g) x
  let M := (Submodule.span ℂ O).topologicalClosure
  let : CompleteSpace M := (Submodule.span ℂ O).isClosed_topologicalClosure.completeSpace_coe
  let P := M.starProjection
  have hmul (g h : G) (z : H) :
      diagonal (ρ g) (diagonal (ρ h) z) = diagonal (ρ (g * h)) z := by
    apply lp.ext
    funext i
    rw [diagonal_apply, diagonal_apply, diagonal_apply, map_mul]
    rfl
  have hone (z : H) : diagonal (ρ (1 : G)) z = z := by
    apply lp.ext
    funext i
    rw [diagonal_apply, map_one]
    rfl
  have hInner (g : G) (z w : H) :
      inner ℂ (diagonal (ρ g) z) (diagonal (ρ g) w) = inner ℂ z w := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    simpa only [diagonal_apply] using hunit g (z i) (w i)
  have hM (g : G) (z : H) (hz : z ∈ M) : diagonal (ρ g) z ∈ M := by
    have hm : Set.MapsTo (diagonal (ρ g)) (Submodule.span ℂ O : Set H)
        (Submodule.span ℂ O : Set H) := by
      intro v hv
      change v ∈ Submodule.span ℂ O at hv
      change diagonal (ρ g) v ∈ Submodule.span ℂ O
      refine Submodule.span_induction (fun v hv => ?_) (by simp)
        (fun a b _ _ ha hb => by simpa only [map_add] using (Submodule.span ℂ O).add_mem ha hb)
        (fun c a _ ha => by simpa only [map_smul] using (Submodule.span ℂ O).smul_mem c ha) hv
      obtain ⟨h, rfl⟩ := hv
      exact Submodule.subset_span ⟨g * h, (hmul g h x).symm⟩
    exact map_mem_closure (diagonal (ρ g)).continuous hz hm
  have hOrth (g : G) (z : H) (hz : z ∈ Mᗮ) : diagonal (ρ g) z ∈ Mᗮ := by
    apply (M.mem_orthogonal _).2
    intro w hw
    have he := hInner g (diagonal (ρ g⁻¹) w) z
    rw [hmul, mul_inv_cancel, hone] at he
    rw [he]
    exact M.inner_right_of_mem_orthogonal (hM g⁻¹ w hw) hz
  have hP (g : G) (z : H) : P (diagonal (ρ g) z) = diagonal (ρ g) (P z) := by
    apply M.eq_starProjection_of_mem_orthogonal (hM g _ (M.starProjection_apply_mem z))
    rw [← map_sub]
    exact hOrth g _ (M.sub_starProjection_mem_orthogonal z)
  let block (i j : ι) : E →L[ℂ] E :=
    lp.evalCLM ℂ (fun _ : ι => E) 2 i ∘L P ∘L
      lp.singleContinuousLinearMap ℂ (fun _ : ι => E) 2 j
  have hblock (i j : ι) (v : E) : block i j v = P (lp.single 2 j v) i := rfl
  have hscalar (i j : ι) : ∃ c : ℂ, block i j = c • ContinuousLinearMap.id ℂ E := by
    apply exists_eq_scalar_of_unitary_commute ρ hunit hirr
    intro g
    apply ContinuousLinearMap.ext
    intro v
    change block i j (ρ g v) = ρ g (block i j v)
    simp only [hblock, ← diagonal_single, hP, diagonal_apply]
  have hcomm : P ∘L diagonal B = diagonal B ∘L P := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro j
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext i
    change P (diagonal B (lp.single 2 j v)) i = diagonal B (P (lp.single 2 j v)) i
    rw [diagonal_single, diagonal_apply, ← hblock, ← hblock]
    obtain ⟨c, hc⟩ := hscalar i j
    simp only [hc, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have hx : x ∈ M := Submodule.le_topologicalClosure _ <|
    Submodule.subset_span (show x ∈ O from ⟨1, hone x⟩)
  have hBx : diagonal B x ∈ M := by
    apply (M.starProjection_eq_self_iff).1
    change (P ∘L diagonal B) x = _
    rw [hcomm, ContinuousLinearMap.comp_apply, M.starProjection_eq_self_iff.2 hx]
  have hy : y ∈ Mᗮ := by
    change y ∈ (Submodule.span ℂ O).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    apply (Submodule.mem_orthogonal' _ _).2
    intro z hz
    exact Submodule.span_induction (fun _ ⟨g, hg⟩ => hg ▸ hzero g)
      (inner_zero_right _) (fun _ _ _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hz
  exact M.inner_left_of_mem_orthogonal hBx hy

/-- Bounded translates of a nonzero trace-class operator detect its trace in a topologically
irreducible unitary representation. -/
def UnitaryTraceDetectionStatement : Prop :=
  ∀ (G : Type uG) (E : Type uE) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : G →* (E →L[ℂ] E)),
    (∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w) →
    IsTopologicallyIrreducible ρ →
    ∀ (T : E →L[ℂ] E), IsTraceClass T → T ≠ 0 →
      ∃ g, operatorTrace (ρ g ∘L T) ≠ 0

theorem unitaryTraceDetection : UnitaryTraceDetectionStatement.{uG, uE} := by
  intro G E _ _ _ _ ρ hunit hirr T hT hne
  by_contra! hall
  obtain ⟨U, V, hU, hV, hfac⟩ := traceClassFactorization E T hT
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  have hsq (A : E →L[ℂ] E) (hA : IsHilbertSchmidt A) : Summable (fun i => ‖A (b i)‖ ^ 2) := by
    obtain ⟨s, c, hc⟩ := hA
    exact ((hilbertSchmidtBasisIndependence E E s ι A c b).1).1 hc
  let x : lp (fun _ : ι => E) 2 := ⟨fun i => U (b i), (memℓp_two _).2 (hsq U hU)⟩
  let y : lp (fun _ : ι => E) 2 :=
    ⟨fun i => V.adjoint (b i), (memℓp_two _).2 (hsq _ (isHilbertSchmidt_adjoint V hV))⟩
  have htrace (B : E →L[ℂ] E) : inner ℂ y (diagonal B x) = operatorTrace (B ∘L T) := by
    rw [(operatorTraceBasis E _ ι b (isTraceClass_postcomp T B hT)).2]
    rw [hfac, ← ContinuousLinearMap.comp_assoc]
    rw [← (hilbertSchmidtProductTrace E E ι ι (B ∘L U) V b b
      (isHilbertSchmidt_postcomp U B hU) hV).2.2]
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [diagonal_apply]
    exact V.adjoint_inner_left (B (U (b i))) (b i)
  have hall' (B : E →L[ℂ] E) : operatorTrace (B ∘L T) = 0 := by
    rw [← htrace]
    exact inner_diagonal_eq_zero ρ hunit hirr x y (fun g => (htrace (ρ g)).trans (hall g)) B
  have hb : ∃ i, T (b i) ≠ 0 := by
    by_contra! hb
    apply hne
    apply ContinuousLinearMap.ext_on
      (show Dense (Submodule.span ℂ (Set.range b) : Set E) by
        rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
        rfl)
    rintro _ ⟨i, rfl⟩
    exact hb i
  obtain ⟨i, hi⟩ := hb
  have hbasis := operatorTraceBasis E _ ι b (isTraceClass_postcomp T T.adjoint hT)
  have hdiag (j : ι) :
      (inner ℂ (b j) ((T.adjoint ∘L T) (b j))).re = ‖T (b j)‖ ^ 2 :=
    (T.apply_norm_sq_eq_inner_adjoint_right (b j)).symm
  have hs : Summable (fun j => ‖T (b j)‖ ^ 2) := by
    have hre := Complex.reCLM.summable hbasis.1.of_norm
    change Summable (fun j => (inner ℂ (b j) ((T.adjoint ∘L T) (b j))).re) at hre
    simpa only [hdiag] using hre
  have hz := congrArg Complex.re (hall' T.adjoint)
  rw [hbasis.2, traceIn, Complex.re_tsum hbasis.1.of_norm, Complex.zero_re] at hz
  simp only [hdiag] at hz
  have hle := hs.le_tsum i (fun j _ => sq_nonneg ‖T (b j)‖)
  rw [hz] at hle
  exact (not_le_of_gt (sq_pos_of_pos (norm_pos_iff.2 hi))) hle

end Langlands.Archimedean
