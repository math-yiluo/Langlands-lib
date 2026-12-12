import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Twisted traces on generalized weight spaces

See `PrincipalSeriesWeightTrace.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

section TwistedNilpotent

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : Type*} (T : ι → Module.End ℂ E)
  (c : ι → ℂ) (θ : ι → ι)

/-- Let `T` be a commuting family of operators, each a scalar plus a nilpotent operator, and
let `J` permute the family along `θ`, preserving the scalars, with `J ^ d = 1`. Then the trace
of `T t ∘ J` is the scalar of `T t` times the trace of `J`. -/
theorem trace_mul_eq_mul_trace_of_twisted (hcomm : ∀ s s', Commute (T s) (T s'))
    (hN : ∀ s, IsNilpotent (T s - algebraMap ℂ _ (c s))) (hθc : ∀ s, c (θ s) = c s)
    (J : Module.End ℂ E) (hJ : ∀ s, J * T s = T (θ s) * J) {d : ℕ} (hd : 0 < d)
    (hJd : J ^ d = 1) (t : ι) :
    LinearMap.trace ℂ E (T t * J) = c t * LinearMap.trace ℂ E J := by
  let N : ι → Module.End ℂ E := fun s => T s - algebraMap ℂ _ (c s)
  have hTN (s s' : ι) : Commute (T s) (N s') :=
    (hcomm s s').sub_right (Algebra.commute_algebraMap_right _ _)
  have hNN (s s' : ι) : Commute (N s) (N s') :=
    (hTN s s').sub_left (Algebra.commute_algebraMap_left _ _)
  have hJN (s : ι) : J * N s = N (θ s) * J := by
    change J * (T s - algebraMap ℂ _ (c s)) = (T (θ s) - algebraMap ℂ _ (c (θ s))) * J
    rw [mul_sub, sub_mul, hJ, hθc, (Algebra.commute_algebraMap_left (c s) J).eq]
  have hJkN (k : ℕ) (s : ι) : J ^ k * N s = N (θ^[k] s) * J ^ k := by
    induction k generalizing s with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hJN, ← mul_assoc, ih, mul_assoc,
        Function.iterate_succ_apply]
  let X : ℕ → Module.End ℂ E := fun k => Nat.rec 1 (fun k Xk => Xk * N (θ^[k] t)) k
  have hX0 : X 0 = 1 := rfl
  have hXs (k : ℕ) : X (k + 1) = X k * N (θ^[k] t) := rfl
  have hXc (k : ℕ) (s : ι) : Commute (X k) (N s) := by
    induction k with
    | zero => rw [hX0]; exact Commute.one_left _
    | succ k ih => rw [hXs]; exact ih.mul_left (hNN _ _)
  have hXpow (k : ℕ) : (N t * J) ^ k = X k * J ^ k := by
    induction k with
    | zero => simp [hX0]
    | succ k ih =>
      rw [pow_succ, ih, hXs, pow_succ, mul_assoc, ← mul_assoc (J ^ k), hJkN, mul_assoc,
        mul_assoc]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hXnil : IsNilpotent (X (d' + 1)) := by
    rw [hXs]
    exact Commute.isNilpotent_mul_left (hXc d' _) (hN _)
  have hnil : IsNilpotent (N t * J) := by
    obtain ⟨m, hm⟩ := hXnil
    refine ⟨(d' + 1) * m, ?_⟩
    rw [pow_mul, hXpow, hJd, mul_one, hm]
  have htr : LinearMap.trace ℂ E (N t * J) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hT : T t = N t + algebraMap ℂ _ (c t) := by
    change T t = (T t - algebraMap ℂ _ (c t)) + algebraMap ℂ _ (c t)
    abel
  rw [hT, add_mul, map_add, htr, zero_add, ← Algebra.smul_def, map_smul, smul_eq_mul]

end TwistedNilpotent

section BlockTrace

open DirectSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {N : ι → Submodule ℂ M} [∀ i, Module.Finite ℂ (N i)]

/-- For an internal direct sum, an operator moving each summand into a summand along `σ` has
the trace of its restrictions to the summands that it fixes. -/
theorem trace_eq_sum_fixed_of_mapsTo (h : IsInternal N) (σ : ι → ι) {f : Module.End ℂ M}
    (hf : ∀ i, Set.MapsTo f (N i) (N (σ i))) :
    LinearMap.trace ℂ M f = ∑ i : {i // σ i = i},
      LinearMap.trace ℂ (N i) (f.restrict (fun _ hx => i.2 ▸ hf i.1 hx)) := by
  classical
  let b : (i : ι) → Module.Basis (Module.Free.ChooseBasisIndex ℂ (N i)) ℂ (N i) :=
    fun i => Module.Free.chooseBasis ℂ (N i)
  rw [LinearMap.trace_eq_matrix_trace ℂ (h.collectedBasis b), Matrix.trace,
    Fintype.sum_sigma]
  have hterm (i : ι) : ∑ k, Matrix.diag (LinearMap.toMatrix (h.collectedBasis b)
      (h.collectedBasis b) f) ⟨i, k⟩ =
      if hi : σ i = i then LinearMap.trace ℂ (N i) (f.restrict (fun _ hx => hi ▸ hf i hx))
      else 0 := by
    by_cases hi : σ i = i
    · rw [dite_eq_left_of_eq_true (eq_true hi), LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmem : f (b i k) ∈ N i := by
        have h' := hf i (b i k).2
        rwa [hi] at h'
      rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply, IsInternal.collectedBasis_coe,
        h.collectedBasis_repr_of_mem b hmem]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, IsInternal.collectedBasis_coe]
      exact h.collectedBasis_repr_of_mem_ne b hi (hf i (b i k).2)
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_dite, Finset.sum_const_zero,
    add_zero]
  refine Finset.sum_bij (fun i _ => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩) ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Subtype.ext (Subtype.mk.inj hab)
  · intro i _
    exact ⟨⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩, Finset.mem_attach _ _, rfl⟩
  · intros; rfl

end BlockTrace

section WeightSpaces

open DirectSum Module.End

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {M : Type*} [Monoid M]
  (ρ : M →* Module.End ℂ E)

/-- The simultaneous generalized weight space of the operators `ρ s` for the scalars `ψ s`. -/
def weightSpace (ψ : M → ℂ) : Submodule ℂ E := ⨅ s, (ρ s).maxGenEigenspace (ψ s)

omit [FiniteDimensional ℂ E] in
theorem mapsTo_weightSpace_of_twisted (θ : M ≃* M) (J : Module.End ℂ E)
    (hJ : ∀ s, J * ρ s = ρ (θ s) * J) (ψ : M → ℂ) :
    Set.MapsTo J (weightSpace ρ ψ) (weightSpace ρ (ψ ∘ θ.symm)) := by
  intro x hx
  simp only [weightSpace, SetLike.mem_coe, Submodule.mem_iInf] at hx ⊢
  intro s
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp (hx (θ.symm s))
  refine (mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
  have hc : J * (ρ (θ.symm s) - (ψ (θ.symm s)) • 1) = (ρ s - (ψ (θ.symm s)) • 1) * J := by
    rw [mul_sub, sub_mul, hJ, MulEquiv.apply_symm_apply, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  have hck (k : ℕ) : J * (ρ (θ.symm s) - (ψ (θ.symm s)) • 1) ^ k =
      (ρ s - (ψ (θ.symm s)) • 1) ^ k * J := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc, ← pow_succ]
  have h := congrArg J hk
  rw [map_zero, ← Module.End.mul_apply, hck, Module.End.mul_apply] at h
  exact h

theorem isNilpotent_restrict_weightSpace (ψ : M → ℂ) (s : M)
    (h : ∀ x ∈ weightSpace ρ ψ,
      (ρ s - algebraMap ℂ (Module.End ℂ E) (ψ s)) x ∈ weightSpace ρ ψ) :
    IsNilpotent ((ρ s - algebraMap ℂ _ (ψ s)).restrict h) := by
  refine ⟨maxGenEigenspaceIndex (ρ s) (ψ s), LinearMap.ext fun x => Subtype.ext ?_⟩
  have hx : (x : E) ∈ (ρ s).maxGenEigenspace (ψ s) :=
    (Submodule.mem_iInf _).mp x.2 s
  rw [maxGenEigenspace_eq, mem_genEigenspace_nat] at hx
  rw [Module.End.pow_restrict, LinearMap.restrict_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_zero]
  show ((ρ s - algebraMap ℂ (Module.End ℂ E) (ψ s)) ^ (ρ s).maxGenEigenspaceIndex (ψ s))
    (x : E) = 0
  rw [Algebra.algebraMap_eq_smul_one]
  exact LinearMap.mem_ker.mp hx

end WeightSpaces

section WeightTrace

open DirectSum Module.End

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {M : Type*} [Monoid M]
  (ρ : M →* Module.End ℂ E)

/-- The trace of the restriction of an operator to a subspace, zero if the subspace is not
invariant. -/
def restrictTrace (J : Module.End ℂ E) (W : Submodule ℂ E) : ℂ := by
  classical
  exact if h : ∀ x ∈ W, J x ∈ W then LinearMap.trace ℂ W (J.restrict h) else 0

omit [FiniteDimensional ℂ E] in
theorem restrictTrace_eq (J : Module.End ℂ E) (W : Submodule ℂ E) (h : ∀ x ∈ W, J x ∈ W) :
    restrictTrace J W = LinearMap.trace ℂ W (J.restrict h) := by
  classical
  unfold restrictTrace
  rw [dite_eq_left_of_eq_true (eq_true h)]

omit [FiniteDimensional ℂ E] in
theorem mapsTo_weightSpace_of_commute (hcomm : ∀ s s', Commute (ρ s) (ρ s')) (t : M)
    (ψ : M → ℂ) : ∀ x ∈ weightSpace ρ ψ, ρ t x ∈ weightSpace ρ ψ := by
  intro x hx
  simp only [weightSpace, Submodule.mem_iInf] at hx ⊢
  exact fun s => (ρ s).mapsTo_maxGenEigenspace_of_comm (hcomm s t) (ψ s) (hx s)

omit [FiniteDimensional ℂ E] in
theorem iSupIndep_weightSpace (hcomm : ∀ s s', Commute (ρ s) (ρ s')) :
    iSupIndep (weightSpace ρ) :=
  Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun s => ρ s)
    (fun i j φ => (ρ j).mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)

theorem iSup_weightSpace_eq_top (hcomm : ∀ s s', Commute (ρ s) (ρ s')) :
    ⨆ ψ, weightSpace ρ ψ = ⊤ :=
  Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo (fun s => ρ s)
    (fun i j φ => (ρ j).mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top (ρ i))

open Classical in
theorem isInternal_weightSpace (hcomm : ∀ s s', Commute (ρ s) (ρ s')) (S : Finset (M → ℂ))
    (hS : ∀ ψ, weightSpace ρ ψ ≠ ⊥ → ψ ∈ S) :
    IsInternal fun ψ : S => weightSpace ρ ψ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep.comp (t := weightSpace ρ) (f := fun ψ : S => (ψ : M → ℂ))
      (iSupIndep_weightSpace ρ hcomm) Subtype.val_injective) ?_
  refine eq_top_iff.mpr ((iSup_weightSpace_eq_top ρ hcomm).symm.le.trans (iSup_le fun ψ => ?_))
  by_cases hψ : ψ ∈ S
  · exact le_iSup_of_le (⟨ψ, hψ⟩ : S) le_rfl
  · have h0 : weightSpace ρ ψ = ⊥ := by
      by_contra hne
      exact hψ (hS ψ hne)
    rw [h0]
    exact bot_le

/-- On a fixed weight space, the trace of a torus element composed with the twisted operator is
the weight times the trace of the twisted operator. -/
theorem trace_restrict_weightSpace_of_fixed (hcomm : ∀ s s', Commute (ρ s) (ρ s'))
    (θ : M ≃* M) (J : Module.End ℂ E) (hJ : ∀ s, J * ρ s = ρ (θ s) * J) {d : ℕ} (hd : 0 < d)
    (hJd : J ^ d = 1) (ψ : M → ℂ) (hψ : ψ ∘ θ = ψ) (t : M)
    (h : ∀ x ∈ weightSpace ρ ψ, (ρ t * J) x ∈ weightSpace ρ ψ) :
    LinearMap.trace ℂ (weightSpace ρ ψ) ((ρ t * J).restrict h) =
      ψ t * restrictTrace J (weightSpace ρ ψ) := by
  have hψs : ψ ∘ θ.symm = ψ := by
    funext s
    have := congrFun hψ (θ.symm s)
    simpa using this.symm
  have hJW : ∀ x ∈ weightSpace ρ ψ, J x ∈ weightSpace ρ ψ := fun x hx => by
    have := mapsTo_weightSpace_of_twisted ρ θ J hJ ψ hx
    rwa [hψs] at this
  have hρW (s : M) := mapsTo_weightSpace_of_commute ρ hcomm s ψ
  rw [restrictTrace_eq J _ hJW]
  have hsplit : (ρ t * J).restrict h = (ρ t).restrict (hρW t) * J.restrict hJW :=
    LinearMap.ext fun x => rfl
  rw [hsplit]
  refine trace_mul_eq_mul_trace_of_twisted (fun s => (ρ s).restrict (hρW s)) ψ θ
    (fun s s' => LinearMap.ext fun x => Subtype.ext (congrArg (fun f => f (x : E))
      (hcomm s s').eq)) (fun s => ?_) (fun s => congrFun hψ s) (J.restrict hJW)
    (fun s => LinearMap.ext fun x => Subtype.ext (congrArg (fun f => f (x : E)) (hJ s))) hd
    ?_ t
  · have hN := isNilpotent_restrict_weightSpace ρ ψ s (fun x hx => by
      rw [LinearMap.sub_apply]
      exact Submodule.sub_mem _ (hρW s x hx) (by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ hx))
    convert hN using 1
    exact LinearMap.ext fun x => rfl
  · rw [Module.End.pow_restrict]
    refine LinearMap.ext fun x => Subtype.ext ?_
    show (J ^ d) (x : E) = x
    rw [hJd]
    rfl

open Classical in
/-- The trace of a torus element composed with a twisted operator of finite order is the sum,
over the generalized weights fixed by the twist, of the weight times the trace of the operator
on the weight space. -/
theorem trace_mul_eq_sum_weightSpace (hcomm : ∀ s s', Commute (ρ s) (ρ s')) (θ : M ≃* M)
    (J : Module.End ℂ E) (hJ : ∀ s, J * ρ s = ρ (θ s) * J) {d : ℕ} (hd : 0 < d)
    (hJd : J ^ d = 1) (S : Finset (M → ℂ)) (hS : ∀ ψ, weightSpace ρ ψ ≠ ⊥ → ψ ∈ S) (t : M) :
    LinearMap.trace ℂ E (ρ t * J) =
      ∑ ψ ∈ S.filter (fun ψ => ψ ∘ θ = ψ), ψ t * restrictTrace J (weightSpace ρ ψ) := by
  let σ : S → S := fun ψ => if h : (ψ : M → ℂ) ∘ θ.symm ∈ S then ⟨_, h⟩ else ψ
  have hzero (ψ : S) (h : (ψ : M → ℂ) ∘ θ.symm ∉ S) :
      ∀ x ∈ weightSpace ρ ψ, (ρ t * J) x = 0 := by
    intro x hx
    have h0 : weightSpace ρ ((ψ : M → ℂ) ∘ θ.symm) = ⊥ := by
      by_contra hne
      exact h (hS _ hne)
    have hρJx := mapsTo_weightSpace_of_commute ρ hcomm t _ _
      (mapsTo_weightSpace_of_twisted ρ θ J hJ ψ hx)
    rw [h0, Submodule.mem_bot] at hρJx
    exact hρJx
  have hf : ∀ ψ : S, Set.MapsTo (ρ t * J) (weightSpace ρ ψ) (weightSpace ρ (σ ψ)) := by
    intro ψ x hx
    by_cases h : (ψ : M → ℂ) ∘ θ.symm ∈ S
    · have hσ : σ ψ = ⟨_, h⟩ := by simp only [σ, h, ↓reduceDIte]
      rw [hσ]
      exact mapsTo_weightSpace_of_commute ρ hcomm t _ _
        (mapsTo_weightSpace_of_twisted ρ θ J hJ ψ hx)
    · rw [SetLike.mem_coe, hzero ψ h x hx]
      exact Submodule.zero_mem _
  have hfixed (ψ : S) (hσ : σ ψ = ψ) (hne : (ψ : M → ℂ) ∘ θ.symm ∈ S) :
      (ψ : M → ℂ) ∘ θ = ψ := by
    have h1 : (ψ : M → ℂ) ∘ θ.symm = ψ := by
      have := congrArg Subtype.val hσ
      simpa [σ, hne] using this
    funext s
    have := congrFun h1 (θ s)
    simpa using this.symm
  rw [trace_eq_sum_fixed_of_mapsTo (isInternal_weightSpace ρ hcomm S hS) σ hf]
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1 : M → ℂ)) ?_ ?_ ?_ ?_
  · intro x _ hx
    refine Finset.mem_filter.mpr ⟨x.1.2, hfixed x.1 x.2 ?_⟩
    by_contra hne
    apply hx
    have h0 : (ρ t * J).restrict (fun _ hy => x.2 ▸ hf x.1 hy) = 0 :=
      LinearMap.ext fun y => Subtype.ext (hzero x.1 hne y y.2)
    rw [h0, map_zero]
  · intro x _ _ y _ _ hxy
    exact Subtype.ext (Subtype.ext hxy)
  · intro ψ hψ hne
    obtain ⟨hψS, hψθ⟩ := Finset.mem_filter.mp hψ
    have hψs : ψ ∘ θ.symm = ψ := by
      funext s
      have := congrFun hψθ (θ.symm s)
      simpa using this.symm
    have hmem : ψ ∘ θ.symm ∈ S := by rw [hψs]; exact hψS
    have hσ : σ ⟨ψ, hψS⟩ = ⟨ψ, hψS⟩ := by
      simp only [σ, hmem, ↓reduceDIte]
      exact Subtype.ext hψs
    refine ⟨⟨⟨ψ, hψS⟩, hσ⟩, Finset.mem_univ _, ?_, rfl⟩
    rw [trace_restrict_weightSpace_of_fixed ρ hcomm θ J hJ hd hJd ψ hψθ t]
    exact hne
  · intro x _ hx
    have hne : (x.1 : M → ℂ) ∘ θ.symm ∈ S := by
      by_contra hne
      apply hx
      have h0 : (ρ t * J).restrict (fun _ hy => x.2 ▸ hf x.1 hy) = 0 :=
        LinearMap.ext fun y => Subtype.ext (hzero x.1 hne y y.2)
      rw [h0, map_zero]
    exact trace_restrict_weightSpace_of_fixed ρ hcomm θ J hJ hd hJd x.1 (hfixed x.1 x.2 hne) t _

end WeightTrace

end Langlands.BaseChange.Unitary
