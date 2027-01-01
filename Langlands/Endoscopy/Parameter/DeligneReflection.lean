import Langlands.Endoscopy.Parameter.DeligneCompactProof
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
open scoped ComplexConjugate

namespace Langlands.Endoscopy.Parameter
open DeligneExtension LocalKind Matrix.SpecialLinearGroup

universe u v
variable {W : Type u} [Group W] [TopologicalSpace W] {N : ℕ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Invariant sesquilinear duality for the Weil action and the conjugate
Deligne action in the first slot. -/
def DeligneReflection (φ : LRep nonarchimedean W N)
    (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V)
    (B : V ≃ₗ⋆[ℂ] Module.Dual ℂ V) : Prop :=
  ∀ (w : W) (s : SL₂) (x y : V),
    B (e (φ.val (w, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) s)).val x)
      (e (φ.val (w, s)).val y) = B x y

namespace DeligneReflection

private abbrev bar : SL₂ →* SL₂ := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

private theorem regular_bar {f : SL₂ → ℂ} (hf : Regular f) :
    Regular (fun s => conj (f (bar s))) := by
  obtain ⟨p,hp⟩ := hf
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact regular_const _
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p x h =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply h.mul
    refine ⟨MvPolynomial.X x, fun s => ?_⟩
    rw [MvPolynomial.eval_X]
    exact star_star (entries s x)

private theorem expand (ℓ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ℓ A = ∑ i, ∑ j, A i j * ℓ (Matrix.single i j 1) := by
  conv => lhs; rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem regular_matrix (φ : LRep nonarchimedean W N)
    (ℓ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) :
    Regular (fun s => ℓ (φ.val (1, s)).val) := by
  simp only [expand ℓ (φ.val (1, _)).val]
  apply regular_sum
  intro i
  apply regular_sum
  intro j
  apply Regular.mul _ (regular_const _)
  exact φ.property.2.2 i j

private theorem deligne_continuous (φ : LRep nonarchimedean W N) :
    Continuous (fun s : SL₂ => φ.val (1, s)) := by
  have h : Continuous (fun s : SL₂ => (φ.val (1, s)).val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p,hp⟩ := φ.property.2.2 i j
    change Continuous (fun s : SL₂ => (φ.val (deligneIn nonarchimedean W s)).val i j)
    simp only [hp]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
    | add p q h k => simp only [map_add]; exact h.add k
    | mul_X p x h =>
      simp only [map_mul, MvPolynomial.eval_X]
      apply h.mul
      unfold entries
      fun_prop
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  change Continuous (fun s : SL₂ => ((φ.val (1, s))⁻¹).val)
  simp only [← map_inv, Prod.inv_mk, inv_one]
  exact h.comp continuous_inv

private theorem reversal_bar {s : SL₂} (hs : s.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    normReversal * bar s = s * normReversal := by
  have eq : (s⁻¹).val = star s.val := by
    calc
      _ = (s⁻¹).val * (s.val * star s.val) := by rw [Matrix.mem_unitaryGroup_iff.mp hs, mul_one]
      _ = _ := by rw [← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul]
  rw [coe_inv, Matrix.adjugate_fin_two] at eq
  have ha := congrArg (fun A => A 0 0) eq
  have hb := congrArg (fun A => A 1 0) eq
  have hc := congrArg (fun A => A 0 1) eq
  have hd := congrArg (fun A => A 1 1) eq
  simp [Matrix.star_apply] at ha hb hc hd
  apply Subtype.ext
  rw [coe_mul, coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, normReversal, ← ha, ← hb, ← hc, ← hd]

private abbrev act (φ : LRep nonarchimedean W N)
    (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V) :
    Representation ℂ (W × SL₂) V :=
  e.toMonoidHom.comp ((Units.coeHom _).comp φ.val)

private def leftTest (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V)
    (B : V ≃ₗ⋆[ℂ] Module.Dual ℂ V) (x y : V) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ where
  toFun A := conj (B (e A x) y)
  map_add' := by intros; simp
  map_smul' := by intros; simp [map_smulₛₗ]

omit [TopologicalSpace W] in
private theorem invariant_iff (R : Representation ℂ (W × SL₂) V)
    (B : V ≃ₗ⋆[ℂ] Module.Dual ℂ V) (g h : W × SL₂) :
    (∀ x y, B (R g x) (R h y) = B x y) ↔ ∀ x y, B (R g x) y = B x (R h⁻¹ y) := by
  constructor
  · intro H x y
    simpa only [Representation.self_inv_apply] using H x (R h⁻¹ y)
  · intro H x y
    simpa only [Representation.inv_self_apply] using H x (R h y)

private theorem extend (φ : LRep nonarchimedean W N)
    (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V)
    (B : V ≃ₗ⋆[ℂ] Module.Dual ℂ V) (K : Subgroup SL₂)
    (hd : ∀ H : Subgroup SL₂, K ≤ H →
      (∀ s : SL₂, (∀ f g : SL₂ → ℂ, Regular f → Regular g →
        (∀ t ∈ H, f t = g t) → f s = g s) → s ∈ H) → H = ⊤)
    (hK : ∀ w : W, ∀ s ∈ K, ∀ x y,
      B (act φ e (w, bar s) x) (act φ e (w, s) y) = B x y) :
    DeligneReflection φ e B := by
  let R := act φ e
  let H : Subgroup SL₂ :=
    { carrier := {s | ∀ x y, B (R (1, bar s) x) (R (1, s) y) = B x y}
      one_mem' := hK 1 1 K.one_mem
      mul_mem' := by
        intro s t hs ht x y
        rw [map_mul, show ((1 : W), bar s * bar t) = (1, bar s) * (1, bar t) by simp,
          show ((1 : W), s * t) = (1, s) * (1, t) by simp,
          map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hs, ht]
      inv_mem' := by
        intro s hs x y
        have h := hs (R ((1 : W), bar s)⁻¹ x) (R ((1 : W), s)⁻¹ y)
        rw [Representation.self_inv_apply, Representation.self_inv_apply] at h
        simpa only [map_inv, Prod.inv_mk, inv_one] using h.symm }
  have top : H = ⊤ := by
    refine hd H (fun s hs => hK 1 s hs) ?_
    intro s hs
    apply (invariant_iff R B (1, bar s) (1, s)).mpr
    intro x y
    let m : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
      (B x).comp ((LinearMap.applyₗ y).comp e.toLinearMap)
    have hf : Regular (fun t => B (R (1, bar t) x) y) := by
      have h := regular_bar (regular_matrix φ (leftTest e B x y))
      simp only [leftTest, LinearMap.coe_mk, AddHom.coe_mk, starRingEnd_self_apply] at h
      exact h
    have hg : Regular (fun t : SL₂ => B x (R (1, t)⁻¹ y)) := by
      simp only [Prod.inv_mk, inv_one]
      exact (regular_matrix φ m).inv
    exact hs _ _ hf hg (fun t ht => (invariant_iff R B (1, bar t) (1, t)).mp ht x y)
  intro w s x y
  have hs : s ∈ H := top.symm ▸ Subgroup.mem_top s
  have hw := hK w 1 K.one_mem
  rw [map_one] at hw
  change B (R (w, bar s) x) (R (w, s) y) = _
  rw [show (w, bar s) = (w, 1) * (1, bar s) by simp, show (w, s) = (w, 1) * (1, s) by simp,
    map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  exact (hw _ _).trans (hs x y)

private theorem riesz [Module.Finite ℂ V] (h : InnerProductSpace.Core ℂ V) :
    ∃ E : V ≃ₗ⋆[ℂ] Module.Dual ℂ V, ∀ x y, E x y = h.inner x y := by
  let := h
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ V)
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  exact ⟨(InnerProductSpace.toDual ℂ V).toLinearEquiv.trans
    (LinearMap.toContinuousLinearMap : Module.Dual ℂ V ≃ₗ[ℂ] StrongDual ℂ V).symm, fun _ _ => rfl⟩

/-- A tempered parameter admits reflected duality on the coordinate space. -/
theorem of_tempered (φ : LRep nonarchimedean W N) (ht : TemperedL φ) :
    ∃ B, DeligneReflection φ (wdCoordinates.{v} N) B := by
  obtain ⟨K, hK, hu, hd⟩ := deligneCompact_unitary
  let r : W × K →* ComplexGL N :=
    φ.val.comp ((MonoidHom.fst W K).prod (K.subtype.comp (MonoidHom.snd W K)))
  have hr : IsCompact (closure (Set.range r)) := by
    refine (IsCompact.mul (show IsCompact (closure (Set.range (lWeil φ.val))) from ht)
      (hK.image (deligne_continuous φ))).closure_of_subset ?_
    rintro _ ⟨⟨w, s⟩, rfl⟩
    refine ⟨_, subset_closure (Set.mem_range_self w), _, ⟨_, s.property, rfl⟩, ?_⟩
    change φ.val (w, 1) * φ.val (1, s.val) = φ.val (w, s.val)
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  obtain ⟨h, hh⟩ := WeilSpectrumProof.exists_core_of_isCompact.{v} r hr
  obtain ⟨E, hE⟩ := riesz h
  let R := act φ (wdCoordinates.{v} N)
  let j : W × SL₂ := (1, normReversal)
  let A := LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map R (toUnits j))
  refine ⟨A.trans E, extend φ _ _ K hd ?_⟩
  intro w s hs x y
  have he : j * (w, bar s) = (w, s) * j := by
    simp only [j, Prod.mk_mul_mk, one_mul, mul_one, reversal_bar (hu s hs)]
  change E (R j (R (w, bar s) x)) (R (w, s) y) = E (R j x) y
  rw [hE, hE, ← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
  exact hh (w, ⟨s, hs⟩) _ _

variable {φ : LRep nonarchimedean W N}
    {e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V}
    {B : V ≃ₗ⋆[ℂ] Module.Dual ℂ V}

theorem monodromy (h : DeligneReflection φ e B) (x y : V) :
    B (e (deligneMonodromy φ) x) y = -B x (e (deligneMonodromy φ) y) := by
  let m : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
    (B x).comp ((LinearMap.applyₗ y).comp e.toLinearMap)
  have he (z : ℂ) : B (e (rootAction φ (conj z)) x) y = m (rootAction φ (-z)) := by
    have hi : (deligneRoot z)⁻¹ = deligneRoot (-z) := by
      apply Subtype.ext
      rw [coe_inv, Matrix.adjugate_fin_two]
      simp [deligneRoot]
    have hb : bar (deligneRoot z) = deligneRoot (conj z) := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change conj ((deligneRoot z).val i j) = _
      fin_cases i <;> fin_cases j <;> simp [deligneRoot]
    have hh := (invariant_iff (act φ e) B (1, bar (deligneRoot z)) (1, deligneRoot z)).mp
      (h 1 (deligneRoot z)) x y
    rw [hb, Prod.inv_mk, inv_one, hi] at hh
    exact hh
  have hl := (hasDerivAt_root_linear φ (leftTest e B x y)).conj_conj
  simp only [Function.comp_def, leftTest, LinearMap.coe_mk, AddHom.coe_mk,
    starRingEnd_self_apply, map_zero, he] at hl
  have hr := HasDerivAt.comp (0 : ℂ) (h := fun z : ℂ => -z)
    (h₂ := fun z : ℂ => m (rootAction φ z)) (h₂' := m (deligneMonodromy φ))
    (by simpa using hasDerivAt_root_linear φ m) (hasDerivAt_id' (0 : ℂ)).neg
  have hv := hl.unique hr
  rw [mul_neg_one] at hv
  exact hv

theorem weil [IsTopologicalGroup W] (h : DeligneReflection φ e B)
    (ν : WeilNorm W) (w : W) (x y : V) :
    B (e (wdWeil ν φ w).val x) y = B x (e (wdWeil ν φ w⁻¹).val y) := by
  have hb : bar (ν.diagonal w) = ν.diagonal w := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have d : (ν.diagonal w).val = !![(ν.half w : ℂ), 0; 0, (ν.half w : ℂ)⁻¹] :=
      diag2_coe' (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
    change conj ((ν.diagonal w).val i j) = _
    rw [d]
    fin_cases i <;> fin_cases j <;> simp
  have hh := (invariant_iff (act φ e) B (w, bar (ν.diagonal w)) (w, ν.diagonal w)).mp
    (h w (ν.diagonal w)) x y
  rw [hb, Prod.inv_mk, ← map_inv] at hh
  exact hh

end DeligneReflection

end Langlands.Endoscopy.Parameter
