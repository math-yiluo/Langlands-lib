import Langlands.Endoscopy.Weighted.DiagramCut
import Langlands.Endoscopy.Weighted.ToralOrbit

/-! # Transport of an invariant Levi cut to an elliptic diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily Characters Classical Module
open scoped RealInnerProductSpace

variable {D D' E A B : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {Γ Γ' : Type*} [Group Γ] [Group Γ'] {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut}
  {M : Set D.I} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V'] (e : V ≃ₗ[ℝ] RealCocharacters D) (e' : V' ≃ₗ[ℝ] RealCocharacters D')

private theorem real_ext {v w : RealCocharacters D}
    (h : ∀ x, v (ratMap D.X x) = w (ratMap D.X x)) : v = w := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
  exact congrArg (a • ·) (h x)

namespace Characters

theorem eval_ext {v w : inside e σ M} (h : ∀ x, ⟪(image e σ M x).val, v⟫ =
    ⟪(image e σ M x).val, w⟫) : v = w := by
  apply Subtype.ext
  apply Subtype.ext
  apply e.injective
  apply real_ext (D := D)
  simpa only [inner_image] using h

/-- A basis of the image lattice counts the dimension of the real fixed flat. -/
theorem finrank_inside {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M)) :
    finrank ℝ (inside e σ M) = Fintype.card I := by
  let f : (I → ℝ) →ₗ[ℝ] inside e σ M := (combine e b).codRestrict _ fun c => by
    change ∑ i, c i • (b i).val.val ∈ inside e σ M
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).val.property
  have hf : Function.Injective f := fun _ _ he => combine_injective e b (congrArg Subtype.val he)
  let g : inside e σ M →ₗ[ℝ] I → ℝ := LinearMap.pi fun i =>
    (InnerProductSpace.toDual ℝ _ (b i).val).toLinearMap
  have hg : Function.Injective g := by
    intro v w he
    apply eval_ext e
    intro x
    let l (u : inside e σ M) := ((innerₗ _).flip u).restrictScalars ℤ ∘ₗ (lattice e σ M).subtype
    have hi : l v = l w := b.ext fun i => congrFun he i
    exact LinearMap.congr_fun hi (image e σ M x)
  rw [← finrank_pi (R := ℝ) (ι := I)]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hg)
    (LinearMap.finrank_le_finrank_of_injective hf)

end Characters

namespace Diagram

/-- The target action agrees with the source action up to a source Levi Weyl element. -/
def CompatibleAction (T : DiagramTorusMaps D D' E A B) (σ : Γ →* D.datum.Aut)
    (σ' : Γ' →* D'.datum.Aut) (M : Set D.I) : Prop :=
  ∀ u : Γ', ∃ g : Γ, ∃ w ∈ leviWeyl D M, ∀ x,
    T.pull ((σ' u).weightEquiv x) = w ((σ g).weightEquiv (T.pull x))

variable {H G : BasedDatum.{0,0,0}} {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  {g : Γ} (hg : σ g = T.θ) (ha : CompatibleAction T σ σ' M)

/-- Target Levi roots picked by the source Levi in the ambient root table. -/
def targetRoots (M : Set D.I) : Set D'.I := {i | P.ambient (C.firstIndex.symm i) ∈ M}

private theorem weyl_eval {W : Type*} [AddCommGroup W] (z : D.X →ₗ[ℤ] W)
    (hz : ∀ i ∈ M, z (D.datum.root i) = 0) {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D M) :
    ∀ x, z (w x) = z x := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    intro x
    rw [RootPairing.reflection_apply, map_sub, map_smul, hz i hi, smul_zero, sub_zero]
  | one => exact fun _ => rfl
  | mul a b _ _ ha hb => exact fun x => (ha (b x)).trans (hb x)
  | inv a _ ha =>
    intro x
    change z (a.symm x) = z x
    simpa only [LinearEquiv.apply_symm_apply] using (ha (a.symm x)).symm

include ha in
private theorem fixed_eval {W : Type*} [AddCommGroup W] (z : D.X →ₗ[ℤ] W)
    (hf : ∀ u x, z ((σ u).weightEquiv x) = z x) (hz : ∀ i ∈ M, z (D.datum.root i) = 0)
    (u : Γ') (x : D'.X) : z (T.pull ((σ' u).weightEquiv x)) = z (T.pull x) := by
  obtain ⟨v, w, hw, h⟩ := ha u
  rw [h, weyl_eval z hz hw, hf]

include hg in
private theorem root_eval {W : Type*} [AddCommGroup W] (z : D.X →ₗ[ℤ] W)
    (hf : ∀ u x, z ((σ u).weightEquiv x) = z x) (i : A.I) :
    z (T.pull (D'.datum.root (C.firstIndex i))) =
      ((P.row i).secondRootFactor * (P.row i).normFactor) •
        P.d i • z (D.datum.root (P.ambient i)) := by
  have hi (x : D.X) (l : ℕ) : z ((T.θ.weightEquiv.symm ^ l) x) = z x := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have h (y : D.X) : z (T.θ.weightEquiv y) = z y := hg ▸ hf g y
      rw [pow_succ', LinearEquiv.mul_apply, ← h (T.θ.weightEquiv.symm _),
        LinearEquiv.apply_symm_apply, ih]
  rw [pull_root C, map_nsmul, DiagramTorusMaps.weightSum, map_sum]
  simp only [hi, Finset.sum_const, Finset.card_range]

include hg ha in
/-- The same integral direction cuts out the target Levi after transport. -/
theorem targetCut (h : InvariantCut σ M) : InvariantCut σ' (targetRoots C M) := by
  obtain ⟨z, hf, hz⟩ := h
  refine ⟨z.comp T.pull, fixed_eval ha z hf (fun i hi => (hz i).mp hi), ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := C.firstIndex.surjective j
  have hp : 0 < (P.row i).secondRootFactor * (P.row i).normFactor := by
    cases P.row i <;> decide
  simp only [targetRoots, Set.mem_ofPred_eq, Equiv.symm_apply_apply, hz, LinearMap.comp_apply,
    root_eval C hg z hf, nsmul_eq_mul, mul_eq_zero, Int.natCast_eq_zero, hp.ne',
    (P.positive i).ne', false_or]

private def transport (T : DiagramTorusMaps D D' E A B) : V →ₗ[ℝ] V' :=
  e'.symm.toLinearMap ∘ₗ LinearMap.lcomp ℝ ℝ (T.pull.baseChange ℚ) ∘ₗ e.toLinearMap

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
private theorem transport_apply (T : DiagramTorusMaps D D' E A B) (v : V) (x : D'.X) :
    e' (transport e e' T v) (ratMap D'.X x) = e v (ratMap D.X (T.pull x)) := by
  change e' (e'.symm _) _ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

include hg ha in
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
private theorem transport_mem (v : inside e σ M) :
    transport e e' T v.val.val ∈ fixedFlat e' σ' (targetRoots C M) := by
  let z := ((e v.val.val).restrictScalars ℤ).comp (ratMap D.X)
  have hf (u : Γ) (x : D.X) : z ((σ u).weightEquiv x) = z x :=
    v.val.property.2 u (ratMap D.X x)
  have hz (i : D.I) (hi : i ∈ M) : z (D.datum.root i) = 0 :=
    (show v.val.val ∈ fixedFlat e σ M from v.property).1 _ ⟨i, hi, rfl⟩
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := C.firstIndex.surjective i
    have hj : P.ambient j ∈ M := by simpa only [targetRoots, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply] using hi
    rw [Function.comp_apply, transport_apply]
    change z _ = 0
    rw [root_eval C hg z hf, hz _ hj, smul_zero, smul_zero]
  · intro u x
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
      change a • e' _ (ratMap D'.X ((σ' u).weightEquiv x)) = a • e' _ (ratMap D'.X x)
      rw [transport_apply, transport_apply]
      exact congrArg (a • ·) (fixed_eval ha z hf hz u x)
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Push a fixed cocharacter through the quotient in real coordinates. -/
def push : inside e σ M →ₗ[ℝ] inside e' σ' (targetRoots C M) where
  toFun v :=
    let hv := transport_mem e e' C hg ha v
    ⟨⟨transport e e' T v.val.val, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩, hv⟩
  map_add' v w := Subtype.ext (Subtype.ext (map_add (transport e e' T) v.val.val w.val.val))
  map_smul' a v := Subtype.ext (Subtype.ext (map_smul (transport e e' T) a v.val.val))

theorem push_apply (v : inside e σ M) (x : D'.X) :
    ⟪(image e' σ' (targetRoots C M) x).val, push e e' C hg ha v⟫ =
      ⟪(image e σ M (T.pull x)).val, v⟫ := by
  rw [inner_image, inner_image]
  exact transport_apply e e' T v.val.val x

theorem push_injective : Function.Injective (push e e' C hg ha) := by
  intro v w he
  apply eval_ext e
  intro x
  have h := (push_apply e e' C hg ha v (T.back x)).symm.trans
    ((congrArg (fun a => ⟪(image e' σ' (targetRoots C M) (T.back x)).val, a⟫) he).trans
      (push_apply e e' C hg ha w (T.back x)))
  rw [T.pull_back, image_sum T e hg, Submodule.coe_smul_of_tower] at h
  simp only [← innerₗ_apply_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr T.quotient.positive.ne') h

variable {I J : Type} [Fintype I] [Fintype J]
  (b : Basis I ℤ (lattice e σ M)) (c : Basis J ℤ (lattice e' σ' (targetRoots C M)))
  (rank : Fintype.card I = Fintype.card J)

include b c rank in
theorem push_surjective : Function.Surjective (push e e' C hg ha) := by
  have hd := (finrank_inside e b).trans (rank.trans (finrank_inside e' c).symm)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (push_injective e e' C hg ha)

include hg ha b c rank in
/-- Equal split ranks turn the pullback of vanishing into an equivalence. -/
theorem vanishing (x : D'.X) : image e' σ' (targetRoots C M) x = 0 ↔
    image e σ M (T.pull x) = 0 := by
  constructor
  · intro hx
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    rw [← push_apply e e' C hg ha, hx]
    simp
  · intro hx
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v, rfl⟩ := push_surjective e e' C hg ha b c rank w
    rw [push_apply, hx]
    simp

end Diagram
end Langlands.Endoscopy.Weighted.InvariantCut
