import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Isolating one grade by a central scalar -/

noncomputable section

open Polynomial

namespace Langlands.CentralEigenspaceSplitting

universe uK uG uV

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G] {A : Rep.{uV} k G} {n : ℕ}

private def otherScalars (c : Fin n → k) (i : Fin n) : k[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (c j))

/-- The polynomial that is one at the selected scalar and vanishes at all other
graded scalars when the selected scalar occurs just once. Repeated scalars away
from the selected one contribute repeated linear factors. -/
def singleGradeProjectionPoly (c : Fin n → k) (i : Fin n) : k[X] :=
  C ((otherScalars c i).eval (c i))⁻¹ * otherScalars c i

variable (c : Fin n → k) (i : Fin n) (hi : ∀ j, j ≠ i → c j ≠ c i)

include hi in
private theorem eval_otherScalars_ne_zero :
    (otherScalars c i).eval (c i) ≠ 0 := by
  rw [otherScalars, eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using
    (Ne.symm (hi j (Finset.ne_of_mem_erase hj)))

include hi in
theorem singleGradeProjectionPoly_eval :
    (singleGradeProjectionPoly c i).eval (c i) = 1 := by
  rw [singleGradeProjectionPoly, eval_mul, eval_C,
    inv_mul_cancel₀ (eval_otherScalars_ne_zero c i hi)]

include hi in
private theorem eval_interval_ne_zero_of_unique {a b : ℕ}
    (h : ¬ (a ≤ i.val ∧ i.val < b)) :
    (intervalPoly c a b).eval (c i) ≠ 0 := by
  rw [intervalPoly, eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  intro he
  have hj' : j = i := by
    by_contra hji
    exact hi j hji he.symm
  subst j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact h hj

variable (s : ObjectRepFiltration A n) (z : G) (hz : ∀ g, z * g = g * z)
  (hgr : ∀ j v, (s.gradedRepresentation j).ρ z v = c j • v)

include s hgr in
private theorem projection_mem_eigenSubrep (v : A) :
    aeval (A.ρ z) (singleGradeProjectionPoly c i) v ∈ eigenSubrep A.ρ z hz (c i) := by
  have hpoly :
      (X - C (c i)) * singleGradeProjectionPoly c i =
        C ((otherScalars c i).eval (c i))⁻¹ * ∏ j, (X - C (c j)) := by
    rw [singleGradeProjectionPoly, mul_left_comm, otherScalars,
      Finset.mul_prod_erase Finset.univ (fun j => X - C (c j)) (Finset.mem_univ i)]
  have hzero : aeval (A.ρ z) ((X - C (c i)) * singleGradeProjectionPoly c i) = 0 := by
    rw [hpoly, map_mul, aeval_prod_eq_zero s z c hgr, mul_zero]
  have h := LinearMap.congr_fun hzero v
  rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply,
    aeval_X, aeval_C, Module.algebraMap_end_apply, LinearMap.zero_apply, sub_eq_zero] at h
  exact mem_eigenSubrep.mpr h

include hz in
private theorem aeval_central_comm (p : k[X]) (g : G) (v : A) :
    aeval (A.ρ z) p (A.ρ g v) = A.ρ g (aeval (A.ρ z) p v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial j a =>
      have hpow (l : ℕ) : (A.ρ z ^ l) (A.ρ g v) = A.ρ g ((A.ρ z ^ l) v) := by
        induction l with
        | zero => rfl
        | succ l ih =>
            rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply,
              ← Module.End.mul_apply (A.ρ z), ← map_mul, hz g, map_mul, Module.End.mul_apply]
      simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hpow, map_smul]

/-- Project onto the eigenspace of the selected scalar by evaluating its projection
polynomial at the central action. -/
def singleGradeProjection :
    A.ρ.IntertwiningMap (eigenSubrep A.ρ z hz (c i)).toRepresentation where
  toLinearMap := (aeval (A.ρ z) (singleGradeProjectionPoly c i) : Module.End k A).codRestrict
    (eigenSubrep A.ρ z hz (c i)).toSubmodule (projection_mem_eigenSubrep c i s z hz hgr)
  isIntertwining' g := by
    ext v
    exact aeval_central_comm z hz (singleGradeProjectionPoly c i) g v

include hi in
theorem singleGradeProjection_surjective :
    Function.Surjective (singleGradeProjection c i s z hz hgr) := by
  intro v
  refine ⟨v.val, Subtype.ext ?_⟩
  change aeval (A.ρ z) (singleGradeProjectionPoly c i) v.val = v.val
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (mem_eigenSubrep.mp v.property),
    singleGradeProjectionPoly_eval c i hi, one_smul]

include hi hgr in
private theorem eigenSubrep_le_singleGrade :
    eigenSubrep A.ρ z hz (c i) ≤ s.subrepresentation i.succ := by
  intro v hv
  have h := aeval_intervalPoly_mem s z c hgr (Fin.last n) i.succ (Fin.le_last _) v
    (by rw [s.subrepresentation_last]; exact mem_top v)
  rw [Fin.val_last, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_eigenSubrep.mp hv)] at h
  have hne := eval_interval_ne_zero_of_unique c i hi (a := i.succ) (b := n) (by simp)
  have := (s.subrepresentation i.succ).toSubmodule.smul_mem
    ((eval (c i) (intervalPoly c i.succ n))⁻¹) h
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

include hi hgr in
private theorem eigenSubrep_inf_singleGrade_eq_bot :
    eigenSubrep A.ρ z hz (c i) ⊓ s.subrepresentation i.castSucc = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hE, hBelow⟩ := Submodule.mem_inf.mp hv
  have h := aeval_intervalPoly_mem s z c hgr i.castSucc 0 (Fin.zero_le _) v hBelow
  rw [s.subrepresentation_zero, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_eigenSubrep.mp hE)] at h
  have hne := eval_interval_ne_zero_of_unique c i hi (a := 0) (b := i.castSucc) (by simp)
  exact mem_bot_iff.mpr ((smul_eq_zero.mp (mem_bot_iff.mp h)).resolve_left hne)

/-- If the scalar of a single grade occurs only there, its eigenspace is equivalent
to that grade, with arbitrary multiplicities allowed among all other scalars. -/
def eigenEquivGraded_of_uniqueScalar :
    (eigenSubrep A.ρ z hz (c i)).toRepresentation.Equiv (s.gradedRepresentation i).ρ := by
  let inc := Submodule.inclusion (eigenSubrep_le_singleGrade c i hi s z hz hgr)
  let p : (eigenSubrep A.ρ z hz (c i)).toRepresentation.IntertwiningMap (s.gradedRepresentation i).ρ :=
    { toLinearMap := (s.gradedProjection i).hom.toLinearMap ∘ₗ inc
      isIntertwining' g := by
        ext v
        exact Rep.hom_comm_apply (s.gradedProjection i) g (inc v) }
  refine p.ofBijective ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    change (s.gradedProjection i).hom (inc v) = 0 at hv
    have hmem : (v : A) ∈ eigenSubrep A.ρ z hz (c i) ⊓ s.subrepresentation i.castSucc :=
      Submodule.mem_inf.mpr ⟨v.2, (gradedProjection_eq_zero_iff s i (inc v)).mp hv⟩
    rw [eigenSubrep_inf_singleGrade_eq_bot c i hi s z hz hgr] at hmem
    exact Subtype.ext (mem_bot_iff.mp hmem)
  · intro u
    obtain ⟨w, rfl⟩ := s.gradedProjection_surjective i u
    let f := singleGradeProjectionPoly c i
    let x := aeval (A.ρ z) f (w : A)
    have hx : x ∈ eigenSubrep A.ρ z hz (c i) := projection_mem_eigenSubrep c i s z hz hgr w
    refine ⟨⟨x, hx⟩, ?_⟩
    have hsub := intertwining_aeval (subrepInclusion (s.subrepresentation i.succ)) z f w
    have heq : inc ⟨x, hx⟩ = aeval ((s.subrepresentation i.succ).toRepresentation z) f w :=
      Subtype.ext hsub.symm
    change (s.gradedProjection i).hom (inc ⟨x, hx⟩) = _
    rw [heq, intertwining_aeval (s.gradedProjection i).hom z f w,
      Module.End.aeval_apply_of_mem_apply_eq_smul (hgr i ((s.gradedProjection i).hom w))]
    change (singleGradeProjectionPoly c i).eval (c i) • _ = _
    rw [singleGradeProjectionPoly_eval c i hi, one_smul]

include hi hz hgr in
/-- If the unique grade carrying the selected scalar is irreducible, so is any
nonzero quotient of a subrepresentation on which the central element acts
by that scalar. -/
theorem isIrreducible_quotient_of_uniqueScalar
    (hGrade : (s.gradedRepresentation i).ρ.IsIrreducible)
    {S : Subrepresentation A.ρ} {W : Type*} [AddCommGroup W] [Module k W] [Nontrivial W]
    {τ : Representation k G W} (q : S.toRepresentation.IntertwiningMap τ)
    (hq : Function.Surjective q) (hτ : ∀ w, τ z w = c i • w) :
    τ.IsIrreducible := by
  let E := eigenSubrep A.ρ z hz (c i)
  let f := singleGradeProjectionPoly c i
  have hE : E.toRepresentation.IsIrreducible :=
    (isIrreducible_iff_of_equiv (eigenEquivGraded_of_uniqueScalar c i hi s z hz hgr)).mpr hGrade
  let := hE
  have hEval (v : S.toSubmodule) : q (aeval (S.toRepresentation z) f v) = q v := by
    rw [intertwining_aeval q z f v, Module.End.aeval_apply_of_mem_apply_eq_smul (hτ (q v))]
    change (singleGradeProjectionPoly c i).eval (c i) • q v = q v
    rw [singleGradeProjectionPoly_eval c i hi, one_smul]
  have hInE (v : S.toSubmodule) : (aeval (S.toRepresentation z) f v).val ∈ E := by
    have h := intertwining_aeval (subrepInclusion S) z f v
    change (aeval (S.toRepresentation z) f v).val = aeval (A.ρ z) f v.val at h
    rw [h]
    exact projection_mem_eigenSubrep c i s z hz hgr v.val
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨v, hv⟩ := hq w
  let U : Subrepresentation E.toRepresentation :=
    { toSubmodule := S.toSubmodule.comap E.toSubmodule.subtype
      apply_mem_toSubmodule := fun g _ hx => S.apply_mem_toSubmodule g hx }
  have hUne : U ≠ ⊥ := by
    let x := aeval (S.toRepresentation z) f v
    have hx : (⟨x.val, hInE v⟩ : E.toSubmodule) ∈ U := x.property
    intro hU
    rw [hU] at hx
    have he : (⟨x.val, hInE v⟩ : E.toSubmodule) = 0 := mem_bot_iff.mp hx
    have hzero : x = 0 := Subtype.ext (congrArg (fun y : E.toSubmodule => y.val) he)
    apply hw
    rw [← hv, ← hEval v]
    change q x = 0
    rw [hzero, map_zero]
  have hES : E ≤ S := by
    have hTop := (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left hUne
    intro x hx
    have hmem : (⟨x, hx⟩ : E.toSubmodule) ∈ U := by
      rw [hTop]
      exact mem_top _
    exact hmem
  let j : E.toRepresentation.IntertwiningMap S.toRepresentation :=
    { toLinearMap := Submodule.inclusion hES
      isIntertwining' := fun g => by ext x; rfl }
  let p := q.comp j
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨v, rfl⟩ := hq y
    exact ⟨⟨(aeval (S.toRepresentation z) f v).val, hInE v⟩, hEval v⟩
  have hinj : Function.Injective p := by
    have hker : p.ker = ⊥ := by
      apply (IsSimpleOrder.eq_bot_or_eq_top p.ker).resolve_right
      intro hTop
      obtain ⟨x, hx⟩ := hp w
      have hxker : x ∈ p.ker := by rw [hTop]; exact mem_top _
      exact hw (hx.symm.trans hxker)
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : x ∈ p.ker := hx
    rw [hker] at hmem
    exact mem_bot_iff.mp hmem
  exact (isIrreducible_iff_of_equiv (p.ofBijective ⟨hinj, hp⟩)).mp hE

end Langlands.CentralEigenspaceSplitting
