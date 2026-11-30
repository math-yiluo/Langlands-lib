import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The group and Lie algebra discriminants of a regular matrix -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis.UnitConjugation JacquetLanglands LinearMap Matrix _root_.Polynomial

universe u

variable {F : Type u} [Field F] {n : ℕ}

private abbrev Mat (F : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) F

private theorem det_matrix_mulRight (A : Mat F n) :
    LinearMap.det (LinearMap.mulRight F A) = A.det ^ n := by
  let L := Matrix.toLin' Aᵀ
  let e : (Fin n → Fin n → F) ≃ₗ[F] Mat F n := Matrix.ofLinearEquiv F
  have heq : LinearMap.mulRight F A =
      e.toLinearMap ∘ₗ LinearMap.pi (fun i : Fin n => L.comp (LinearMap.proj i)) ∘ₗ
        e.symm.toLinearMap := by
    ext1 B
    ext i j
    change (B * A) i j = (Aᵀ *ᵥ B i) j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [heq, LinearMap.det_conj, LinearMap.det_pi]
  simp [L]

private theorem det_mulRight_adjointDefect_ker (g : GeneralLinear n F)
    (hpres : ∀ a ∈ (adjointDefect g).ker, a * g.val ∈ (adjointDefect g).ker)
    (hg : IsRegularSemisimple g) :
    LinearMap.det ((LinearMap.mulRight F g.val).restrict hpres) = g.val.det := by
  obtain ⟨v, hv⟩ := regularCyclicBasis F n g.val hg
  let E : (adjointDefect g).ker →ₗ[F] (Fin n → F) :=
    { toFun := fun a => a.val *ᵥ v
      map_add' := fun a b => Matrix.add_mulVec a.val b.val v
      map_smul' := fun c a => Matrix.smul_mulVec c a.val v }
  have hE : Function.Injective E := by
    intro a b hab
    apply Subtype.ext
    exact eq_of_commute_mulVec_eq hv
      ((mem_ker_adjointDefect_iff g _).mp a.property)
      ((mem_ker_adjointDefect_iff g _).mp b.property) hab
  let e := LinearEquiv.ofInjectiveOfFinrankEq E hE (by
    rw [finrank_ker_adjointDefect g hg, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have he : e.conj ((LinearMap.mulRight F g.val).restrict hpres) = Matrix.toLin' g.val := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (a.val * g.val) *ᵥ v = g.val *ᵥ (a.val *ᵥ v)
    rw [((mem_ker_adjointDefect_iff g _).mp a.property).eq, Matrix.mulVec_mulVec]
  rw [← LinearMap.det_toLin', ← he, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj]

section Split

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {P Q : Submodule F V}

private theorem det_eq_mul_restrict (h : IsCompl P Q) (f : Module.End F V)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    f.det = (f.restrict hP).det * (f.restrict hQ).det := by
  let e := Submodule.prodEquivOfIsCompl P Q h
  have he : f = e.conj ((f.restrict hP).prodMap (f.restrict hQ)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change f (p.val + q.val) = f p.val + f q.val
    exact f.map_add p.val q.val
  calc
    f.det = (e.conj ((f.restrict hP).prodMap (f.restrict hQ))).det := congrArg _ he
    _ = _ := by
      rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
        LinearMap.det_prodMap]

private theorem charpoly_eq_X_pow_mul_restrict (h : IsCompl P Q) (f : Module.End F V)
    (hP : ∀ x ∈ P, f x = 0) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    f.charpoly = X ^ Module.finrank F P * (f.restrict hQ).charpoly := by
  have hP' (x : V) (hx : x ∈ P) : f x ∈ P := by rw [hP x hx]; exact P.zero_mem
  have h₀ : f.restrict hP' = 0 := by
    ext1 x
    exact Subtype.ext (hP x.val x.property)
  rw [IdempotentCentralizer.charpoly_eq_mul_of_isCompl f h hP' hQ, h₀, LinearMap.charpoly_zero]

private theorem coeff_charpoly_eq_det_neg_restrict (h : IsCompl P Q) (f : Module.End F V)
    (hP : ∀ x ∈ P, f x = 0) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    f.charpoly.coeff (Module.finrank F P) = (-(f.restrict hQ)).det := by
  rw [charpoly_eq_X_pow_mul_restrict h f hP hQ]
  have hc := coeff_X_pow_mul (f.restrict hQ).charpoly (Module.finrank F P) 0
  rw [zero_add] at hc
  rw [hc]
  simpa only [coeff_zero_eq_eval_zero, map_zero, zero_sub] using
    ((f.restrict hQ).eval_charpoly 0)

end Split

/-- The Weyl discriminant and the degree-`n` commutator coefficient differ
by the determinant of the matrix to the power `n - 1`. -/
def GeneralLinearGroupLieDiscriminantsStatement : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (g : GeneralLinear n F), IsRegularSemisimple g →
    (adjointEndomorphism F g.val).charpoly.coeff n =
      weylDiscriminant g * g.val.det ^ (n - 1)

set_option maxHeartbeats 500000 in
theorem generalLinearGroupLieDiscriminants : GeneralLinearGroupLieDiscriminantsStatement.{u} := by
  intro F _ n g hg
  let d := adjointDefect g
  let P := d.ker
  let Q := d.range
  have hPQ : IsCompl P Q := isCompl_ker_range_adjointDefect g hg
  let B := LinearMap.mulRight F g.val
  let a := adjointEndomorphism F g.val
  have hBd (x : Mat F n) : B (d x) = d (B x) := by
    change (d x) * g.val = d (x * g.val)
    simp only [d, adjointDefect_apply, sub_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel,
      mul_inv_cancel, Units.val_one, mul_one]
  have ha : a = d.comp B := by
    ext1 x
    change g.val * x - x * g.val = d (x * g.val)
    simp only [d, adjointDefect_apply, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  have hBP (x : Mat F n) (hx : x ∈ P) : B x ∈ P := by
    have hx' : d x = 0 := LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    rw [← hBd, hx', map_zero]
  have hBQ (x : Mat F n) (hx : x ∈ Q) : B x ∈ Q := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨B y, (hBd y).symm⟩
  have hdP (x : Mat F n) (hx : x ∈ P) : d x = 0 := LinearMap.mem_ker.mp hx
  have hdQ (x : Mat F n) (_ : x ∈ Q) : d x ∈ Q := LinearMap.mem_range_self _ _
  have haP (x : Mat F n) (hx : x ∈ P) : a x = 0 := by
    rw [ha, LinearMap.comp_apply, hdP _ (hBP _ hx)]
  have haQ (x : Mat F n) (_ : x ∈ Q) : a x ∈ Q := by
    rw [ha, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  have haQ' : -(a.restrict haQ) = (-(d.restrict hdQ)).comp (B.restrict hBQ) := by
    ext1 x
    apply Subtype.ext
    change -(a x.val) = -(d (B x.val))
    rw [ha, LinearMap.comp_apply]
  have hdet : (B.restrict hBQ).det = g.val.det ^ (n - 1) := by
    have hwhole : g.val.det ^ n = g.val.det * (B.restrict hBQ).det := calc
      g.val.det ^ n = B.det := (det_matrix_mulRight g.val).symm
      _ = (B.restrict hBP).det * (B.restrict hBQ).det :=
        det_eq_mul_restrict hPQ B hBP hBQ
      _ = _ := congrArg (· * (B.restrict hBQ).det)
        (det_mulRight_adjointDefect_ker g hBP hg)
    have hg₀ : g.val.det ≠ 0 := g.det_ne_zero
    apply mul_left_cancel₀ hg₀
    rw [← hwhole]
    by_cases hn : n = 0
    · have : IsEmpty (Fin n) := Fin.isEmpty_iff.mpr hn
      rw [Matrix.det_isEmpty]
      simp
    · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  have hdim : Module.finrank F P = n := finrank_ker_adjointDefect g hg
  have haCoeff := coeff_charpoly_eq_det_neg_restrict hPQ a haP haQ
  have hdCoeff := coeff_charpoly_eq_det_neg_restrict hPQ d hdP hdQ
  rw [hdim, haQ', LinearMap.det_comp, hdet] at haCoeff
  rw [hdim] at hdCoeff
  change a.charpoly.coeff n = d.charpoly.coeff n * g.val.det ^ (n - 1)
  rw [haCoeff, hdCoeff]

end Langlands.BaseChange
