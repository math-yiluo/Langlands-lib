import Langlands.Stabilization.Descent.RelativeDeterminant
import Langlands.Stabilization.Coefficient.DeterminantProof
import Mathlib.RingTheory.Flat.Domain

/-! # Multiplicativity on the quotients by the fixed spaces -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient

section Rational

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

private theorem det_intertwine (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V) (e : U ≃ₗ[ℚ] V)
    (h : ∀ x, e (u x) = v (e x)) : LinearMap.det u = LinearMap.det v := by
  rw [← LinearMap.det_conj u e]
  congr 1
  apply LinearMap.ext
  intro y
  change e (u (e.symm y)) = v y
  rw [h, LinearEquiv.apply_symm_apply]

private theorem det_exact [Module.Finite ℚ V] (i : U →ₗ[ℚ] V) (p : V →ₗ[ℚ] W)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V) (w : W →ₗ[ℚ] W)
    (hu : ∀ x, i (u x) = v (i x)) (hv : ∀ y, p (v y) = w (p y)) :
    LinearMap.det v = LinearMap.det u * LinearMap.det w := by
  have hk : p.ker ≤ p.ker.comap v := by
    intro y hy
    change p (v y) = 0
    rw [hv, show p y = 0 from hy, map_zero]
  rw [LinearMap.det_eq_det_mul_det p.ker v hk]
  congr 1
  · let e : U ≃ₗ[ℚ] p.ker := (LinearEquiv.ofInjective i hi).trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp he).symm)
    exact (det_intertwine u (v.restrict hk) e (fun x => Subtype.ext (hu x))).symm
  · apply det_intertwine _ _ (p.quotKerEquivOfSurjective hp)
    intro z
    obtain ⟨y, rfl⟩ := p.ker.mkQ_surjective z
    exact hv y

private def moving (u : U →ₗ[ℚ] U) : (U ⧸ u.ker) →ₗ[ℚ] (U ⧸ u.ker) :=
  u.ker.mapQ u.ker u (by
    intro x hx
    change u (u x) = 0
    rw [show u x = 0 from hx, map_zero])

private def induced (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V) (i : U →ₗ[ℚ] V)
    (h : ∀ x, i (u x) = v (i x)) : (U ⧸ u.ker) →ₗ[ℚ] (V ⧸ v.ker) :=
  u.ker.mapQ v.ker i (by
    intro x hx
    change v (i x) = 0
    rw [← h, show u x = 0 from hx, map_zero])

private theorem induced_commutes (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V) (i : U →ₗ[ℚ] V)
    (h : ∀ x, i (u x) = v (i x)) (x : U ⧸ u.ker) :
    induced u v i h (moving u x) = moving v (induced u v i h x) := by
  obtain ⟨a, rfl⟩ := u.ker.mkQ_surjective x
  exact congrArg v.ker.mkQ (h a)

private theorem det_moving [Module.Finite ℚ U] [Module.Finite ℚ V]
    (i : U →ₗ[ℚ] V) (p : V →ₗ[ℚ] W)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V) (w : W →ₗ[ℚ] W)
    (hu : ∀ x, i (u x) = v (i x)) (hv : ∀ y, p (v y) = w (p y))
    (hn : LinearMap.det (moving v) ≠ 0) :
    LinearMap.det (moving v) = LinearMap.det (moving u) * LinearMap.det (moving w) := by
  let j := induced u v i hu
  let q := induced v w p hv
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, rfl⟩ := u.ker.mkQ_surjective x
    have h : v (i a) = 0 := (Submodule.Quotient.mk_eq_zero v.ker).mp hx
    exact (Submodule.Quotient.mk_eq_zero u.ker).mpr (hi ((hu a).trans (h.trans (map_zero i).symm)))
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨c, rfl⟩ := w.ker.mkQ_surjective z
    obtain ⟨b, rfl⟩ := hp c
    exact ⟨v.ker.mkQ b, rfl⟩
  have hinj : Function.Injective (moving v) := by
    rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact hn
  have hsurj : Function.Surjective (moving u) := by
    apply LinearMap.surjective_of_injective
    intro x y h
    apply hj
    apply hinj
    rw [← induced_commutes u v i hu, ← induced_commutes u v i hu, h]
  have hex : Function.Exact j q := by
    intro y
    constructor
    · obtain ⟨b, rfl⟩ := v.ker.mkQ_surjective y
      intro hy
      have hb : w (p b) = 0 := (Submodule.Quotient.mk_eq_zero w.ker).mp hy
      obtain ⟨a, ha⟩ := (he (v b)).mp ((hv b).trans hb)
      obtain ⟨x, hx⟩ := hsurj (u.ker.mkQ a)
      refine ⟨x, hinj ?_⟩
      rw [← induced_commutes u v i hu, hx]
      exact congrArg v.ker.mkQ ha
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := u.ker.mkQ_surjective x
      exact (congrArg w.ker.mkQ (he.apply_apply_eq_zero a)).trans (map_zero _)
  exact det_exact j q hj hex hq _ _ _ (induced_commutes u v i hu) (induced_commutes v w p hv)

end Rational

section Lattices

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

private theorem change_twist (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y) (i : X →ₗ[ℤ] Y)
    (h : ∀ x, i (θ x) = σ (i x)) :
    ∀ x, i.baseChange ℚ ((1 - θ.toLinearMap).baseChange ℚ x) =
      (1 - σ.toLinearMap).baseChange ℚ (i.baseChange ℚ x) := by
  have e : i.comp (1 - θ.toLinearMap) = (1 - σ.toLinearMap).comp i := by
    apply LinearMap.ext
    intro x
    change i (x - θ x) = i x - σ (i x)
    rw [map_sub, h]
  have e' := congrArg (LinearMap.baseChange ℚ) e
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at e'
  exact fun x => DFunLike.congr_fun e' x

private theorem det_lattices [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y) (τ : Z ≃ₗ[ℤ] Z)
    (i : X →ₗ[ℤ] Y) (p : Y →ₗ[ℤ] Z)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (hθ : ∀ x, i (θ x) = σ (i x)) (hσ : ∀ y, p (σ y) = τ (p y))
    (hn : 0 < quotientDet ℚ σ) :
    quotientDet ℚ σ = quotientDet ℚ θ * quotientDet ℚ τ := by
  have hn' : LinearMap.det (moving ((1 - σ.toLinearMap).baseChange ℚ)) ≠ 0 :=
    abs_pos.mp hn
  have h := det_moving (i.baseChange ℚ) (p.baseChange ℚ)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) i hi)
    (Module.Flat.lTensor_exact ℚ he) (LinearMap.baseChange_surjective ℚ hp)
    _ _ _ (change_twist θ σ i hθ) (change_twist σ τ p hσ) hn'
  exact (congrArg (fun z : ℚ => |z|) h).trans (abs_mul _ _)

private theorem semisimple_sub (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y) (i : X →ₗ[ℤ] Y)
    (hi : Function.Injective i) (h : ∀ x, i (θ x) = σ (i x))
    (hs : let d := σ.toLinearMap - 1; ∀ y, d (d y) = 0 → d y = 0) :
    let d := 1 - θ.toLinearMap
    ∀ x, d (d x) = 0 → d x = 0 := by
  intro d x hx
  have e (x : X) : i (d x) = -((σ.toLinearMap - 1) (i x)) := by
    change i (x - θ x) = -(σ (i x) - i x)
    rw [map_sub, h, neg_sub]
  have h' := (congrArg i hx).trans (map_zero i)
  rw [e, e, map_neg, neg_neg] at h'
  apply hi
  rw [e, hs _ h', neg_zero, map_zero]

end Lattices

open Representation Endoscopy.Parameter in
private theorem split_finite {W : Type*} {F : Type} [Group W] [TopologicalSpace W] [Field F] {n : ℕ}
    {p : W →* Gal(AlgebraicClosure F/F)} {G : Subgroup (ComplexGL n × W)}
    {Z : Subgroup (ComplexGL n)} (C : CentreModel p G Z) :
    Module.Finite ℤ C.splitLattice :=
  Module.Finite.of_surjective C.splitMap
    ((Submodule.torsion ℤ (Coinvariants C.ρ)).mkQ_surjective.comp (Coinvariants.mk_surjective C.ρ))

/-- The relative parameter determinant supplies exactly the factor converting
the Levi coefficient into the primed Levi coefficient. -/
theorem relativeDeterminant : RelativeDeterminantStatement := by
  intro W _ _ F _ _ L R a b D E A B X _ _ _ θ ι q hi he hq hθ hσ d
  have := split_finite A.G
  have := split_finite B.G
  have hA : 0 < j A := (quotientDeterminant A.θ A.semisimple).2.2.2
  have hB : 0 < j B := (quotientDeterminant B.θ B.semisimple).2.2.2
  have hm : j B = quotientDet ℚ θ * j A :=
    det_lattices θ B.θ A.θ ι q hi he hq hθ hσ hB
  have hr : (j A)⁻¹ * j B = quotientDet ℚ θ := by
    rw [hm, mul_left_comm, inv_mul_cancel₀ hA.ne', mul_one]
  refine ⟨semisimple_sub θ B.θ ι hi hθ B.semisimple, ?_, hm, hr, ?_⟩
  · rw [← hr]
    exact mul_pos (inv_pos.mpr hA) hB
  · rw [iPrimeLevi, hr]

end Langlands.Stabilization.Descent
