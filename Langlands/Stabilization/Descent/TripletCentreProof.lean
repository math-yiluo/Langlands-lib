import Langlands.Stabilization.Descent.TripletCentre
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # A fixed lift in the identity component of the torus -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.Nonstandard Multiplicative

namespace TripletCentre

variable {X : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  (ρ : Γ →* basedAutomorphisms X.datum X.base) (t : DualTorus X)

/-- Stabilizer of the image in the quotient by the dual centre. -/
private def stab : Subgroup Γ where
  carrier := {g | ∀ i, t (ofAdd ((ρ g).val.coweightMap (X.datum.coroot i))) =
      t (ofAdd (X.datum.coroot i))}
  one_mem' i := by rw [map_one]; rfl
  mul_mem' {g h} hg hh i := by
    rw [map_mul]
    change t (ofAdd ((ρ h).val.coweightMap ((ρ g).val.coweightMap (X.datum.coroot i)))) = _
    rw [RootPairing.Hom.coroot_coweightMap_apply, hh]
    simpa only [RootPairing.Hom.coroot_coweightMap_apply] using hg i
  inv_mem' {g} hg i := by
    have e : t (ofAdd ((ρ g).val.coweightMap ((ρ g⁻¹).val.coweightMap (X.datum.coroot i)))) =
        t (ofAdd ((ρ g⁻¹).val.coweightMap (X.datum.coroot i))) := by
      rw [RootPairing.Hom.coroot_coweightMap_apply]
      exact hg _
    change t (ofAdd ((ρ g⁻¹ * ρ g).val.coweightMap (X.datum.coroot i))) = _ at e
    rw [← map_mul, inv_mul_cancel, map_one] at e
    exact e.symm

/-- Extend assigned values on the simple coroots to a complex-valued additive map
on the integral lattice, using divisibility of the additive group of `ℂ`. -/
private theorem extend (v : X.simple → ℂ) :
    ∃ f : X.Y →ₗ[ℤ] ℂ, ∀ i : X.simple, f (X.datum.coroot i) = v i := by
  let r : X.simple → X.Y := fun i => X.datum.coroot i
  have hr : LinearIndependent ℤ r := X.base.linearIndepOn_coroot
  let b := Module.Basis.span hr
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℂ).extension_property
    (Submodule.span ℤ (Set.range r)).subtype (Submodule.subtype_injective _) (b.constr ℤ v)
  refine ⟨f, fun i => ?_⟩
  rw [show X.datum.coroot i = (b i : X.Y) from (Module.Basis.coe_span_apply hr i).symm]
  exact (LinearMap.congr_fun hf (b i)).trans (b.constr_basis ℤ v i)

private theorem invariantLog [Finite Γ] : ∃ f : X.Y →ₗ[ℤ] ℂ,
    (∀ g ∈ stab ρ t, ∀ y, f ((ρ g).val.coweightMap y) = f y) ∧
    ∀ i : X.simple, f (X.datum.coroot i) = Complex.log (t (ofAdd (X.datum.coroot i))) := by
  classical
  let := Fintype.ofFinite (stab ρ t)
  let n : ℂ := Fintype.card (stab ρ t)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨u, hu⟩ := extend (X := X) fun i => Complex.log (t (ofAdd (X.datum.coroot i))) / n
  refine ⟨∑ g : stab ρ t, u.comp (ρ g.val).val.coweightMap, ?_, ?_⟩
  · intro g hg y
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : stab ρ t)) _ _ fun k => ?_
    change _ = u ((ρ (g * k.val)).val.coweightMap y)
    rw [map_mul]
    rfl
  · intro i
    have e (g : stab ρ t) : u ((ρ g.val).val.coweightMap (X.datum.coroot i)) =
        Complex.log (t (ofAdd (X.datum.coroot i))) / n := by
      have hj : (ρ g.val).val.indexEquiv.symm i ∈ X.simple := by
        apply ((ρ g.val).property _).mpr
        rw [Equiv.apply_symm_apply]
        exact i.property
      rw [← g.property i, RootPairing.Hom.coroot_coweightMap_apply]
      exact hu ⟨_, hj⟩
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, e, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn

private def curve (f : X.Y →ₗ[ℤ] ℂ) (s : ℂ) : DualTorus X where
  toFun y := Units.mk0 (Complex.exp (s * f y.toAdd)) (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' x y := by apply Units.ext; simp [mul_add, Complex.exp_add]

private theorem curveContinuous (f : X.Y →ₗ[ℤ] ℂ) :
    letI := evaluationTopology X.Y
    Continuous (curve (X := X) f) := by
  let := evaluationTopology X.Y
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro y
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous fun s : ℂ => Complex.exp (s * f y)
    fun_prop
  · change Continuous fun s : ℂ => (Complex.exp (s * f y))⁻¹
    exact (by fun_prop : Continuous fun s : ℂ => Complex.exp (s * f y)).inv₀
      fun _ => Complex.exp_ne_zero _

private theorem memCentreOfSimple (z : DualTorus X)
    (h : ∀ i : X.simple, z (ofAdd (X.datum.coroot i)) = 1) : z ∈ dualCentre X := by
  let f : X.Y →ₗ[ℤ] Additive ℂˣ := z.toAdditiveRight.toIntLinearMap
  have hf : Submodule.span ℤ (X.datum.coroot '' X.base.support) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact congrArg Additive.ofMul (h ⟨i, hi⟩)
  intro i
  have e : f (X.datum.coroot i) = 0 := hf (X.base.coroot_mem_span_int i)
  exact congrArg Additive.toMul e

private theorem fixedLift [Finite Γ] :
    ∃ c : ℂ → DualTorus X, (letI := evaluationTopology X.Y; Continuous c) ∧
      c 0 = 1 ∧ (∀ g ∈ stab ρ t, ∀ s, dualAction X (ρ g).val (c s) = c s) ∧
      (c 1)⁻¹ * t ∈ dualCentre X := by
  obtain ⟨f, hi, he⟩ := invariantLog ρ t
  refine ⟨curve (X := X) f, curveContinuous f, ?_, ?_, memCentreOfSimple _ ?_⟩
  · ext y
    simp [curve]
  · intro g hg s
    apply MonoidHom.ext
    intro y
    apply Units.ext
    change Complex.exp (s * f ((ρ g).val.coweightMap y.toAdd)) = Complex.exp (s * f y.toAdd)
    rw [hi g hg]
  · intro i
    have e : curve (X := X) f 1 (ofAdd (X.datum.coroot i)) = t (ofAdd (X.datum.coroot i)) := by
      apply Units.ext
      change Complex.exp (1 * f (X.datum.coroot i)) = _
      rw [one_mul, he, Complex.exp_log (Units.ne_zero _)]
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, e, inv_mul_cancel]

variable {W : Type*} [Group W] [TopologicalSpace W] {L R : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
  {D : EndoscopicDatum L a} {E : EndoscopicDatum R b}
  {ι : ComplexGL R.n →* ComplexGL L.n} (C : TripletTorus D E ι X Γ)

private theorem leviFixed (ht : C.e t ∈ fixedG R) (w : W) :
    dualAction X (C.ρ (C.γ w)).val t = t := by
  obtain ⟨y, hy, _, h⟩ := C.levi w
  have e : y.1 * C.e t = C.e t * y.1 :=
    congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp ht.2 y hy)
  apply C.injective
  rw [← h, e, mul_inv_cancel_right]

private theorem twistStabilizes (ht : ι (C.e t) ∈ D.aut) : C.θ ∈ stab C.ρ t := by
  obtain ⟨z, hz, he⟩ := ht.2.2
  have hc : t * (dualAction X (C.ρ C.θ).val t)⁻¹ ∈ dualCentre X := by
    apply (C.central _).mp
    rw [map_mul, map_inv C.e (dualAction X (C.ρ C.θ).val t), map_mul, map_inv, ← C.twisted,
      show ι (C.e t) * (D.s * ι (C.e t) * D.s⁻¹)⁻¹ = z from by
        calc
          _ = (ι (C.e t) * D.s * (ι (C.e t))⁻¹) * D.s⁻¹ := by group
          _ = _ := by rw [he, mul_inv_cancel_right]]
    exact hz
  intro i
  have h := hc i
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one] at h
  exact h.symm

private theorem fixedCentre (z : DualTorus X) (hz : z ∈ dualCentre X)
    (h : ∀ w, dualAction X (C.ρ (C.γ w)).val z = z) : ι (C.e z) ∈ fixedG L := by
  refine ⟨((C.central z).mpr hz).1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  have he := C.ambient y hy z hz
  rw [h, mul_inv_eq_iff_eq_mul] at he
  exact Prod.ext he (by simp)

private theorem dualOfCurve (c : ℂ → DualTorus X)
    (hc : letI := evaluationTopology X.Y; Continuous c) (h0 : c 0 = 1)
    (hθ : ∀ s, dualAction X (C.ρ C.θ).val (c s) = c s) : C.e (c 1) ∈ E.dual := by
  let := evaluationTopology X.Y
  have hcont : Continuous (C.e ∘ c) := C.continuous.comp hc
  change C.e (c 1) ∈ {g | MonoidHom.inl (ComplexGL R.n) W g ∈ E.group}
  rw [E.dual_eq]
  refine (isPreconnected_range hcont).subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, rfl⟩
  · simp [h0]
  · rintro _ ⟨s, rfl⟩
    have e := C.twistedLevi (c s)
    rw [hθ, mul_inv_eq_iff_eq_mul] at e
    exact ⟨C.torus_le _, e⟩

private theorem factor [Finite Γ] (ht : C.e t ∈ fixedG R) (hd : ι (C.e t) ∈ D.aut) :
    ∃ m ∈ E.dual, ∃ z ∈ fixedG L, ι (C.e t) = ι m * z := by
  obtain ⟨c, hc, h0, hi, hz⟩ := fixedLift C.ρ t
  have hm := dualOfCurve C c hc h0 (hi _ (twistStabilizes t C hd))
  refine ⟨C.e (c 1), hm, ι (C.e ((c 1)⁻¹ * t)), fixedCentre C _ hz ?_, ?_⟩
  · intro w
    have h := leviFixed t C ht w
    have hw : C.γ w ∈ stab C.ρ t := fun i => DFunLike.congr_fun h (ofAdd (X.datum.coroot i))
    rw [map_mul, map_inv (dualAction X (C.ρ (C.γ w)).val) (c 1), hi _ hw, h]
  · rw [← map_mul, ← map_mul, mul_inv_cancel_left (c 1) t]

end TripletCentre

/-- The inclusion of MW VI.6.5, p. 710, by lifting a fixed point modulo the
ambient dual centre into the identity component of the fixed torus. -/
theorem tripletCentre : TripletCentreStatement := by
  intro W _ _ L R a b D E ι X Γ _ _ C I
  have h : ∀ x ∈ I, ∃ m ∈ E.dual, ∃ z ∈ fixedG L, x = ι m * z := by
    rintro _ ⟨⟨y, hy, rfl⟩, hd⟩
    obtain ⟨t, rfl⟩ := C.fixed_le hy
    exact TripletCentre.factor t C hy hd
  refine ⟨h, fun x hx => ?_⟩
  obtain ⟨m, hm, z, hz, rfl⟩ := h x hx
  exact (E.dual.map ι ⊔ fixedG L).mul_mem (Subgroup.mem_sup_left ⟨m, hm, rfl⟩)
    (Subgroup.mem_sup_right hz)

end Langlands.Stabilization.Descent
