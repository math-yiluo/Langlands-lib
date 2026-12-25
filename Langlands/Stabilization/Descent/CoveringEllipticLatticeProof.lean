import Langlands.Stabilization.Descent.CoveringEllipticLattice
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Integral character lattices under ellipticity in MW VII.4.5 -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.LocalDuality Representation Multiplicative

universe u v w

namespace EllipticLattice

variable {Γ : Type u} [Group Γ] {P Q : Type v} [AddCommGroup P] [AddCommGroup Q]
  (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
  (r : P →ₗ[ℤ] Q) (hr : ∀ g x, r (ρ g x) = τ g (r x))

/-- Each invariant integral functional exponentiates to a connected family
of fixed complex points. Ellipticity makes the family trivial on `ker r`. -/
private lemma vanishes (h : ellipticCentreInclusion ρ r) (χ : invariantCharacters ρ) :
    LinearMap.ker r ≤ LinearMap.ker χ.val := by
  let l := (Int.castRingHom ℂ).toAddMonoidHom.comp χ.val.toAddMonoidHom
  let F : ℂ → fixedDual ρ := fun z =>
    ⟨Complex.expMonoidHom.toHomUnits.comp (z • l).toMultiplicative, fun g x => by
      apply Units.ext
      change Complex.exp (z * (χ.val (ρ g x) : ℂ)) = Complex.exp (z * (χ.val x : ℂ))
      rw [χ.property]⟩
  have hF : Continuous F := by
    apply (continuous_induced_rng (f := coordinates ρ)).mpr
    refine continuous_pi fun x => Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous (fun z : ℂ => Complex.exp (z * (χ.val x : ℂ)))
    exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have h0 : F 0 = 1 := by
    refine Subtype.ext (MonoidHom.ext fun x => Units.ext ?_)
    change Complex.exp (0 * (χ.val x.toAdd : ℂ)) = 1
    rw [zero_mul, Complex.exp_zero]
  have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  have h1 : F 1 ∈ Subgroup.connectedComponentOfOne (fixedDual ρ) :=
    (isPreconnected_range hF).subset_connectedComponent ⟨0, h0⟩ ⟨1, rfl⟩
  intro x hx
  have e := congrArg Units.val (h _ h1 x hx)
  change Complex.exp (1 * (χ.val x : ℂ)) = 1 at e
  have he : Real.exp (χ.val x) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp, Complex.ofReal_intCast, Complex.ofReal_one, ← one_mul (χ.val x : ℂ)]
    exact e
  rw [Real.exp_eq_one_iff, Int.cast_eq_zero] at he
  exact he

include hr in
private lemma pullback_bijective (hs : Function.Surjective r) (h : ellipticCentreInclusion ρ r) :
    Function.Bijective (characterPullback ρ τ r hr) := by
  constructor
  · intro ψ φ e
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := hs y
    exact LinearMap.congr_fun (congrArg Subtype.val e) x
  · intro χ
    let e := r.quotKerEquivOfSurjective hs
    let ψ := (LinearMap.ker r).liftQ χ.val (vanishes ρ r h χ) ∘ₗ e.symm.toLinearMap
    have he (x : P) : ψ (r x) = χ.val x := by
      change (LinearMap.ker r).liftQ χ.val (vanishes ρ r h χ)
        (e.symm (e (Submodule.Quotient.mk x))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    refine ⟨⟨ψ, ?_⟩, Subtype.ext (LinearMap.ext he)⟩
    intro g y
    obtain ⟨x, rfl⟩ := hs y
    rw [← hr, he, he, χ.property]

/-- Integral functionals separate the points of the torsion-free quotient. -/
private lemma torsion_of_vanishes [Module.Finite ℤ P] (x : P)
    (h : ∀ χ : invariantCharacters ρ, χ.val x = 0) :
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ (Coinvariants ρ) := by
  let T := Submodule.torsion ℤ (Coinvariants ρ)
  have : Module.Finite ℤ (Coinvariants ρ) := Coinvariants.instFinite ρ
  have : Module.Free ℤ (Coinvariants ρ ⧸ T) := by unfold T; infer_instance
  have : Module.IsReflexive ℤ (Coinvariants ρ ⧸ T) :=
    Module.IsReflexive.of_finite_of_free _ _
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.bijective_dual_eval ℤ (Coinvariants ρ ⧸ T)).1
  rw [map_zero]
  refine LinearMap.ext fun ψ => h ⟨ψ ∘ₗ T.mkQ ∘ₗ Coinvariants.mk ρ, ?_⟩
  intro g y
  change ψ (T.mkQ (Coinvariants.mk ρ (ρ g y))) = ψ (T.mkQ (Coinvariants.mk ρ y))
  rw [Coinvariants.mk_self_apply]

include hr in
private lemma inclusion_of_pullback [Module.Finite ℤ P]
    (hs : Function.Surjective (characterPullback ρ τ r hr)) :
    ellipticCentreInclusion ρ r := by
  intro κ hκ x hx
  have ht := torsion_of_vanishes ρ x fun χ => by
    obtain ⟨ψ, rfl⟩ := hs χ
    change ψ.val (r x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  obtain ⟨e, he⟩ := (componentDuality ρ).2.2
  have hc : component ρ κ = 1 := (QuotientGroup.eq_one_iff κ).mpr hκ
  have hχ : torsionRestriction ρ κ = 1 := by rw [← he, hc, map_one]
  exact DFunLike.congr_fun hχ (ofAdd ⟨Coinvariants.mk ρ x, ht⟩)

end EllipticLattice

open EllipticLattice

/-- Ellipticity identifies the integral character lattices and hence their
duals, giving equal covolumes in common coordinates. -/
theorem coveringEllipticLattice : CoveringEllipticLatticeStatement.{u, v, w} := by
  intro Γ _ P Q _ _ _ _ ρ τ r hr hs f
  have hb : ellipticCentreInclusion ρ r ↔ Function.Bijective f :=
    ⟨pullback_bijective ρ τ r hr hs, fun h => inclusion_of_pullback ρ τ r hr h.2⟩
  refine ⟨hb, fun h => ?_⟩
  have hd : Function.Bijective f.dualMap :=
    (LinearEquiv.ofBijective f (hb.mp h)).dualMap.bijective
  refine ⟨hd, ?_⟩
  intro E _ _ j μ
  have eq := LinearMap.range_comp_of_range_eq_top j (LinearMap.range_eq_top.mpr hd.2)
  exact ⟨eq, by rw [eq]⟩

end Langlands.Stabilization.Descent
