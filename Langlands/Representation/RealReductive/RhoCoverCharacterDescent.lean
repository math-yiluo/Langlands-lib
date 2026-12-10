import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Descent of genuine ρ-cover characters

Dividing a genuine character `η(h, z)` by `z` gives a character of the Cartan subgroup.
Its differential on the Cartan algebra of the zero group is `λ − ρ` when `η` has
differential `λ`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
  (P : Finset (𝔥 →ₗ[ℝ] ℂ))

/-- The projection `(h, z) ↦ h` from the ρ-cover to the Cartan subgroup. -/
def rhoCoverProjection : R.rhoCover 𝔥 P →* R.cartanSubgroup 𝔥 :=
  (MonoidHom.fst _ _).comp (R.rhoCover 𝔥 P).subtype

private def rhoCoverSecond : R.rhoCover 𝔥 P →* ℂˣ :=
  (MonoidHom.snd _ _).comp (R.rhoCover 𝔥 P).subtype

private def rhoCoverSquareRoot (h : R.cartanSubgroup 𝔥) : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.log (R.rhoSquareCharacter 𝔥 P h : ℂ) / 2))
    (Complex.exp_ne_zero _)

private def rhoCoverSection (h : R.cartanSubgroup 𝔥) : R.rhoCover 𝔥 P :=
  ⟨(h, R.rhoCoverSquareRoot 𝔥 P h), (R.mem_rhoCover 𝔥).mpr (by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, rhoCoverSquareRoot, Units.val_mk0, pow_two,
      ← Complex.exp_add, add_halves, Complex.exp_log (Units.ne_zero _)])⟩

private theorem rhoCoverSection_rightInverse :
    Function.RightInverse (R.rhoCoverSection 𝔥 P) (R.rhoCoverProjection 𝔥 P) :=
  fun _ => rfl

theorem rhoCoverProjection_surjective :
    Function.Surjective (R.rhoCoverProjection 𝔥 P) :=
  (R.rhoCoverSection_rightInverse 𝔥 P).surjective

private theorem continuousAt_one_rhoCoverSection
    (hρ : ContinuousAt (R.rhoSquareCharacter 𝔥 P) 1) :
    ContinuousAt (R.rhoCoverSection 𝔥 P) 1 := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  refine continuousAt_id.prodMk (Units.isEmbedding_val₀.isInducing.continuousAt_iff.mpr ?_)
  have hVal : ContinuousAt (fun h => (R.rhoSquareCharacter 𝔥 P h : ℂ)) 1 :=
    Units.continuous_val.continuousAt.comp hρ
  have hLog : ContinuousAt (fun h => Complex.log (R.rhoSquareCharacter 𝔥 P h : ℂ)) 1 :=
    (continuousAt_clog (by simp)).comp hVal
  exact Complex.continuous_exp.continuousAt.comp (hLog.div_const 2)

variable {R 𝔥 P}

private theorem rhoCoverProjection_ker_le {η : R.rhoCover 𝔥 P →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 P η) :
    (R.rhoCoverProjection 𝔥 P).ker ≤ (η / R.rhoCoverSecond 𝔥 P).ker := by
  intro x hx
  have hBase : x.val.1 = 1 := MonoidHom.mem_ker.mp hx
  have hSquare : x.val.2 ^ 2 = (1 : ℂˣ) ^ 2 := by
    rw [(R.mem_rhoCover 𝔥).mp x.prop, hBase, map_one, one_pow]
  rw [MonoidHom.mem_ker]
  change η x / x.val.2 = 1
  apply div_eq_one.mpr
  rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with h | h
  · have hx : x = 1 := Subtype.ext (Prod.ext hBase h)
    rw [hx, map_one]
    rfl
  · rw [h]
    simpa using hη.2 1 x hBase h

/-- The Cartan character `h ↦ η(h, z) / z` determined by a genuine character of the ρ-cover. -/
def rhoCoverCharacterToBase {η : R.rhoCover 𝔥 P →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 P η) : R.cartanSubgroup 𝔥 →* ℂˣ :=
  (R.rhoCoverProjection 𝔥 P).liftOfRightInverse (R.rhoCoverSection 𝔥 P)
    (R.rhoCoverSection_rightInverse 𝔥 P) ⟨η / R.rhoCoverSecond 𝔥 P, rhoCoverProjection_ker_le hη⟩

theorem rhoCoverCharacterToBase_apply {η : R.rhoCover 𝔥 P →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 P η) (x : R.rhoCover 𝔥 P) :
    rhoCoverCharacterToBase hη x.val.1 = η x / x.val.2 :=
  (R.rhoCoverProjection 𝔥 P).liftOfRightInverse_comp_apply (R.rhoCoverSection 𝔥 P)
    (R.rhoCoverSection_rightInverse 𝔥 P) _ x

theorem continuous_rhoCoverCharacterToBase {η : R.rhoCover 𝔥 P →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 P η)
    (hρ : ContinuousAt (R.rhoSquareCharacter 𝔥 P) 1) :
    Continuous (rhoCoverCharacterToBase hη) := by
  apply continuous_of_continuousAt_one
  have he : (rhoCoverCharacterToBase hη : R.cartanSubgroup 𝔥 → ℂˣ) =
      fun h => η (R.rhoCoverSection 𝔥 P h) / (R.rhoCoverSection 𝔥 P h).val.2 :=
    funext fun h => rhoCoverCharacterToBase_apply hη (R.rhoCoverSection 𝔥 P h)
  rw [he]
  have hs := R.continuousAt_one_rhoCoverSection 𝔥 P hρ
  exact (hη.1.continuousAt.comp hs).div'
    ((continuous_snd.comp continuous_subtype_val).continuousAt.comp hs)

theorem rhoCoverCharacterToBase_exp {η : R.rhoCover 𝔥 P →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 P η) (hLam : R.IsRhoCoverDifferential 𝔥 P η lam)
    (Y : R.cartanZeroLieAlgebra 𝔥) (h : R.cartanSubgroup 𝔥)
    (hh : (h : R.zeroGroup) = R.cartanZeroExp 𝔥 Y) :
    (rhoCoverCharacterToBase hη h : ℂ) =
      Complex.exp ((lam - R.rhoFunctional 𝔥 P) (R.cartanZeroToCartan 𝔥 Y)) := by
  have hExp := hLam 1 Y
  rw [map_one, Units.val_one, one_mul] at hExp
  unfold rhoCoverExtend at hExp
  split at hExp
  next hx =>
    change (η hx.choose : ℂ) = _ at hExp
    have hPair := hx.choose_spec
    change ((hx.choose.val.1 : R.zeroGroup), (hx.choose.val.2 : ℂ)) =
      ((1 : R.zeroGroup) * R.cartanZeroExp 𝔥 Y,
        1 * Complex.exp (R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y))) at hPair
    simp only [one_mul] at hPair
    have h₁ : hx.choose.val.1 = h := Subtype.ext ((congrArg Prod.fst hPair).trans hh.symm)
    have h₂ : (hx.choose.val.2 : ℂ) =
        Complex.exp (R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y)) := congrArg Prod.snd hPair
    rw [← h₁, rhoCoverCharacterToBase_apply, Units.val_div_eq_div_val, hExp, h₂,
      LinearMap.sub_apply, Complex.exp_sub]
  next _ => exact (Complex.exp_ne_zero _ hExp.symm).elim

/-- The differential of a fixed character is unique on `𝔥 ∩ ⁰𝔤`. -/
theorem isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra {η : R.rhoCover 𝔥 P →* ℂˣ}
    {lam lam' : 𝔥 →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential 𝔥 P η lam)
    (hLam' : R.IsRhoCoverDifferential 𝔥 P η lam') (Y : R.cartanZeroLieAlgebra 𝔥) :
    lam (R.cartanZeroToCartan 𝔥 Y) = lam' (R.cartanZeroToCartan 𝔥 Y) := by
  have hExp (t : ℝ) :
      Complex.exp (t • lam (R.cartanZeroToCartan 𝔥 Y)) =
        Complex.exp (t • lam' (R.cartanZeroToCartan 𝔥 Y)) := by
    simpa only [map_one, Units.val_one, one_mul, map_smul] using
      (hLam 1 (t • Y)).symm.trans (hLam' 1 (t • Y))
  have hDeriv (a : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t • a)) a 0 := by
    simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const a).cexp
  apply (hDeriv _).unique
  rw [funext hExp]
  exact hDeriv _

/-- Genuine characters with matching differentials on `𝔥 ∩ ⁰𝔤` agree if every element
of the Cartan subgroup is an exponential of a vector of that subspace. -/
theorem eq_rhoCoverCharacter_of_isRhoCoverDifferential {η η' : R.rhoCover 𝔥 P →* ℂˣ}
    {lam lam' : 𝔥 →ₗ[ℝ] ℂ} (hη : R.IsGenuineRhoCoverCharacter 𝔥 P η)
    (hη' : R.IsGenuineRhoCoverCharacter 𝔥 P η') (hLam : R.IsRhoCoverDifferential 𝔥 P η lam)
    (hLam' : R.IsRhoCoverDifferential 𝔥 P η' lam')
    (hAgreement : ∀ Y, lam (R.cartanZeroToCartan 𝔥 Y) = lam' (R.cartanZeroToCartan 𝔥 Y))
    (hExp : ∀ h : R.cartanSubgroup 𝔥, ∃ Y, (h : R.zeroGroup) = R.cartanZeroExp 𝔥 Y) :
    η = η' := by
  ext x
  obtain ⟨Y, hY⟩ := hExp x.val.1
  have he : rhoCoverCharacterToBase hη x.val.1 = rhoCoverCharacterToBase hη' x.val.1 := by
    apply Units.ext
    rw [rhoCoverCharacterToBase_exp hη hLam Y _ hY,
      rhoCoverCharacterToBase_exp hη' hLam' Y _ hY, LinearMap.sub_apply,
      LinearMap.sub_apply, hAgreement Y]
  rw [rhoCoverCharacterToBase_apply, rhoCoverCharacterToBase_apply, div_left_inj] at he
  exact congrArg Units.val he

end Langlands.RealReductive.RealReductiveGroup
