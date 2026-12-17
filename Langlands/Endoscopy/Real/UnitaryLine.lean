import Langlands.Endoscopy.Real.UnitaryBaseChange
import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.WhittakerTwist

/-! # Standard real unitary base change in dimension one -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.Unitary.Line
open Weil.Archimedean RealWeil Parameter Parameter.UnitaryExtension Matrix
open Whittaker HarmonicAnalysis

abbrev sc := GeneralLinearGroup.scalar (Fin 1) (R := ℂ)

theorem dual_scalar (z : ℂˣ) : theta 1 (sc z) = sc z⁻¹ := by
  ext i k
  rw [theta, glTwist_entry, ← map_inv]
  simp [sc, GeneralLinearGroup.scalar, Matrix.scalar_apply, Subsingleton.elim i 0,
    Subsingleton.elim k 0]

theorem scalar_det (g : ComplexGL 1) : sc (GeneralLinearGroup.det g) = g := by
  ext i k
  simp [sc, GeneralLinearGroup.scalar, Matrix.scalar_apply, Subsingleton.elim i 0,
    Subsingleton.elim k 0]

theorem twist_det (g : ComplexGL 1) :
    GeneralLinearGroup.det (twistGL 1 g) = star (GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (twistGL 1 g).val.det = _
  rw [Matrix.det_fin_one, twistGL, glTwist_entry, ← map_inv]
  change _ = star ((g⁻¹).val.det)
  rw [Matrix.det_fin_one]
  simp

/-- The real unitary norm in scalar coordinates. -/
def normPoint (z : ℂˣ) : groupU 1 := by
  refine ⟨sc (z / star z), ?_⟩
  change twistGL 1 _ = _
  rw [← scalar_det (twistGL 1 _), twist_det]
  have h : ∀ u, GeneralLinearGroup.det (sc u) = u := by
    intro u
    apply Units.ext
    simp [sc, GeneralLinearGroup.scalar, Matrix.scalar_apply]
  rw [h]
  simp

/-- Pullback of the weight `k` character by `z ↦ z / z̄`. -/
def chi (k : ℤ) : ℂˣ →* ℂˣ where
  toFun z := (z / star z) ^ k
  map_one' := by simp
  map_mul' x y := by rw [star_mul, mul_comm (star y), mul_div_mul_comm, mul_zpow]

theorem norm_formula (k : ℤ) (z : ℂˣ) :
    chi k z = GeneralLinearGroup.det (normPoint z).val ^ k := by
  change (z / star z) ^ k = GeneralLinearGroup.det (sc _) ^ k
  congr 1
  apply Units.ext
  simp [sc, GeneralLinearGroup.scalar, Matrix.scalar_apply]

theorem chi_star (k : ℤ) (z : ℂˣ) : chi k (star z) = (chi k z)⁻¹ := by
  simp [chi, ← _root_.inv_zpow]

theorem chi_twist (k : ℤ) (g : ComplexGL 1) :
    chi k (GeneralLinearGroup.det (twistGL 1 g)) = chi k (GeneralLinearGroup.det g) := by
  rw [twist_det, star_inv, map_inv, chi_star, inv_inv]

/-- The section with lift coordinate `1`. -/
def sectionOf (k : ℤ) : USection 1 where
  hom := {
    toFun w := ⟨sc (chi k w.complexPart), w⟩
    map_one' := by
      refine SemidirectProduct.ext ?_ rfl
      change sc (chi k 1) = 1
      simp
    map_mul' x y := by
      refine SemidirectProduct.ext ?_ rfl
      change sc (chi k (x.complexPart * (if x.parity then star y.complexPart else y.complexPart) *
        (if x.parity && y.parity then -1 else 1))) =
        sc (chi k x.complexPart) * action H jLift.index 1 x (sc (chi k y.complexPart))
      have h : chi k (-1) = 1 := by
        have hs : star (-1 : ℂˣ) = -1 := Units.ext (by simp)
        simp [chi, hs]
      simp only [map_mul]
      cases hx : x.parity <;> cases hy : y.parity <;>
        simp [action, mem_H, hx, h, dual_scalar, chi_star] }
  proj _ := rfl

theorem standard_value (k : ℤ) (z : ComplexWeil) :
    (std 1 ((sectionOf k).hom (ofComplex z))).left.1 = sc ((z / star z) ^ k) :=
  std_restriction (sectionOf k) z

private theorem continuous_sc : Continuous sc := by
  apply Continuous.units_map
  apply continuous_matrix
  intro i j
  simp [Matrix.scalar_apply, Subsingleton.elim i j]
  exact continuous_id

/-- The example satisfies the same discreteness hypotheses as in higher dimension. -/
def discrete (k : ℤ) : Discrete 1 where
  pos := by decide
  param := sectionOf k
  cont := continuous_sc.comp ((continuous_complexPart.div' continuous_complexPart.star).zpow k)
  bounded := by
    have hc : Continuous Circle.toUnits := by
      apply Units.continuous_iff.mpr
      refine ⟨continuous_subtype_val, ?_⟩
      simp only [← map_inv]
      exact continuous_subtype_val.comp (continuous_inv (G := Circle))
    have h := isCompact_range (continuous_sc.comp hc)
    apply h.of_isClosed_subset isClosed_closure
    apply closure_minimal _ h.isClosed
    rintro _ ⟨w, rfl⟩
    have hn : ‖(chi k w.complexPart : ℂ)‖ = 1 := by
      simp [chi, Units.val_zpow_eq_zpow_val, norm_zpow]
    exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, congrArg sc (Units.ext rfl)⟩
  semisimple := by
    intro z
    have hs : Matrix.toLin' (restriction (sectionOf k) z).val =
        algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) (chi k z : ℂ) := by
      change Matrix.toLin' (Matrix.scalar (Fin 1) (chi k z : ℂ)) = _
      ext v i
      simp [toLin'_apply, Matrix.scalar_apply, Matrix.mulVec, dotProduct,
        Subsingleton.elim i 0, Algebra.algebraMap_eq_smul_one]
    rw [hs, ← Module.End.isSemisimple_sub_algebraMap_iff (μ := (chi k z : ℂ)), sub_self]
    exact Module.End.isSemisimple_zero
  finite := by
    apply ((Set.finite_singleton (sc (-1))).insert (sc 1)).subset
    intro g hg
    have e := congrArg SemidirectProduct.left (hg j)
    have hj : ((sectionOf k).hom j).left = 1 := by
      change sc (chi k 1) = 1
      simp
    have he : g = theta 1 g := by
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        hj, (sectionOf k).proj] at e
      simpa [action, mem_H, show j.parity = true from rfl] using e
    obtain ⟨z, rfl⟩ : ∃ z, sc z = g := ⟨_, scalar_det g⟩
    rw [dual_scalar] at he
    have hz : (z : ℂ) * (z : ℂ) = 1 := by
      have h : sc z * sc z = 1 := by
        conv => lhs; lhs; rw [he, map_inv]
        rw [inv_mul_cancel]
      rw [← map_mul] at h
      simpa [sc, GeneralLinearGroup.scalar, Matrix.scalar_apply] using
        congrArg (fun a : ComplexGL 1 => a 0 0) h
    rcases mul_self_eq_one_iff.mp hz with h | h
    · exact Or.inl (congrArg sc (Units.ext h))
    · exact Or.inr (congrArg sc (Units.ext h))

/-- Scalar realization of the base change on the complex line. -/
def rep (k : ℤ) : Representation ℂ (ComplexGL 1) ℂ where
  toFun g := (chi k (GeneralLinearGroup.det g) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_comm]

local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

def functional (k : ℤ) (ψ : UnitaryAdditiveCharacter ℝ) :
    functionals (GeneralLinear.upperUnipotent 1 ℂ) (standardCharacter ψ.tracePullback 0)
      (rep k) := by
  refine ⟨LinearMap.id, ?_⟩
  intro u v
  have h : (u : ComplexGL 1) = 1 := by
    ext i j
    rw [Subsingleton.elim i j]
    exact (u.property.2 j).trans (Matrix.one_apply_eq j).symm
  rw [h, map_one, standardCharacter_rankOne]
  simp

def extension (k : ℤ) (ψ : UnitaryAdditiveCharacter ℝ) :
    WhittakerTwist (twistGL 1) (rep k) (functional k ψ) where
  op := LinearEquiv.refl ℂ ℂ
  nonzero h := one_ne_zero (show (1 : ℂ) = 0 from
    congrArg (fun l => (l : Module.Dual ℂ ℂ) 1) (congrArg Subtype.val h))
  intertwine g v := by
    change (chi k (GeneralLinearGroup.det g) : ℂ) * v =
      (chi k (GeneralLinearGroup.det (twistGL 1 g)) : ℂ) * v
    rw [chi_twist]
  normalized _ := rfl

theorem twisting_element (k : ℤ) (ψ : UnitaryAdditiveCharacter ℝ)
    (A : WhittakerTwist (twistGL 1) (rep k) (functional k ψ)) (v : ℂ) : A.op v = v :=
  A.normalized v

end Langlands.Endoscopy.Real.Unitary.Line
