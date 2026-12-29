import Langlands.Endoscopy.Weighted.DiagramCartanCover
import Langlands.Endoscopy.Weighted.LatticeExponential

/-! # Uniqueness of homomorphisms lifting the torus exponential -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal AbsoluteTorus Multiplicative
open scoped Classical
set_option maxHeartbeats 1500000

variable {F K : Type} [CommGroup F] [CommGroup K] {w : F →* K}
  {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum I X Y}
  {Γ A B A' B' : Type*} [Group Γ] [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  {Z : TorusComplex Γ A B} {Z' : TorusComplex Γ A' B'}
  {U : AbsoluteTorus Q Z F} {V : AbsoluteTorus Q Z' K} {p : Z.Map Z'}

/-- Scalar logarithms with integral periods in the indicated coordinate. -/
structure LogScalars (w : F →* K) where
  coordinate : F ≃* Multiplicative ℂ
  integral : ∀ t, w t = 1 → ∃ n : ℤ, (coordinate t).toAdd = (n : ℂ)

namespace LogScalars

/-- The scalar exponential used for the exponential of lattice forms. -/
def standard : LogScalars LatticeExponential.phase.toMultiplicative where
  coordinate := MulEquiv.refl _
  integral t h := by
    have he : Complex.exp (2 * Real.pi * Complex.I * t.toAdd) = 1 :=
      congrArg (fun z : ℂˣ => z.val) h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
    have hz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact ⟨n,mul_left_cancel₀ hz (hn.trans (mul_comm _ _))⟩

variable (D : LogScalars w)
include D

theorem injective (n : ℤ) (hn : n ≠ 0) : Function.Injective fun t : F => t ^ n := by
  intro x y h
  have he := congrArg (fun t => (D.coordinate t).toAdd) h
  simp only [map_zpow,toAdd_zpow,zsmul_eq_mul] at he
  exact D.coordinate.injective (toAdd.injective (mul_left_cancel₀ (Int.cast_ne_zero.mpr hn) he))

theorem divisible (n : ℤ) (hn : n ≠ 0) : Function.Surjective fun t : F => t ^ n := by
  intro x
  refine ⟨D.coordinate.symm (ofAdd ((D.coordinate x).toAdd / (n : ℂ))),?_⟩
  apply D.coordinate.injective
  apply toAdd.injective
  simp only [map_zpow,MulEquiv.apply_symm_apply,toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul]
  exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)

variable {G : Type*} [CommGroup G]
  (hd : ∀ n : ℤ, n ≠ 0 → Function.Surjective fun x : G => x ^ n)

include hd in
theorem trivial_period (f : G →* F) (h : ∀ x, w (f x) = 1) (x : G) : f x = 1 := by
  obtain ⟨k,hk⟩ := D.integral _ (h x)
  have hdvd (n : ℤ) (hn : n ≠ 0) : n ∣ k := by
    obtain ⟨y,rfl⟩ := hd n hn x
    obtain ⟨l,hl⟩ := D.integral _ (h y)
    refine ⟨l,Int.cast_injective (α := ℂ) ?_⟩
    rw [← hk,map_zpow,map_zpow,toAdd_zpow,zsmul_eq_mul,hl,Int.cast_mul]
  have hk' : k = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hdvd (↑(k.natAbs + 1) : ℤ) (by omega)) (by omega)
  apply D.coordinate.injective
  apply toAdd.injective
  simp [hk,hk']

variable (b : Q.flip.Base) (q : U.Cover)

include b q in
theorem divisible₀ (n : ℤ) (hn : n ≠ 0) : Function.Surjective fun t : A => t ^ n := by
  intro x
  obtain ⟨t,rfl⟩ := q.simple_surjective b x
  choose u hu using fun i => D.divisible n hn (t i)
  exact ⟨U.simpleProduct b u,(map_zpow _ _ _).symm.trans
    (congrArg (U.simpleProduct b) (show u ^ n = t from funext hu))⟩

include b q in
theorem divisible₁ [Fintype I] (n : ℤ) (hn : n ≠ 0) : Function.Surjective fun t : B => t ^ n := by
  intro x
  obtain ⟨y,rfl⟩ := q.surjective_of_divisible b D.divisible x
  obtain ⟨z,rfl⟩ := D.divisible₀ b q n hn y
  exact ⟨q.π z,(map_zpow _ _ _).symm⟩

include b in
theorem cover_injective [Fintype I] : Function.Injective q.π := by
  intro x y h
  obtain ⟨t,rfl⟩ := q.simple_surjective b x
  obtain ⟨u,rfl⟩ := q.simple_surjective b y
  let C := simplePairing b
  have he : matrixPower C t = matrixPower C u := by
    funext i
    rw [← q.project_simple b,← q.project_simple b,h]
  have e := congrArg (matrixPower C.adjugate) he
  rw [matrixPower_mul,matrixPower_mul,Matrix.adjugate_mul] at e
  apply congrArg (U.simpleProduct b)
  funext i
  apply D.injective _ (simplePairing_det b)
  simpa only [matrixPower_smul] using congrFun e i

variable (s : U.ScalarMap V p w) (q' : V.Cover)
include hd s

theorem unique₁ (f g : G →* B) (h : ∀ x, p.f₁ (f x) = p.f₁ (g x)) (x : G) : f x = g x := by
  apply U.root_ext
  intro i
  apply div_eq_one.mp
  refine D.trivial_period hd (((U.root i).comp f) / ((U.root i).comp g)) ?_ x
  intro y
  rw [MonoidHom.div_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,map_div,← s.root,← s.root,h,
    div_self']

include b q q' in
theorem unique₀ [Fintype I] (f g : G →* A) (h : ∀ x, p.f₀ (f x) = p.f₀ (g x)) (x : G) :
    f x = g x := by
  apply D.cover_injective b q
  refine D.unique₁ hd s (q.π.comp f) (q.π.comp g) ?_ x
  intro y
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← s.projection q q',← s.projection q q',h]

end LogScalars
end Langlands.Endoscopy.Weighted.WeylCup
