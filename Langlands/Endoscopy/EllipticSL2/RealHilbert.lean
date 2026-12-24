import Langlands.Endoscopy.EllipticSL2.RealTestTransfer
import Langlands.Endoscopy.EllipticSL2.ExtensionTopology

/-! # Real smooth descent through the quadratic Hilbert map -/

noncomputable section
open scoped ContDiff QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact

variable {d : ℝ}

/-- The open locus of units in quadratic algebra coordinates. -/
def unitDomain (d : ℝ) : Set (ℝ × ℝ) := {p | (⟨p.1,p.2⟩ : Extension d).norm ≠ 0}

theorem unitDomain_open (d : ℝ) : IsOpen (unitDomain d) := by
  apply isOpen_ne_fun _ continuous_const
  simp only [QuadraticAlgebra.norm_def]
  fun_prop

/-- Smooth functions in the real coordinates on the open set of units. -/
def smoothUnits (d : ℝ) : Submodule ℂ ((Extension d)ˣ → ℂ) where
  carrier := {g | ∃ G : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ G (unitDomain d) ∧
    ∀ y : (Extension d)ˣ, g y = G (y.val.re,y.val.im)}
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
    exact ⟨F + G, hF.add hG, fun y => congrArg₂ (· + ·) (hf y) (hg y)⟩
  smul_mem' := by
    rintro c g ⟨G,hG,hg⟩
    exact ⟨c • G, contDiffOn_const.smul hG, fun y => congrArg (c • ·) (hg y)⟩

/-- The rational expression for `y / star y` in the coordinates of the extension. -/
def hilbertPlane (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let w : Extension d := ⟨p.1,p.2⟩
  ((w * w).re / w.norm, (w * w).im / w.norm)

theorem hilbertPlane_smooth (d : ℝ) : ContDiffOn ℝ ∞ (hilbertPlane d) (unitDomain d) := by
  have hn : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : Extension d).norm) := by
    simp only [QuadraticAlgebra.norm_def]
    fun_prop
  unfold hilbertPlane
  apply ContDiffOn.prodMk <;> apply ContDiffOn.div _ hn.contDiffOn (fun p hp => hp) <;>
    apply ContDiff.contDiffOn <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    fun_prop

/-- A family of affine maps producing local sections on the ellipse. -/
def hilbertLift (x : (Extension d)ˣ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let w := x.val + (⟨p.1,p.2⟩ : Extension d) * star x.val
  (w.re,w.im)

theorem hilbertLift_smooth (x : (Extension d)ˣ) : ContDiff ℝ ∞ (hilbertLift x) := by
  unfold hilbertLift
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  fun_prop

variable [Fact (¬ IsSquare d)]

theorem unitDomain_mem (y : (Extension d)ˣ) : (y.val.re,y.val.im) ∈ unitDomain d :=
  fun h => y.ne_zero (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h)

theorem unitDomain_iff (p : ℝ × ℝ) : p ∈ unitDomain d ↔
    ∃ y : (Extension d)ˣ, (y.val.re,y.val.im) = p := by
  constructor
  · intro h
    have hn : (⟨p.1,p.2⟩ : Extension d) ≠ 0 :=
      fun he => h (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mpr he)
    exact ⟨Units.mk0 _ hn,rfl⟩
  · rintro ⟨y,rfl⟩
    exact unitDomain_mem y

theorem hilbertPlane_apply (y : (Extension d)ˣ) :
    hilbertPlane d (y.val.re,y.val.im) =
      ((hilbertMap d y).val.val.re,(hilbertMap d y).val.val.im) := by
  have h : (hilbertMap d y).val.val * algebraMap ℝ (Extension d) y.val.norm = y.val * y.val := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change (↑(y / star y) : Extension d) * _ = _
    rw [Units.val_div_eq_div_val, Units.coe_star, mul_comm y.val (star y.val),
      ← mul_assoc, div_mul_cancel₀ _ (star_ne_zero.mpr y.ne_zero)]
  have hn : y.val.norm ≠ 0 := unitDomain_mem y
  apply Prod.ext
  · exact (div_eq_iff hn).mpr (by simpa using congrArg QuadraticAlgebra.re h.symm)
  · exact (div_eq_iff hn).mpr (by simpa using congrArg QuadraticAlgebra.im h.symm)

theorem hilbertLift_base (x : (Extension d)ˣ) :
    hilbertLift x ((hilbertMap d x).val.val.re,(hilbertMap d x).val.val.im) ∈ unitDomain d := by
  have h : (hilbertMap d x).val.val * star x.val = x.val := by
    change (↑(x / star x) : Extension d) * _ = _
    rw [Units.val_div_eq_div_val, Units.coe_star, div_mul_cancel₀ _ (star_ne_zero.mpr x.ne_zero)]
  change (x.val + (hilbertMap d x).val.val * star x.val).norm ≠ 0
  rw [h, ← two_mul, ne_eq, QuadraticAlgebra.norm_eq_zero_iff_eq_zero]
  exact mul_ne_zero two_ne_zero x.ne_zero

theorem hilbertLift_section (x y : (Extension d)ˣ) (z : Torus d)
    (hy : (y.val.re,y.val.im) = hilbertLift x (z.val.val.re,z.val.val.im)) :
    hilbertMap d y = z := by
  have he : y.val = x.val + z.val.val * star x.val :=
    QuadraticAlgebra.ext (congrArg Prod.fst hy) (congrArg Prod.snd hy)
  apply Subtype.ext
  apply Units.ext
  change (↑(y / star y) : Extension d) = z.val.val
  rw [Units.val_div_eq_div_val, Units.coe_star, div_eq_iff (star_ne_zero.mpr y.ne_zero), he,
    star_add, star_mul', star_star, mul_add, ← mul_assoc z.val.val (star z.val.val),
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_one, map_one, one_mul, add_comm]

theorem smoothUnits_hilbertMap_iff (g : Torus d → ℂ) :
    g ∘ hilbertMap d ∈ smoothUnits d ↔ g ∈ torusTests d := by
  constructor
  · rintro ⟨H,hH,he⟩
    apply (mem_tests_iff_local (coords_continuous d) g).mpr
    refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
    intro z _
    obtain ⟨x,rfl⟩ := hilbertMap_surjective z
    have hx := hilbertLift_smooth x
    refine ⟨hilbertLift x ⁻¹' unitDomain d, H ∘ hilbertLift x,
      (unitDomain_open d).preimage hx.continuous, hilbertLift_base x,
      hH.comp hx.contDiffOn (fun _ h => h), ?_⟩
    intro w hw
    obtain ⟨y,hy⟩ := (unitDomain_iff _).mp hw
    exact (congrArg g (hilbertLift_section x y w hy)).symm.trans ((he y).trans (congrArg H hy))
  · rintro ⟨_,G,hG,rfl⟩
    exact ⟨G ∘ hilbertPlane d, hG.comp_contDiffOn (hilbertPlane_smooth d),
      fun y => congrArg G (hilbertPlane_apply y).symm⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets
