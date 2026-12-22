import Langlands.Endoscopy.EllipticSL2.SchwartzTransfer

/-! # The Cayley curve and extension from the regular norm-one torus -/

noncomputable section

open scoped MatrixGroups Topology QuadraticAlgebra
open Filter Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact

variable {F : Type} [NontriviallyNormedField F] (d : F) [Fact (¬ IsSquare d)]

theorem cayley_den_ne_zero (s : F) : 1 - d * s ^ 2 ≠ 0 := by
  intro h
  have he : ((1,s) : F × F) = 0 := (normForm_eq_zero (d := d) _).mp (by simpa [normForm] using h)
  exact one_ne_zero (congrArg Prod.fst he)

/-- Cayley parametrization near one, corresponding to `(1 + sη)/(1 - sη)`. -/
def cayley (s : F) : Torus d :=
  let z : Extension d := ⟨(1 + d * s ^ 2) / (1 - d * s ^ 2), 2 * s / (1 - d * s ^ 2)⟩
  have hn : Algebra.norm F z = 1 := by
    rw [norm_eq, QuadraticAlgebra.norm_def]
    dsimp only [z]
    have h := cayley_den_ne_zero d s
    field_simp
    ring
  have hu : IsUnit z := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← norm_eq, hn]
    exact isUnit_one
  ⟨hu.unit, MonoidHom.mem_ker.mpr (Units.ext hn)⟩

theorem cayley_re (s : F) :
    (cayley d s).val.val.re = (1 + d * s ^ 2) / (1 - d * s ^ 2) := rfl

theorem cayley_im (s : F) : (cayley d s).val.val.im = 2 * s / (1 - d * s ^ 2) := rfl

@[simp] theorem cayley_zero : cayley d 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  apply QuadraticAlgebra.ext
  · rw [cayley_re]
    simp
  · rw [cayley_im]
    simp

theorem cayley_continuous : Continuous (cayley d) := by
  apply (embed_isEmbedding d).continuous_iff.mpr
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (fun s => (embed d (cayley d s)).val)
  simp only [embed_val, matrix_apply, cayley_re, cayley_im]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := exact cayley_den_ne_zero d)

variable [CharZero F]

theorem dense_regular : Dense {w : Torus d | w.val.val.im ≠ 0} := by
  intro z
  by_cases hz : z.val.val.im ≠ 0
  · exact subset_closure hz
  push Not at hz
  have ha : z.val.val.re ≠ 0 := by
    intro h
    exact z.val.ne_zero (QuadraticAlgebra.ext h hz)
  have ht : Tendsto (fun s => z * cayley d s) (𝓝[≠] (0 : F)) (𝓝 z) := by
    have hc : Continuous (fun s => z * cayley d s) := continuous_const.mul (cayley_continuous d)
    simpa using (hc.continuousWithinAt (x := (0 : F)) (s := {0}ᶜ)).tendsto
  apply mem_closure_of_frequently_of_tendsto _ ht
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  change (z.val.val * (cayley d s).val.val).im ≠ 0
  rw [QuadraticAlgebra.im_mul, hz, cayley_im]
  simpa using mul_ne_zero ha (div_ne_zero (mul_ne_zero two_ne_zero hs) (cayley_den_ne_zero d s))

variable {d}

theorem eq_of_eqOn_regular {g h : Torus d → ℂ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ w : Torus d, w.val.val.im ≠ 0 → g w = h w) : g = h :=
  Continuous.ext_on (dense_regular d) hg hh fun w hw => he w hw

theorem existsUnique_torus_extension [ProperSpace F] (f : Torus d → ℂ)
    (hf : ∀ z : Torus d, ∃ c : ℂ, ∀ᶠ w in 𝓝 z, w.val.val.im ≠ 0 → f w = c) :
    ∃! g : SchwartzBruhat (Torus d), ∀ w : Torus d, w.val.val.im ≠ 0 → g w = f w := by
  choose g hg using hf
  have hl : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [(hg z).eventually_nhds] with x hx
    obtain ⟨w,hw,h₁,h₂⟩ := (dense_regular d).inter_nhds_nonempty ((hg x).and hx)
    exact (h₁ hw).symm.trans (h₂ hw)
  have he (w : Torus d) (hw : w.val.val.im ≠ 0) : g w = f w := ((hg w).self_of_nhds hw).symm
  refine ⟨⟨g,hl,HasCompactSupport.of_compactSpace _⟩, he, ?_⟩
  intro h hh
  exact Subtype.ext (eq_of_eqOn_regular h.locallyConstant.continuous hl.continuous
    (fun w hw => (hh w hw).trans (he w hw).symm))

end Langlands.Endoscopy.EllipticSL2
