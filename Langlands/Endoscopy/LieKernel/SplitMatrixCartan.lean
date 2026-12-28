import Langlands.Endoscopy.LieKernel.SplitMatrixSplit
import Langlands.Endoscopy.LieKernel.RegularCartanConull

/-! # Diagonal Cartan coordinates and a single summand in the Weyl formula -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

variable {F : Type u} [Field F]

/-- A diagonal point with specified ordered entries. -/
abbrev diagPt (p s : F) : Space (G2 F) := coord (Matrix.diagonal ![p, s])

/-- Identify the Lie centralizer by reading the two diagonal entries. -/
def diagEquiv {c d : F} (hcd : c ≠ d) : (F × F) ≃ₗ[F] Cartan (G2 F) (diagPt c d) where
  toFun t := ⟨diagPt t.1 t.2, (coord_mem_cartan_diag hcd _).mpr (by simp)⟩
  invFun y := ((coord (F := F)).symm y.val 0 0, (coord (F := F)).symm y.val 1 1)
  map_add' x y := by
    apply Subtype.ext
    change coord _ = coord _ + coord _
    rw [← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r x := by
    apply Subtype.ext
    change coord _ = r • coord _
    rw [← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  left_inv t := by simp [diagPt]
  right_inv y := by
    have h := (mem_cartan_diag hcd _).mp y.prop
    apply Subtype.ext
    apply coord.symm.injective
    simp only [diagPt, LinearEquiv.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1, h.2]

theorem diagEquiv_val {c d : F} (hcd : c ≠ d) (t : F × F) :
    (diagEquiv hcd t).val = diagPt t.1 t.2 := rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2 measurableSpaceF borelSpaceF secondCountableF
  lam_isAddHaarMeasure t2Space_F isModuleTopology_space

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Include a prescribed regular point among the representatives by replacing the point of
its class. -/
theorem exists_cartans_point (C : Cartans (G2 F)) {z : Space (G2 F)} (hz : Regular (G2 F) z) :
    ∃ D : Cartans (G2 F), ∃ j, D.point j = z := by
  obtain ⟨j, g, hg⟩ := C.covers z hz
  let p (i : Fin C.n) := if i = j then z else C.point i
  have hp : ∀ i, Regular (G2 F) (p i) := by
    intro i
    unfold p
    split
    · exact hz
    · exact C.regular i
  have ht : ∀ i, ∃ k, SendsTorus (G2 F) (C.point i) (p i) k := by
    intro i
    by_cases hij : i = j
    · subst i
      exact ⟨g, by simpa [p] using hg⟩
    · refine ⟨1, fun t => ?_⟩
      simp [p, hij]
  have hc : ∀ x, Regular (G2 F) x → ∃ i k, SendsTorus (G2 F) (p i) x k := by
    intro x hx
    obtain ⟨i, k, hk⟩ := C.covers x hx
    obtain ⟨l, hl⟩ := ht i
    exact ⟨i, _, sendsTorus_trans (OrbitMeasuresProof.sendsTorus_symm hl) hk⟩
  have hu : ∀ i l k, SendsTorus (G2 F) (p i) (p l) k → i = l := by
    intro i l k hk
    obtain ⟨_, hi⟩ := ht i
    obtain ⟨_, hl⟩ := ht l
    exact C.unique i l _ (sendsTorus_trans (sendsTorus_trans hi hk)
      (OrbitMeasuresProof.sendsTorus_symm hl))
  exact ⟨⟨C.n, p, hp, hc, hu⟩, j, show p j = z by simp [p]⟩

variable [CharZero F] {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
  (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))

include ht

/-- In diagonal coordinates the self-dual Cartan measure is the product of the self-dual
measures for multiplication. -/
theorem dZ_diag {c d : F} (hcd : c ≠ d) :
    P.dZ (diagPt c d) = ((lam ψ).prod (lam ψ)).map (diagEquiv hcd) := by
  let z := diagPt c d
  let B := P.pairing.form.restrict (Cartan (G2 F) z)
  have hB : B.IsSymm := ⟨fun v w => P.pairing.symmetric.eq v.val w.val⟩
  have hform : ∀ t s, B (diagEquiv hcd t) (diagEquiv hcd s) =
      prodBilinForm mulForm mulForm t s := by
    intro t s
    change P.pairing.form (coord _) (coord _) = _
    rw [ht]
    simp [prodBilinForm_apply]
  have hm := map_selfDualMeasure_pairing_of_modulus_eq_one ψ _ B
    (WeylSplit.isSymm_prod mulForm_isSymm mulForm_isSymm) hB
    (prodBilinForm_nondegenerate mulForm_nondegenerate mulForm_nondegenerate)
    (OrbitMeasuresProof.restrict_nondegenerate P.pairing (regular_diag hcd))
    (diagEquiv hcd) (LinearEquiv.refl F _) hform (by rw [LinearEquiv.det_refl, map_one])
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (F × F)ˣ := borel _
  have : BorelSpace (F × F)ˣ := ⟨rfl⟩
  have he := ((selfDualPi.{u, u, u, u} F).2 F F).1 ψ mulForm mulForm mulForm_isSymm
    mulForm_isSymm mulForm_nondegenerate mulForm_nondegenerate
  rw [he] at hm
  exact hm.symm

set_option maxRecDepth 4000 in
theorem integral_dZ_diag {c d : F} (hcd : c ≠ d) (φ : Space (G2 F) → ℂ) :
    (∫ y : Cartan (G2 F) (diagPt c d), φ y.val ∂P.dZ (diagPt c d)) =
      ∫ t : F × F, φ (diagPt t.1 t.2) ∂((lam ψ).prod (lam ψ)) := by
  have htop : IsModuleTopology F (Cartan (G2 F) (diagPt c d)) := isModuleTopology_submodule _
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan (G2 F) (diagPt c d))
  have := IsModuleTopology.toContinuousSMul F (Cartan (G2 F) (diagPt c d))
  let e : F × F ≃ₜ Cartan (G2 F) (diagPt c d) :=
    { toEquiv := (diagEquiv hcd).toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (diagEquiv hcd).toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap (diagEquiv hcd).symm.toLinearMap }
  rw [dZ_diag P ht hcd]
  exact integral_map_equiv e.toMeasurableEquiv (fun y => φ y.val)

/-- A Weyl sum whose nonzero terms all have split centralizer. -/
theorem weylSum_diag {c d : F} (hcd : c ≠ d) {C : Cartans (G2 F)} {j : Fin C.n}
    (hj : C.point j = diagPt c d) {φ : Space (G2 F) → ℂ} {v : ℂ}
    (hφ : ∀ y, φ y ≠ 0 → Regular (G2 F) y ∧ ∃ g, SendsTorus (G2 F) (diagPt c d) y g)
    (h : P.WeylSum C φ v) :
    v = (2 : ℂ)⁻¹ * ∫ t : F × F, φ (diagPt t.1 t.2) ∂((lam ψ).prod (lam ψ)) := by
  rw [h.2, Finset.sum_eq_single j]
  · rw [hj, weylOrder_diag hcd, integral_dZ_diag P ht hcd]
    norm_num
  · intro i _ hij
    have hzero : ∀ y : Cartan (G2 F) (C.point i), φ y.val = 0 := by
      intro y
      by_contra hy
      obtain ⟨hr, g, hg⟩ := hφ _ hy
      have ht' := RegularCartan.torus_eq_of_regular (C.regular i) y hr
      apply hij
      symm
      apply C.unique j i g
      intro t
      rw [hj, ← ht']
      exact hg t
    simp [hzero]
  · simp

end Langlands.Endoscopy.LieKernel.SplitMatrix
