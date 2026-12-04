import Langlands.AbelianScheme.ComplexFamilyPeriodBases
import Langlands.AbelianScheme.ComplexPeriodFamiliesStatement

/-! # Local period bases in complex abelian families -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open Set Filter Topology Metric Matrix
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.ComplexFamily

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.AdaptedChart Langlands.Analysis.LocalGroupLaw

attribute [local instance] rationalSchemeTopology

variable {S : Over ComplexBase} {A : AbelianScheme S.left} {p : RationalPoint ℂ S}
  {D : ChartData A p}

namespace ChartData.Window

variable (W : D.Window)

/-! ## The frame of a period basis over the centre -/

section FrameOf

variable (e : ComplexExponential (complexAbelianFiber A p)) {r : ℕ}
  (b : Module.Basis (Fin r) ℤ e.periodLattice)

/-- The real coordinates on the fibre direction over the centre given by an integral basis of
the period lattice of `e`. -/
def frameCoords : D.K →+ (Fin r → ℝ) :=
  (b.ofZLatticeBasis ℝ e.periodLattice).equivFun.toLinearMap.toAddMonoidHom.comp
    (W.cmpEquiv W.mem_qball e).symm.toLinearMap.toAddMonoidHom

theorem frameCoords_apply (k : D.K) :
    W.frameCoords e b k =
      (b.ofZLatticeBasis ℝ e.periodLattice).equivFun ((W.cmpEquiv W.mem_qball e).symm k) :=
  rfl

/-- The frame over the centre given by an integral basis of the period lattice of `e`. -/
def frameOf : W.Frame r where
  c j := W.cmpEquiv W.mem_qball e (b j)
  κ := W.frameCoords e b
  continuous_κ :=
    (LinearMap.continuous_of_finiteDimensional
      (b.ofZLatticeBasis ℝ e.periodLattice).equivFun.toLinearMap).comp
      (LinearMap.continuous_of_finiteDimensional (W.cmpEquiv W.mem_qball e).symm.toLinearMap)
  κ_smul t k := by
    rw [frameCoords_apply, frameCoords_apply, map_smul, ofReal_smul_pi, map_smul]
  κ_injective :=
    (b.ofZLatticeBasis ℝ e.periodLattice).equivFun.injective.comp
      (W.cmpEquiv W.mem_qball e).symm.injective
  κ_c j := by
    classical
    rw [frameCoords_apply, LinearEquiv.symm_apply_apply,
      ← Module.Basis.ofZLatticeBasis_apply ℝ e.periodLattice b j]
    funext i
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  exp_c j := (W.mem_periodLattice_iff W.mem_qball _).1 (b j).2
  span_c k hk := by
    have hx : (W.cmpEquiv W.mem_qball e).symm k ∈ e.periodLattice :=
      (W.mem_periodLattice_iff W.mem_qball _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hk)
    refine ⟨fun j => b.repr ⟨_, hx⟩ j, ?_⟩
    have h := congrArg
      (fun y : e.periodLattice => W.cmpEquiv W.mem_qball e (y : Fin e.dimension → ℂ))
      (b.sum_repr ⟨_, hx⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_zsmul,
      LinearEquiv.apply_symm_apply] at h
    exact h.symm

end FrameOf

namespace Frame

variable {W} {r : ℕ} (F : W.Frame r)

/-! ## A path-connected neighbourhood of generation -/

/-- A path-connected open neighbourhood of the centre over which the lattice sections form
integral bases of the kernels. -/
theorem exists_nbhd [IsSeparated S.hom] :
    ∃ U : Set (RationalPoint ℂ S), IsOpen U ∧ IsPathConnected U ∧ p ∈ U ∧ ∀ q ∈ U, F.Gen q := by
  have h1 : D.cS.ofCoord ⁻¹' {q | F.Gen q} ∈ 𝓝 D.s₀ := by
    refine (D.cS.continuousAt_ofCoord D.s₀_mem_target).preimage_mem_nhds ?_
    rw [D.ofCoord_s₀]
    exact F.eventually_gen
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 h1
  set ε'' := min ε' W.ε with hε''
  have hpos : 0 < ε'' := lt_min hε' W.ε_pos
  have hsub : ball D.s₀ ε'' ⊆ ball D.s₀ W.ε := ball_subset_ball (min_le_right _ _)
  have hU : D.cS.ofCoord '' ball D.s₀ ε'' =
      D.cS.source ∩ D.cS.toCoord ⁻¹' ball D.s₀ ε'' := by
    ext q
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨D.cS.ofCoord_mem_source (W.ball_sub (hsub hs)), ?_⟩
      change D.cS.toCoord (D.cS.ofCoord s) ∈ ball D.s₀ ε''
      rw [W.toCoord_ofCoord (hsub hs)]
      exact hs
    · rintro ⟨hq, hs⟩
      exact ⟨D.cS.toCoord q, hs, D.cS.ofCoord_toCoord hq⟩
  refine ⟨D.cS.ofCoord '' ball D.s₀ ε'', ?_, ?_, ⟨D.s₀, mem_ball_self hpos, D.ofCoord_s₀⟩, ?_⟩
  · rw [hU]
    exact D.cS.continuousOn_toCoord.isOpen_inter_preimage D.cS.isOpen_source isOpen_ball
  · exact ((convex_ball D.s₀ ε'').isPathConnected (nonempty_ball.2 hpos)).image'
      (D.cS.continuousOn_ofCoord.mono fun s hs => W.ball_sub (hsub hs))
  · rintro _ ⟨s, hs, rfl⟩
    exact hball (ball_subset_ball (min_le_left _ _) hs)

/-! ## The period neighbourhood -/

variable (u : ComplexExponentialSystem) {U : Set (RationalPoint ℂ S)}

theorem continuous_complexStructure (hgen : ∀ q ∈ U, F.Gen q) :
    Continuous fun q : U => complexStructureInPeriodBasis (u.obj (complexAbelianFiber A q.1))
      (F.perBasis (hgen q.1 q.2) (u.obj _)) := by
  refine Continuous.congr
    (f := fun q : U => (fun i j => F.coords q.1 (Complex.I • F.sec j q.1) i :
      Matrix (Fin r) (Fin r) ℝ)) ?_ ?_
  · refine continuous_matrix fun i j => ?_
    refine continuous_subtype_of_continuousAt
      (G := fun q => F.coords q (Complex.I • F.sec j q) i) fun q hq => ?_
    have hg := hgen q hq
    exact ContinuousAt.comp (g := fun x : Fin r → ℝ => x i)
      (f := fun q => F.coords q (Complex.I • F.sec j q)) (continuous_apply i).continuousAt
      (F.continuousAt_coords hg.1
        (continuousAt_fun_const_smul Complex.I (F.continuousAt_sec hg.1.1 j)))
  · intro q
    funext i j
    exact (F.complexStructure_eq (hgen q.1 q.2) _ i j).symm

theorem continuous_endomorphism (hgen : ∀ q ∈ U, F.Gen q) (f : A ⟶ A) :
    Continuous (fun q : U =>
      (fun i j => (F.perBasis (hgen q.1 q.2) (u.obj _)).repr
        (u.periodMap ((AbelianScheme.baseChange q.1.left).map f)
          (F.perBasis (hgen q.1 q.2) (u.obj _) j)) i) :
        U → Matrix (Fin r) (Fin r) ℤ) := by
  refine continuous_matrix fun i j => ?_
  refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
  refine Continuous.congr
    (f := fun q : U => F.coords q.1 (W.endLin u f q.1 (F.sec j q.1)) i) ?_ ?_
  · refine continuous_subtype_of_continuousAt
      (G := fun q => F.coords q (W.endLin u f q (F.sec j q)) i) fun q hq => ?_
    have hg := hgen q hq
    have hlin : ContinuousAt (fun q => W.endLin u f q (F.sec j q)) q :=
      W.continuousAt_apply (g := fun z => z ≫ endTot f) (φ := W.endLin u f)
        (continuous_rationalSchemePointMap ℂ (endTot f))
        (fun q' hq' v => W.expTot_endLin u f hq' v) (Gen.mem_qball F hg)
        (F.continuousAt_sec hg.1.1 j)
    exact ContinuousAt.comp (g := fun x : Fin r → ℝ => x i)
      (f := fun q => F.coords q (W.endLin u f q (F.sec j q))) (continuous_apply i).continuousAt
      (F.continuousAt_coords hg.1 hlin)
  · intro q
    exact (F.endMatrix_eq (hgen q.1 q.2) u f i j).symm

theorem continuous_torsion (hgen : ∀ q ∈ U, F.Gen q) (n : ℕ) (hn : 0 < n) (i : Fin r) :
    Continuous fun q : U =>
      complexAbelianFiberPoint A q.1
        (GroupScheme.Tate.toSection (complexAbelianFiber A q.1).toGrp complexTest n
          ((u.obj (complexAbelianFiber A q.1)).periodTorsionMap n hn
            (F.perBasis (hgen q.1 q.2) _ i))) := by
  refine Continuous.congr (f := fun q : U => W.expTot q.1 ((n : ℂ)⁻¹ • F.sec i q.1)) ?_ ?_
  · refine continuous_subtype_of_continuousAt
      (G := fun q => W.expTot q ((n : ℂ)⁻¹ • F.sec i q)) fun q hq => ?_
    have hg := hgen q hq
    exact W.continuousAt_expTot_comp (g := fun q => q) (v := fun q => (n : ℂ)⁻¹ • F.sec i q)
      (Gen.mem_qball F hg) continuousAt_id
      (continuousAt_fun_const_smul _ (F.continuousAt_sec hg.1.1 i))
  · intro q
    exact (F.fiberPoint_torsion (hgen q.1 q.2) u n hn i).symm

/-- The period neighbourhood given by the lattice sections of a frame over an open
path-connected neighbourhood of generation. -/
def periodNeighborhood (U : Set (RationalPoint ℂ S)) (hU : IsOpen U) (hUc : IsPathConnected U)
    (hpU : p ∈ U) (hgen : ∀ q ∈ U, F.Gen q) : ComplexPeriodNeighborhood A u p where
  neighborhood := U
  isOpen := hU
  isPathConnected := hUc
  mem := hpU
  rank := r
  periodBasis q := F.perBasis (hgen q.1 q.2) (u.obj _)
  continuous_complexStructure := F.continuous_complexStructure u hgen
  continuous_endomorphism f := F.continuous_endomorphism u hgen f
  continuous_torsion n hn i := F.continuous_torsion u hgen n hn i

end Frame

end ChartData.Window

end Langlands.AbelianScheme.ComplexFamily

namespace Langlands.AbelianScheme

open ComplexFamily

/-- Local period bases in complex abelian families: over a smooth separated quasi-compact
complex base, every complex point has a path-connected open neighbourhood with integral bases
of the period lattices of the fibres in which the complex structures vary continuously, the
endomorphisms act by locally constant integral matrices and the torsion sections are
continuous. -/
theorem complexPeriodFamilies : ComplexPeriodFamiliesStatement := by
  intro u S _ _ _ A p
  obtain ⟨D⟩ := nonempty_chartData (A := A) (p := p)
  obtain ⟨W⟩ := D.nonempty_window
  have := ZLattice.module_free ℝ (u.obj (complexAbelianFiber A p)).periodLattice
  let F := W.frameOf (u.obj (complexAbelianFiber A p))
    (Module.finBasis ℤ (u.obj (complexAbelianFiber A p)).periodLattice)
  obtain ⟨U, hU, hUc, hpU, hgen⟩ := F.exists_nbhd
  exact ⟨F.periodNeighborhood u U hU hUc hpU hgen⟩

end Langlands.AbelianScheme
