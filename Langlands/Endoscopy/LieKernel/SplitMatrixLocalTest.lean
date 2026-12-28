import Langlands.Endoscopy.LieKernel.SplitMatrixMass

/-! # Compact open tests isolating a split regular orbit -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2 measurableSpaceF borelSpaceF secondCountableF
  lam_isAddHaarMeasure t2Space_F isModuleTopology_space

/-- The sum of the phases for the two possible orderings of the eigenvalues. -/
def phases (ψ : UnitaryAdditiveCharacter F) (a b c d : F) : ℂ :=
  ψ.complex (a * c + b * d) + ψ.complex (b * c + a * d)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem phases_swap (ψ : UnitaryAdditiveCharacter F) (a b c d : F) :
    phases ψ a b d c = phases ψ a b c d := by
  unfold phases
  rw [add_comm (a * d), add_comm (b * d), add_comm]

theorem eventually_phases (ψ : UnitaryAdditiveCharacter F) (a b c d : F) :
    ∀ᶠ t : F × F in 𝓝 (c, d), phases ψ a b t.1 t.2 = phases ψ a b c d := by
  have he := isSelfDualBicharacter_pairingCharacter ψ (V := F × F)
    (B := prodBilinForm mulForm mulForm)
    (WeylSplit.isSymm_prod mulForm_isSymm mulForm_isSymm)
    (prodBilinForm_nondegenerate mulForm_nondegenerate mulForm_nondegenerate)
  have heq : ∀ u : F × F, ∀ᶠ t : F × F in 𝓝 (c, d),
      ψ.complex (u.1 * t.1 + u.2 * t.2) = ψ.complex (u.1 * c + u.2 * d) := by
    intro u
    have hp : Tendsto (fun t : F × F => (u, t)) (𝓝 (c, d)) (𝓝 (u, (c, d))) :=
      (continuous_const.prodMk continuous_id).tendsto _
    exact hp.eventually (he.isLocallyConstant.eventually_eq (u, (c, d)))
  filter_upwards [heq (a, b), heq (b, a)] with t h1 h2
  exact congrArg₂ (· + ·) h1 h2

variable {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)

/-- Compact open neighborhoods supply nonnegative tests of nonzero ambient integral. -/
theorem small_test {z : Space (G2 F)} {U : Set (Space (G2 F))} (hU : U ∈ 𝓝 z) :
    ∃ f : SchwartzBruhat (Space (G2 F)), (∀ y, f.val y = (‖f.val y‖ : ℂ)) ∧
      (∫ y, f.val y ∂P.dx) ≠ 0 ∧ ∀ y, f.val y ≠ 0 → y ∈ U := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space (G2 F))
  have := compactOpenExhaustion_of_finiteDimensional F (Space (G2 F))
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G2 F)
  have h0 : (fun v => z + v) ⁻¹' U ∈ 𝓝 (0 : Space (G2 F)) := by
    have hc : ContinuousAt (fun v => z + v) 0 := (continuous_const.add continuous_id).continuousAt
    apply hc.preimage_mem_nhds
    show U ∈ 𝓝 (z + 0)
    rw [add_zero]
    exact hU
  obtain ⟨L, hLc, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset _ h0
  have : ContinuousSub (Space (G2 F)) := IsTopologicalAddGroup.to_continuousSub
  let S : Set (Space (G2 F)) := (fun y => y - z) ⁻¹' L
  have ho : IsOpen S := hLo.preimage (continuous_id.sub continuous_const)
  have hc : IsCompact S := (Homeomorph.subRight z).isCompact_preimage.mpr hLc
  have hz : z ∈ S := by
    change z - z ∈ L
    rw [sub_self]
    exact L.zero_mem
  have hsub : S ⊆ U := by
    intro y hy
    simpa using hLU hy
  have hf : S.indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhatSubmodule (Space (G2 F)) := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_,
      HasCompactSupport.intro hc fun y hy => Set.indicator_of_notMem hy _⟩
    by_cases hy : y ∈ S
    · filter_upwards [ho.mem_nhds hy] with w hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hy]
    · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy] with w hw
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hy]
  refine ⟨⟨_, hf⟩, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ S <;> simp [hy]
  · have : P.dx.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
    have hpos : P.dx.real S ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos (ho.measure_pos P.dx ⟨z, hz⟩).ne' hc.measure_lt_top.ne).ne'
    change (∫ y, S.indicator (fun _ => (1 : ℂ)) y ∂P.dx) ≠ 0
    rw [integral_indicator_const _ ho.measurableSet]
    exact smul_ne_zero hpos one_ne_zero
  · intro y hy
    change S.indicator (fun _ => (1 : ℂ)) y ≠ 0 at hy
    exact hsub (Set.mem_of_indicator_ne_zero hy)

variable [CharZero F]

/-- On all orbits detected by this test, the kernel and both phases together are fixed.
Only the split centralizer class can contribute. -/
theorem local_test (hP : P.IsKernel) {a b c d : F} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ f : SchwartzBruhat (Space (G2 F)), (∀ y, f.val y = (‖f.val y‖ : ℂ)) ∧
      (∫ y, f.val y ∂P.dx) ≠ 0 ∧
      (∀ y, P.J y f ≠ 0 → Regular (G2 F) y ∧ ∃ g, SendsTorus (G2 F) (diagPt c d) y g) ∧
      (∀ y, P.J y f ≠ 0 → P.iHat (diagPt a b) y = P.iHat (diagPt a b) (diagPt c d)) ∧
      ∀ p s, P.J (diagPt p s) f ≠ 0 → phases ψ a b p s = phases ψ a b c d := by
  let x := diagPt a b
  let z := diagPt c d
  have hp : Tendsto (fun y : Space (G2 F) => (x, y)) (𝓝 z) (𝓝 (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hi : ∀ᶠ y in 𝓝 z, P.iHat x y = P.iHat x z :=
    hp.eventually (hP.locallyConstant x z (regular_diag hab) (regular_diag hcd))
  let A := {t : F × F | phases ψ a b t.1 t.2 = phases ψ a b c d}
  have hs := eventually_split hcd (A := A) (eventually_phases ψ a b c d)
  obtain ⟨f, hf, hI, hU⟩ := small_test P (hi.and hs)
  refine ⟨f, hf, hI, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hr, g, hg⟩ := J_ne_zero P hy
    obtain ⟨p, s, hps, -, k, hk⟩ := (hU _ hg).2
    have ht : torus (G2 F) z = torus (G2 F) (diagPt p s) :=
      (torus_diag_eq hcd).trans (torus_diag_eq hps).symm
    have he := sendsTorus_smul ht (g⁻¹ * k)
    rw [mul_smul, show k • diagPt p s = g • y from hk, inv_smul_smul] at he
    exact ⟨hr, _, he⟩
  · intro y hy
    obtain ⟨-, g, hg⟩ := J_ne_zero P hy
    have he := hP.invariant 1 g x y
    rw [one_smul] at he
    exact he.symm.trans (hU _ hg).1
  · intro p s hy
    obtain ⟨-, g, hg⟩ := J_ne_zero P hy
    obtain ⟨p', s', -, ht, k, hk⟩ := (hU _ hg).2
    rcases eigen_eq hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht
    · exact (phases_swap ψ a b _ _).trans ht

end Langlands.Endoscopy.LieKernel.SplitMatrix
