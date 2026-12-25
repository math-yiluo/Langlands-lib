import Langlands.Endoscopy.Tempered.IncidentDiscriminantStatement
import Langlands.Endoscopy.Tempered.FrameDiscriminantProof
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Mathlib.Topology.Instances.Matrix

/-! # A homogeneous comparison of the two determinant factors at the limit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Module Weighted Filter
open LinearMap (BilinForm)

namespace IncidentDiscriminant

variable {F Y : Type*} [Field F] [AddCommGroup Y] [Module F Y]

private theorem scale (A : Y →ₗ[F] Y) (a : Fˣ) :
    detModuloKernel ((a : F) • A) =
      (a : F) ^ finrank F (Y ⧸ A.ker) * detModuloKernel A := by
  have hk : A.ker.map (LinearEquiv.refl F Y : Y →ₗ[F] Y) = ((a : F) • A).ker := by
    rw [LinearMap.ker_smul _ _ a.ne_zero]
    simp
  let E := Submodule.Quotient.equiv A.ker ((a : F) • A).ker (LinearEquiv.refl F Y) hk
  unfold detModuloKernel
  rw [← LinearMap.det_smul]
  refine Eq.trans ?_ (LinearMap.det_conj _ E)
  congr 1
  ext x
  rfl

private theorem transform {I : Type*} [Fintype I] [DecidableEq I]
    (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y) (c : Y → I → Y) (k : I → ℕ) (X w : Y)
    (hr : finrank F (Y ⧸ LinearMap.ker (d X)) = ∑ i, 2 * k i)
    (hw : w ∈ frameDilationLocus β d c k X) :
    ∃ r : F, r ≠ 0 ∧ detModuloKernel (d w) = r * detModuloKernel (d X) ∧
      framePairing β (c w) (c w) = r * framePairing β (c X) (c X) := by
  obtain ⟨a, g, hβ, hd, hc⟩ := hw
  refine ⟨(a : F) ^ (∑ i, 2 * k i), pow_ne_zero _ a.ne_zero, ?_, ?_⟩
  · have he : d w = (g : Y →ₗ[F] Y) ∘ₗ ((a : F) • d X) ∘ₗ (g.symm : Y →ₗ[F] Y) := by
      apply LinearMap.ext
      intro z
      obtain ⟨z, rfl⟩ := g.surjective z
      simp [hd]
    rw [he, LeviDiscriminant.detModuloKernel_conj, scale, hr]
  · let t := fun i => (a : F) ^ k i
    let A := Matrix.of fun i j => β (c X i) (c X j)
    let B := Matrix.of fun i j => t j * A i j
    have he : Matrix.of (fun i j => β (c w i) (c w j)) = Matrix.of fun i j => t i * B i j := by
      ext i j
      simp [hc, t, B, A, hβ, smul_eq_mul]
      exact mul_left_comm _ _ _
    have he' : (∏ i, t i) * (∏ i, t i) = (a : F) ^ (∑ i, 2 * k i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      rw [two_mul, pow_add]
    unfold framePairing
    rw [he, Matrix.det_mul_column t B, show B.det = _ from Matrix.det_mul_row t A,
      ← mul_assoc, he']

end IncidentDiscriminant

private theorem continuous_pairing {F Y I : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [Fintype I] [DecidableEq I] (β : BilinForm F Y) (a b : Y → I → Y)
    (ha : ∀ i, Continuous (fun w => a w i)) (hb : ∀ i, Continuous (fun w => b w i)) :
    Continuous (fun w => framePairing β (a w) (b w)) := by
  let : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  apply Continuous.matrix_det
  exact continuous_matrix (fun i j =>
    (IsModuleTopology.continuous_bilinear_of_finite_left β).comp ((ha i).prodMk (hb j)))

theorem incidentDiscriminant : IncidentDiscriminantStatement := by
  intro F _ _ Y _ _ _ I _ _ J _ _ β d c k p X x hβ hsk hd hc hk hb hr hcl M
  obtain ⟨b, hb⟩ := hb
  let m := fun w => Sum.elim (c w) p
  have hm (i : I ⊕ J) : Continuous (fun w => m w i) := by
    cases i with
    | inl i => exact hc i
    | inr j => exact continuous_const
  have hx : LinearIndependent F (m x) := by rw [show m x = b from hb.symm]; exact b.linearIndependent
  have hnear : ∀ᶠ w in 𝓝 x, LinearIndependent F (m w) :=
    (continuous_pi hm).continuousAt.tendsto.eventually hx.eventually
  have hcard := (finrank_eq_card_basis b).symm
  let P := fun w => framePairing β (m w) (m w)
  let Q := fun w => framePairing β p (d w ∘ p)
  have hP : Continuous P := continuous_pairing β m m hm hm
  have hQ : Continuous Q := continuous_pairing β (fun _ => p) (fun w => d w ∘ p)
    (fun _ => continuous_const) (fun j => hd (p j))
  have hdet : ∀ᶠ w in 𝓝 x, P w ≠ 0 ∧ Q w ≠ 0 ∧
      P w * detModuloKernel (d w) = framePairing β (c w) (c w) * Q w := by
    filter_upwards [hk, hnear] with w hker hli
    exact frameDiscriminant_identity β (d w) (c w) p hβ (hsk w) hker
      ⟨basisOfLinearIndependentOfCardEqFinrank' (m w) hli hcard,
        coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _⟩
  obtain ⟨hp, hq, _⟩ := hdet.self_of_nhds
  refine ⟨hp, hq, ?_⟩
  have he : P x * detModuloKernel (d X) = framePairing β (c X) (c X) * Q x := by
    refine tendsto_nhds_unique_of_frequently_eq ((hP.mul continuous_const).tendsto x)
      ((continuous_const.mul hQ).tendsto x) ?_
    refine ((mem_closure_iff_frequently.mp hcl).and_eventually hdet).mono ?_
    rintro w ⟨hw, _, _, eq⟩
    obtain ⟨r, hne, h₁, h₂⟩ := IncidentDiscriminant.transform β d c k X w hr hw
    rw [h₁, h₂, mul_left_comm, mul_assoc] at eq
    exact mul_left_cancel₀ hne eq
  rw [← mul_div_assoc, eq_div_iff hq, mul_comm (detModuloKernel (d X))]
  exact he.symm

end Langlands.Endoscopy.Tempered
