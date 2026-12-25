import Langlands.Endoscopy.LieKernel.CartanCompactness
import Langlands.Endoscopy.Weighted.CommutingLattice
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Properness of rational orbits on a regular Cartan subalgebra -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

universe u

namespace Langlands.Endoscopy.LieKernel.CartanProper

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Shell

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [ProperSpace E]

/-- A continuous map whose coordinates are homogeneous of positive degrees and which
vanishes only at the origin has bounded sublevel sets of its norm. -/
theorem isBounded_norm_le {n : ℕ} (h : E → (Fin n → 𝕜)) (hc : Continuous h)
    (hh : ∀ a : 𝕜, a ≠ 0 → ∀ w (i : Fin n), h (a • w) i = a ^ (n - (i : ℕ)) * h w i)
    (h0 : ∀ w, h w = 0 → w = 0) (B : ℝ) :
    Bornology.IsBounded {w | ‖h w‖ ≤ B} := by
  obtain ⟨c, hc1⟩ := NormedField.exists_one_lt_norm 𝕜
  have hcpos : 0 < ‖c‖ := one_pos.trans hc1
  set S : Set E := Metric.closedBall 0 1 ∩ {w | ‖c‖⁻¹ ≤ ‖w‖} with hS
  have hSc : IsCompact S :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hpos : ∀ w ∈ S, 0 < ‖h w‖ := by
    intro w hw
    rw [norm_pos_iff]
    intro hw0
    have h2 : ‖c‖⁻¹ ≤ ‖w‖ := hw.2
    rw [h0 w hw0, norm_zero] at h2
    exact absurd h2 (not_le.2 (inv_pos.2 hcpos))
  obtain ⟨m₀, hm₀, hm₀S⟩ : ∃ m₀ > 0, ∀ w ∈ S, m₀ ≤ ‖h w‖ := by
    rcases S.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, by simp [hE]⟩
    · obtain ⟨w₀, hw₀, hmin⟩ :=
        hSc.exists_isMinOn hne (continuous_norm.comp hc).continuousOn
      exact ⟨‖h w₀‖, hpos w₀ hw₀, fun w hw => isMinOn_iff.mp hmin w hw⟩
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max 1 (B / m₀))).subset ?_
  intro w hw
  replace hw : ‖h w‖ ≤ B := hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hw1 : ‖w‖ ≤ 1
  · exact hw1.trans (le_max_left _ _)
  rw [not_le] at hw1
  have hw0 : w ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hw1
    linarith
  obtain ⟨d, hd0, hd1, hd2, -⟩ := rescale_to_shell hc1 one_pos hw0
  have hdS : d • w ∈ S := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hd1.le,
    by rw [one_div] at hd2; exact hd2⟩
  have hdn : ‖d‖ * ‖w‖ < 1 := by rwa [← norm_smul]
  have hdle : ‖d‖ ≤ 1 := by nlinarith [norm_nonneg d]
  have hB : 0 ≤ B := (norm_nonneg _).trans hw
  have hbound : ‖h (d • w)‖ ≤ ‖d‖ * B := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hB)).2 fun i => ?_
    rw [hh d hd0 w i, norm_mul, norm_pow]
    have hi : 1 ≤ n - (i : ℕ) := by have := i.2; omega
    have h1 : ‖d‖ ^ (n - (i : ℕ)) ≤ ‖d‖ := by
      calc ‖d‖ ^ (n - (i : ℕ)) ≤ ‖d‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hdle hi
        _ = ‖d‖ := pow_one _
    have h2 : ‖h w i‖ ≤ B := (norm_le_pi_norm (h w) i).trans hw
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hm₀d := (hm₀S _ hdS).trans hbound
  have hw' : ‖w‖ ≤ B / m₀ := by
    rw [le_div_iff₀ hm₀]
    have e1 := mul_le_mul_of_nonneg_right hm₀d (norm_nonneg w)
    have e2 := mul_le_mul_of_nonneg_left hdn.le hB
    nlinarith
  exact hw'.trans (le_max_right _ _)

/-- A continuous map whose coordinates are homogeneous of positive degrees and which
vanishes only at the origin is proper: preimages of compact sets are compact. -/
theorem isCompact_preimage {n : ℕ} (h : E → (Fin n → 𝕜)) (hc : Continuous h)
    (hh : ∀ a : 𝕜, a ≠ 0 → ∀ w (i : Fin n), h (a • w) i = a ^ (n - (i : ℕ)) * h w i)
    (h0 : ∀ w, h w = 0 → w = 0) {Q : Set (Fin n → 𝕜)} (hQ : IsCompact Q) :
    IsCompact (h ⁻¹' Q) := by
  obtain ⟨B, hB⟩ := hQ.isBounded.subset_closedBall 0
  refine Metric.isCompact_of_isClosed_isBounded (hQ.isClosed.preimage hc) ?_
  refine (isBounded_norm_le h hc hh h0 B).subset fun w hw => ?_
  have := hB hw
  rwa [Metric.mem_closedBall, dist_zero_right] at this

end Shell

section Proper

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- For a representation with injective differential, the only vector of the Cartan
subalgebra of a regular point whose characteristic polynomial has vanishing lower
coefficients is zero. -/
theorem eq_zero_of_coeff (hG : IsConnectedReductive G) {x : Space G} (hx : Regular G x)
    {N : ℕ} (σ : MatrixRepresentation G (Fin N))
    (hi : Function.Injective (σ.kernelDifferential (CommRingCat.of F))) {z : Space G}
    (hz : z ∈ Cartan G x) (h : ∀ i < N, tangentCoefficients σ z i = 0) : z = 0 := by
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have ht : CommutingPerturbation.ToralCentralizer G x.toMul := hx.2
  refine CommutingPerturbation.commuting_zero (AlgebraicClosure F) (Lie.finiteCoordinates G) σ hi
    (CommutingPerturbation.ToralCentralizer.baseChange (AlgebraicClosure F) ht) rfl ?_
    (LinearMap.mem_ker.1 hz)
  rw [map_zero, Matrix.charpoly_zero, Fintype.card_fin]
  have hm := Matrix.charpoly_monic (σ.kernelDifferential (CommRingCat.of F) z)
  have hd := Matrix.charpoly_natDegree_eq_dim (σ.kernelDifferential (CommRingCat.of F) z)
  rw [Fintype.card_fin] at hd
  ext i
  rw [Polynomial.coeff_X_pow]
  rcases lt_trichotomy i N with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    exact h i hlt
  · simp only [↓reduceIte]
    have := hm.coeff_natDegree
    rwa [hd] at this
  · simp only [hgt.ne', ↓reduceIte]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hgt)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- The characteristic-polynomial coefficients of a representation differential are
homogeneous: the coefficient of `X ^ i` scales by `a ^ (N - i)`. -/
theorem tangentCoefficients_smul_scalar {N : ℕ} (σ : MatrixRepresentation G (Fin N)) {a : F}
    (ha : a ≠ 0) (v : Space G) (i : ℕ) :
    tangentCoefficients σ (a • v) i = a ^ (N - i) * tangentCoefficients σ v i := by
  simp only [tangentCoefficients]
  rw [map_smul]
  rw [BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots ha, Polynomial.coeff_scaleRoots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, mul_comm]

/-- The points of a regular Cartan subalgebra whose rational orbit meets a compact set
lie in a compact subset of the Cartan subalgebra. -/
theorem cartanProperness : CartanPropernessStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG x hx K hK
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  obtain ⟨N, σ, hi⟩ := Lie.exists_injective_kernelDifferential (G := G)
  let V := Cartan G x
  let e := (Module.finBasis F V).equivFun
  let L : (Fin (Module.finrank F V) → F) →ₗ[F] Space G := V.subtype ∘ₗ e.symm.toLinearMap
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  let φ : Space G → (Fin N → F) := fun v i => tangentCoefficients σ v i
  have hφ : Continuous φ :=
    continuous_pi fun i => (continuous_apply (i : ℕ)).comp (continuous_tangentCoefficients σ)
  have hhom : ∀ a : F, a ≠ 0 → ∀ w (i : Fin N),
      (φ ∘ L) (a • w) i = a ^ (N - (i : ℕ)) * (φ ∘ L) w i := fun a ha w i => by
    simp only [Function.comp_apply, φ]
    rw [map_smul]
    exact tangentCoefficients_smul_scalar σ ha _ i
  have hzero : ∀ w, (φ ∘ L) w = 0 → w = 0 := fun w hw => by
    have h0 : L w = 0 := eq_zero_of_coeff hG hx σ hi (e.symm w).2
      (fun i hi => congrFun hw ⟨i, hi⟩)
    have h1 : e.symm w = 0 := Subtype.ext h0
    exact (LinearEquiv.map_eq_zero_iff e.symm).1 h1
  have hQ : IsCompact (φ '' K) := hK.image hφ
  have hcpt : IsCompact ((φ ∘ L) ⁻¹' (φ '' K)) := by
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    have : ProperSpace F :=
      ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    exact isCompact_preimage (φ ∘ L) (hφ.comp hL) hhom hzero hQ
  have hcont : Continuous fun w : Fin (Module.finrank F V) → F => e.symm w :=
    continuous_induced_rng.2 hL
  refine ⟨(fun w => e.symm w) '' ((φ ∘ L) ⁻¹' (φ '' K)), hcpt.image hcont, ?_⟩
  intro v g hg
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  have hLv : L (e v) = v.val := by
    change V.subtype (e.symm (e v)) = v.val
    rw [e.symm_apply_apply]
    rfl
  show φ (L (e v)) ∈ φ '' K
  rw [hLv]
  refine ⟨_, hg, ?_⟩
  funext i
  exact congrFun (tangentCoefficients_smul σ g v.val) i

end Proper

end Langlands.Endoscopy.LieKernel.CartanProper
