import Langlands.Covering.KazhdanPatterson.RealKPSpinPullback
import Langlands.Covering.KazhdanPatterson.SeparatedCocycleValues

/-! # The Banks–Levy–Sepanski section of the real spin pullback -/

namespace Langlands.KazhdanPatterson

open KTheory (realQuadraticHilbertSymbol realQuadraticHilbertSymbol_apply)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable (r : ℕ)

local notation "A" => (rootsOfUnity 2 ℝ)
local notation "H" => realQuadraticHilbertSymbol
local notation "q" => (realSLSpinProjection (r + 1))
local notation "hq" => (realSLSpinProjection_surjective (r + 1))
local notation "hc" => (realSLSpinKernel_central (r + 1))
local notation "hk" => (realSLSpinKernel_sq (r + 1))
local notation "ρ" => (MulEquiv.toMonoidHom (MulEquiv.symm (realSLSpinKernelEquiv (r + 1))))

private theorem two_ne_zero : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num

private theorem hilbert_inv (x y : ℝˣ) : H⁻¹ x y = H x y := by
  change (H x y)⁻¹ = H x y
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact Subtype.ext (H x y).property)

private theorem hilbert_skew (x y : ℝˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
  have h : H x y = H y x := by simp only [realQuadraticHilbertSymbol_apply, and_comm]
  rw [hilbert_inv x y, hilbert_inv y x, ← h, ← pow_two]
  exact Subtype.ext (H x y).property

private theorem simpleCorootCoefficient (i : Fin r) (x y : ℝˣ) :
    ρ ((powerMonomialLiftData 2 hq two_ne_zero).simpleCorootDefect i x y) = H⁻¹ x y := by
  rw [hilbert_inv]
  apply (realSLSpinKernelEquiv (r + 1)).injective
  apply Subtype.ext
  rw [show (realSLSpinKernelEquiv (r + 1)) (ρ _) = _ from MulEquiv.apply_symm_apply _ _]
  exact (typeASteinberg_map_defect_eq_powerLift 2 hq two_ne_zero hc hk (realSpinSteinbergHom r)
    (realSpinSteinbergHom_projection r) i x y).symm.trans
      (realSpinSteinbergHom_defect r (TypeARoot.simple i) x y)

/-- The normalized Bruhat cocycle formed directly from the real spin extension. -/
noncomputable def realSpinBruhatKPCocycle (c : ℤ) : CentralTwoCocycle (GeneralLinear r ℝ) A :=
  powerBruhatKPCocycle 2 hq two_ne_zero hc hk ρ H c

/-- Change from normalized Bruhat coordinates to the original spin pullback coordinates. -/
noncomputable def realSpinBruhatMapData (c : ℤ) :
    NormalizedTwoCocycle.MapData (realSpinBruhatKPCocycle r c) (realSpinKPCocycle r c)
      (MonoidHom.id A) (MonoidHom.id (GeneralLinear r ℝ)) :=
  twistedSectionMapData (powerBruhatLiftData 2 hq two_ne_zero hc hk).sectionMap
    (realSpinSection r) ρ hc H (c + 1)

/-- The normalized Bruhat coordinates and spin pullback coordinates give the same central extension. -/
noncomputable def realSpinBruhatEquiv (c : ℤ) :
    (realSpinBruhatKPCocycle r c).Extension ≃* (realSpinKPCocycle r c).Extension :=
  (realSpinBruhatMapData r c).toMulEquiv Function.bijective_id Function.bijective_id

@[simp]
theorem realSpinBruhatEquiv_right (c : ℤ) (x : (realSpinBruhatKPCocycle r c).Extension) :
    (realSpinBruhatEquiv r c x).right = x.right :=
  (realSpinBruhatMapData r c).toMonoidHom_right x

@[simp]
theorem realSpinBruhatEquiv_inl (c : ℤ) (a : A) :
    realSpinBruhatEquiv r c (inl (realSpinBruhatKPCocycle r c) a) = inl (realSpinKPCocycle r c) a :=
  (realSpinBruhatMapData r c).toMonoidHom_inl a

/-- The real pullback topology in normalized Bruhat coordinates. -/
@[instance_reducible]
noncomputable def realSpinBruhatTopology (c : ℤ) : TopologicalSpace (realSpinBruhatKPCocycle r c).Extension :=
  TopologicalSpace.induced (realSpinBruhatEquiv r c) (realSpinKPTopology r c)

/-- The cochain equivalence is a homeomorphism for these topologies. -/
noncomputable def realSpinBruhatHomeomorph (c : ℤ) :
    letI := realSpinBruhatTopology r c
    letI := realSpinKPTopology r c
    (realSpinBruhatKPCocycle r c).Extension ≃ₜ (realSpinKPCocycle r c).Extension := by
  letI := realSpinBruhatTopology r c
  letI := realSpinKPTopology r c
  exact (realSpinBruhatEquiv r c).toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

@[simp]
theorem realSpinBruhatHomeomorph_apply (c : ℤ) (x : (realSpinBruhatKPCocycle r c).Extension) :
    realSpinBruhatHomeomorph r c x = realSpinBruhatEquiv r c x := by
  let : TopologicalSpace (realSpinBruhatKPCocycle r c).Extension := realSpinBruhatTopology r c
  let : TopologicalSpace (realSpinKPCocycle r c).Extension := realSpinKPTopology r c
  exact congrFun (Equiv.toHomeomorphOfIsInducing_apply _ _) x

theorem realSpinBruhat_isCoveringMap (c : ℤ) :
    @IsCoveringMap _ _ (realSpinBruhatTopology r c) _ (projection (realSpinBruhatKPCocycle r c)) := by
  let : TopologicalSpace (realSpinBruhatKPCocycle r c).Extension := realSpinBruhatTopology r c
  let : TopologicalSpace (realSpinKPCocycle r c).Extension := realSpinKPTopology r c
  have h := (realSpinKP_isCoveringMap r c).comp_homeomorph (realSpinBruhatHomeomorph r c)
  have hp : projection (realSpinKPCocycle r c) ∘ realSpinBruhatHomeomorph r c =
      projection (realSpinBruhatKPCocycle r c) := by
    funext x
    simp only [Function.comp_apply, NormalizedTwoCocycle.Extension.projection_apply,
      realSpinBruhatHomeomorph_apply, realSpinBruhatEquiv_right]
  rw [hp] at h
  exact h

/-- The explicit torus formula for the normalized real spin pullback. -/
theorem realSpinBruhatKPCocycle_diagonal (c : ℤ) (d d' : Fin r → ℝˣ) :
    realSpinBruhatKPCocycle r c (diagonalUnits d, diagonalUnits d') = torusPairing H c d d' :=
  powerBruhatKPCocycle_diagonal 2 hq two_ne_zero hc hk ρ H c (simpleCorootCoefficient r) hilbert_skew d d'

/-- The ordered mixed values on separated blocks in the real spin pullback. -/
theorem realSpinBruhatKPCocycle_separatedIntervals {s t : ℕ}
    (a b : ℕ) (ha : a + (s + 1) ≤ r) (hb : b + (t + 1) ≤ r) (hab : a + (s + 1) ≤ b)
    (c : ℤ) (g : GeneralLinear (s + 1) ℝ) (h : GeneralLinear (t + 1) ℝ) :
    let I := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
    let J := glCoordinateEmbedding (intervalCoordinateEmbedding b hb)
    realSpinBruhatKPCocycle r c (I g, J h) = crossDeterminantPairing (s + 1) (t + 1) H g h ^ (c + 1) ∧
    realSpinBruhatKPCocycle r c (J h, I g) = crossDeterminantPairing (t + 1) (s + 1) H h g ^ c :=
  powerBruhatKPCocycle_separatedIntervals a b ha hb hab 2 hq two_ne_zero hc hk ρ H c
    (realSpinBruhatKPCocycle_diagonal r c) g h

end Langlands.KazhdanPatterson
