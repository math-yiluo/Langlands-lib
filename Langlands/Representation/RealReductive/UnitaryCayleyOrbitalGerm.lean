import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde
import Langlands.Representation.RealReductive.UnitaryRegularOrbital
import Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Cayley transport of unitary test functions at the identity -/

open Filter Function Langlands.Shimura Matrix Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

private theorem exists_contDiff_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ V ∧
      ∀ x ∈ K, b x = 1 := by
  classical
  choose r hr hball using fun x : K => Metric.mem_nhds_iff.mp (hV.mem_nhds (hKV x.property))
  let b (x : K) : ContDiffBump x.val :=
    ⟨r x / 4, r x / 2, div_pos (hr x) (by norm_num), by linarith [hr x]⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.val (b x).rIn)
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩)
  let C := ⋃ x ∈ s, Metric.closedBall x.val (b x).rOut
  have hC : IsCompact C := s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  let β (y : E) := 1 - ∏ x ∈ s, (1 - b x y)
  have hβ : ContDiff ℝ ∞ β := contDiff_const.sub
    (contDiff_prod fun x _ => contDiff_const.sub (b x).contDiff)
  have hsupport : tsupport β ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro y hy
    by_contra hn
    apply hy
    have hb (x : K) (hx : x ∈ s) : b x y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      rw [(b x).tsupport_eq]
      exact fun hy' => hn (mem_iUnion₂.mpr ⟨x, hx, hy'⟩)
    have hp : ∏ x ∈ s, (1 - b x y) = 1 :=
      Finset.prod_eq_one fun x hx => by rw [hb x hx, sub_zero]
    simp [β, hp]
  refine ⟨β, hβ, hC.of_isClosed_subset (isClosed_tsupport β) hsupport, hsupport.trans ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hy⟩ := mem_iUnion₂.mp hy
    exact hball x (Metric.closedBall_subset_ball (half_lt_self (hr x)) hy)
  · intro y hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hs hy)
    have hby := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hprod : ∏ i ∈ s, (1 - b i y) = 0 :=
      Finset.prod_eq_zero hx (by simp [hby])
    simp [β, hprod]

/-- Pull back a function by the Cayley transform, extending by zero outside
the domain where `1 - X` is invertible. -/
def unitaryCayleyPullback {R : Type*} [Ring R] [Algebra ℝ R] (F : R → ℂ) (X : R) : ℂ :=
  if IsUnit (1 - X) then F (cayleyTransform X) else 0

private theorem contDiff_hasCompactSupport_unitaryCayleyPullback {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {F : R → ℂ}
    (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F)
    (hKU : ∀ X ∈ tsupport F, IsUnit (X + 1)) :
    ContDiff ℝ ∞ (unitaryCayleyPullback F) ∧ HasCompactSupport (unitaryCayleyPullback F) := by
  let C := cayleyInverse '' tsupport F
  have hC : IsCompact C := hK.image_of_continuousOn fun Y hY =>
    (analyticAt_cayleyInverse (hKU Y hY)).continuousAt.continuousWithinAt
  have hS : support (unitaryCayleyPullback F) ⊆ C := by
    intro X hX
    by_cases h : IsUnit (1 - X)
    · have hFX : F (cayleyTransform X) ≠ 0 := by simpa [unitaryCayleyPullback, h] using hX
      exact ⟨cayleyTransform X, subset_tsupport _ hFX, cayleyInverse_cayleyTransform h⟩
    · exact False.elim (hX (by simp [unitaryCayleyPullback, h]))
  refine ⟨contDiff_iff_contDiffAt.mpr fun X => ?_,
    hC.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hS hC.isClosed)⟩
  by_cases hX : X ∈ C
  · obtain ⟨Y, hY, rfl⟩ := hX
    have hunit := (isUnit_one_sub_cayleyInverse (hKU Y hY)).1
    have hnear : ∀ᶠ X in 𝓝 (cayleyInverse Y), IsUnit (1 - X) :=
      (Units.isOpen.preimage (continuous_const.sub continuous_id)).mem_nhds hunit
    refine (hF.contDiffAt.comp _ (analyticAt_cayleyTransform hunit).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with X hXu
    simp [unitaryCayleyPullback, hXu]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hX] with X hX
    exact notMem_support.mp fun hx => hX (hS hx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

omit [Fintype ι] [DecidableEq ι] in
private theorem isUnit_unitaryCayleyShift {Y : A} (h : ∀ i, IsUnit (Y i + 1)) :
    IsUnit (Y + 1) := by
  let u (i : ι) := (h i).unit
  refine ⟨⟨Y + 1, fun i => (↑((u i)⁻¹) : Mat), ?_, ?_⟩, rfl⟩
  · funext i
    change (Y i + 1) * (↑((u i)⁻¹) : Mat) = 1
    rw [← (h i).unit_spec, Units.mul_inv]
  · funext i
    change (↑((u i)⁻¹) : Mat) * (Y i + 1) = 1
    rw [← (h i).unit_spec, Units.inv_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem det_conjugate_add_one (u : Aˣ) (Y : A) (i : ι) :
    (((↑u⁻¹ : A) * Y * ↑u) i + 1).det = (Y i + 1).det := by
  let v : Matˣ := Units.map (Pi.evalRingHom (fun _ : ι => Mat) i) u
  change ((↑v⁻¹ : Mat) * Y i * (v : Mat) + 1).det = _
  have he : (↑v⁻¹ : Mat) * Y i * (v : Mat) + 1 =
      (↑v⁻¹ : Mat) * (Y i + 1) * (v : Mat) := by
    rw [mul_add, add_mul, mul_one, Units.inv_mul]
  rw [he, Matrix.det_mul, Matrix.det_mul]
  calc
    (↑v⁻¹ : Mat).det * (Y i + 1).det * (↑v : Mat).det =
        (Y i + 1).det * ((↑v : Mat).det * (↑v⁻¹ : Mat).det) := by ring
    _ = _ := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one]

private theorem cayleyInverse_conjugate {R : Type*} [Ring R] [Algebra ℝ R] (u : Rˣ) (X : R) :
    cayleyInverse ((↑u⁻¹ : R) * X * ↑u) = (↑u⁻¹ : R) * cayleyInverse X * ↑u := by
  let e : R ≃ₐ[ℝ] R := MulSemiringAction.toAlgEquiv ℝ R (ConjAct.toConjAct u⁻¹)
  change cayleyInverse (e X) = e (cayleyInverse X)
  simp [cayleyInverse, map_ringInverse]

private theorem conjugate_eq_iff_commute {R : Type*} [Ring R] (u : Rˣ) (Y : R) :
    (↑u⁻¹ : R) * Y * ↑u = Y ↔ Commute (u : R) Y := by
  constructor
  · intro h
    have he := congrArg (fun X => (u : R) * X) h
    change (u : R) * Y = Y * (u : R)
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using he.symm
  · intro h
    rw [mul_assoc, ← h.eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- The Cayley inverse of the diagonal torus point, in matrix coordinates. -/
def unitaryCayleyParameter (θ : Angles) : A := cayleyInverse (angleMatrices ι n θ)

omit [Fintype ι] [DecidableEq ι] in
theorem unitaryCayleyParameter_skew {θ : Angles} (hθ : IsUnit (angleMatrices ι n θ + 1)) :
    productUnitaryInvolution ι n p (unitaryCayleyParameter θ) = -unitaryCayleyParameter θ := by
  let σ := productUnitaryInvolution ι n p
  let u := angleUnit ι n θ
  have hu : u.val * σ u.val = 1 :=
    (AlgebraInvolution.mem_unitary_iff σ u).mp (angleUnit_mem ι n p θ)
  have hs : σ u.val = (u⁻¹ : Aˣ).val := by
    calc
      σ u.val = (u⁻¹ : Aˣ).val * (u.val * σ u.val) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hu, mul_one]
  have hu' : σ u.val * u.val = 1 := by rw [hs, Units.inv_mul]
  exact involution_cayleyInverse σ hu hu' hθ

omit [DecidableEq ι] in
/-- Cayley inversion preserves the stabilizer of the diagonal torus point. -/
theorem mem_pointCentralizer_iff_commute_unitaryCayleyParameter {θ : Angles}
    (hθ : IsUnit (angleMatrices ι n θ + 1)) (g : G) :
    g ∈ pointCentralizer ι n p (torusPoint ι n p θ) ↔
      Commute (unitaryMatrices ι n p g) (unitaryCayleyParameter θ) := by
  let u := g.val
  let Y := angleMatrices ι n θ
  let e : A ≃ₐ[ℝ] A := MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct u⁻¹)
  have he : IsUnit ((↑u⁻¹ : A) * Y * ↑u + 1) := by
    change IsUnit (e Y + 1)
    simpa only [map_add, map_one] using hθ.map e
  have hcomm : Commute g (torusPoint ι n p θ) ↔ Commute (u : A) Y :=
    ⟨fun h => congrArg (unitaryMatrices ι n p) h.eq,
      fun h => isClosedEmbedding_unitaryMatrices.injective h.eq⟩
  change g ∈ Langlands.TraceFormula.twistedCentralizer (MonoidHom.id _) (torusPoint ι n p θ) ↔
    Commute (u : A) (cayleyInverse Y)
  rw [Langlands.TraceFormula.twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  change Commute g (torusPoint ι n p θ) ↔ _
  rw [hcomm, ← conjugate_eq_iff_commute, ← conjugate_eq_iff_commute, ← cayleyInverse_conjugate]
  refine ⟨congrArg cayleyInverse, fun h => ?_⟩
  rw [← cayleyTransform_cayleyInverse he, h, cayleyTransform_cayleyInverse hθ]

omit [DecidableEq ι] in
/-- A fixed compactly supported smooth matrix test realizes the conjugation
pullback of a group test at all torus angles sufficiently close to zero. -/
theorem exists_unitaryCayleyOrbitalTest {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : A → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ F 0 = f 1 ∧
      ∀ᶠ θ in 𝓝 (0 : Angles), IsUnit (angleMatrices ι n θ + 1) ∧ ∀ g : G,
        F (unitaryMatrices ι n p g⁻¹ * unitaryCayleyParameter θ * unitaryMatrices ι n p g) =
          f (g⁻¹ * torusPoint ι n p θ * g) := by
  obtain ⟨hfs, φ, hφ, hfφ⟩ := hf
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let m := unitaryMatrices ι n p
  let φA (Y : A) := φ fun i k l => Y i k l
  let coord : A →L[ℝ] (ι → Fin n → Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y i k l => Y i k l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hφA : ContDiff ℝ ∞ φA := hφ.comp coord.contDiff
  have hdet : Continuous (Matrix.det : Mat → ℂ) := by
    rw [show (Matrix.det : Mat → ℂ) = _ from funext Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.smul
      (continuous_finsetProd _ fun i _ => continuous_id.matrix_elem (σ i) i)
  let r := ‖((1 : Mat) + 1).det‖ / 2
  have hr₀ : 0 < ‖((1 : Mat) + 1).det‖ :=
    norm_pos_iff.mpr (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_one (R := Mat))))
  have hr : 0 < r := half_pos hr₀
  let D : Set A := ⋂ i : ι, {Y | r ≤ ‖(Y i + 1).det‖}
  have hD : IsClosed D := isClosed_iInter fun i => isClosed_le continuous_const
    (hdet.comp ((continuous_apply i).add continuous_const)).norm
  let C := (m '' tsupport f) ∩ D
  have hC : IsCompact C := (hfs.image isClosedEmbedding_unitaryMatrices.continuous).inter_right hD
  let V : Set A := ⋂ i : ι, {Y | 0 < ‖(Y i + 1).det‖}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (hdet.comp ((continuous_apply i).add continuous_const)).norm
  have hDV : D ⊆ V := by
    intro Y hY
    exact mem_iInter.mpr fun i => hr.trans_le (mem_iInter.mp hY i)
  have hVU {Y : A} (hY : Y ∈ V) : IsUnit (Y + 1) := by
    apply isUnit_unitaryCayleyShift
    intro i
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (mem_iInter.mp hY i)))
  obtain ⟨b, hb, hbK, hbV, hbC⟩ := exists_contDiff_cutoff hC hV (inter_subset_right.trans hDV)
  let ψ (Y : A) := b Y • φA Y
  have hψ := hb.smul hφA
  have hψV : ∀ X ∈ tsupport ψ, IsUnit (X + 1) := fun _ hX =>
    hVU (hbV (tsupport_smul_subset_left _ _ hX))
  let F := unitaryCayleyPullback ψ
  have hF := contDiff_hasCompactSupport_unitaryCayleyPullback hψ hbK.smul_right hψV
  have hnear : ∀ᶠ θ in 𝓝 (0 : Angles), angleMatrices ι n θ ∈ D := by
    simp only [D, Set.mem_iInter, Set.mem_ofPred_eq, eventually_all]
    intro i
    have hdiag : Continuous (fun θ : Angles => angleMatrices ι n θ i) := by
      exact (continuous_pi fun k =>
        contDiff_circlePoint.continuous.comp (continuous_apply (i, k))).matrix_diagonal
    have hcont : Continuous (fun θ : Angles => ‖(angleMatrices ι n θ i + 1).det‖) :=
      (hdet.comp (hdiag.add continuous_const)).norm
    have hlt : r < ‖(angleMatrices ι n (0 : Angles) i + 1).det‖ := by
      rw [angleMatrices_zero]
      exact half_lt_self hr₀
    exact (continuousAt_const.eventually_lt hcont.continuousAt hlt).mono fun _ ht => ht.le
  have hiden : ∀ᶠ θ in 𝓝 (0 : Angles), IsUnit (angleMatrices ι n θ + 1) ∧ ∀ g : G,
      F (m g⁻¹ * unitaryCayleyParameter θ * m g) = f (g⁻¹ * torusPoint ι n p θ * g) := by
    filter_upwards [hnear] with θ hθ
    refine ⟨hVU (hDV hθ), fun g => ?_⟩
    let z := g⁻¹ * torusPoint ι n p θ * g
    have hz : m z = (↑(g.val⁻¹) : A) * angleMatrices ι n θ * ↑g.val := rfl
    have hzD : m z ∈ D := by
      apply mem_iInter.mpr
      intro i
      change r ≤ ‖(m z i + 1).det‖
      rw [hz, det_conjugate_add_one]
      exact mem_iInter.mp hθ i
    have hzu : IsUnit (m z + 1) := hVU (hDV hzD)
    change F ((↑(g.val⁻¹) : A) * cayleyInverse (angleMatrices ι n θ) * ↑g.val) = f z
    rw [← cayleyInverse_conjugate, ← hz]
    change (if IsUnit (1 - cayleyInverse (m z)) then ψ (cayleyTransform (cayleyInverse (m z)))
      else 0) = f z
    rw [ite_eq_left (isUnit_one_sub_cayleyInverse hzu).1, cayleyTransform_cayleyInverse hzu]
    change b (m z) • φA (m z) = f z
    rw [← show f z = φA (m z) from hfφ z]
    by_cases hfz : f z = 0
    · simp [hfz]
    · rw [hbC _ ⟨mem_image_of_mem _ (subset_tsupport _ hfz), hzD⟩, one_smul]
  refine ⟨F, hF.1, hF.2, ?_, hiden⟩
  have hT : torusPoint ι n p 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact angleMatrices_zero ι n
  have h0 : unitaryCayleyParameter (0 : Angles) = (0 : A) := by
    unfold unitaryCayleyParameter
    rw [angleMatrices_zero, ← show cayleyTransform (0 : A) = 1 by simp [cayleyTransform],
      cayleyInverse_cayleyTransform (by simp)]
  simpa [hT, h0] using hiden.self_of_nhds.2 (1 : G)

end

end Langlands.RealReductive
