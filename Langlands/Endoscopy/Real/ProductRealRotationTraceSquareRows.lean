import Langlands.Endoscopy.Real.ProductRealRotationTracePointwise

/-! # Independence of regular Weyl entries on the locus of simple squares -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology TorusCocycle Filter
open EllipticConnected (halfDim)

variable {m : ℕ} {z : PairSigns m} {k : Fin m → ℕ}
local notation "β" => stableWeight k - torusRho m

/-- On one chart the identity signed order detects the coefficient indexed by its signs. -/
theorem coefficient_eq_zero_of_sum_twistedEntry (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (t : RotationSigns z) (c : RotationSigns z → ℂ) {x : CompactElliptic m}
    (h : ∀ᶠ u in 𝓝 x, u ∈ simpleCoordinates m ∧
      ∑ y, c y * twistedEntry t.val β u y.val = 0) : c t = 0 := by
  let a (w : SignedOrder m) := ∑ y : RotationSigns z,
    if w.pullSigns t.val = y.val then c y * (twistedOrientation w)⁻¹ else 0
  have hsum : ∀ᶠ u in 𝓝 x, ∑ w, a w * twistedWave k w u = 0 := by
    filter_upwards [h] with u hu
    have he := congrArg (· * twistedDenominator u) hu.2
    simp only [Finset.sum_mul,mul_assoc,twistedEntry_mul_twistedDenominator ha hp hu.1,
      zero_mul] at he
    have hz : ∑ y, c y * twistedNumerator t.val k u y.val = 0 := by
      apply mul_left_cancel₀ (show (-1 : ℂ) ^ halfDim m ≠ 0 by simp)
      rw [Finset.mul_sum,mul_zero]
      simpa only [mul_left_comm] using he
    simp only [twistedNumerator,Finset.mul_sum] at hz
    rw [Finset.sum_comm] at hz
    simpa only [a,Finset.sum_mul,ite_mul,mul_ite,mul_zero,zero_mul,mul_assoc,
      twistedWave,MonoidHom.coe_mk,OneHom.coe_mk] using hz
  let w : SignedOrder m := (1,fun _ => false)
  have hw : w.pullSigns t.val = t.val := by funext i; cases i <;> rfl
  have he := eq_zero_of_eventually_sum_characters (twistedWave_injective ha hp) _ a hsum w
    (Finset.mem_univ _)
  have hr (y : RotationSigns z) : w.pullSigns t.val = y.val ↔ t = y := by
    rw [hw,Subtype.ext_iff]
  simpa [a,hr,twistedOrientation_ne w] using he

namespace Frame.RotationModel
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {hn : s.NO = 2 * (m + 1)} {d : ℝˣ} {e : Chart d z}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

/-- Restriction of each intrinsic regular Weyl entry to the locus of simple squares. -/
def squareEntry (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (k : Fin m → ℕ)
    (y : RotationSigns z) : M.squareLocus E hm hm' → ℂ :=
  fun g => M.regularSlice E hm hm' (stableWeight k - torusRho m) y.val g.val

set_option maxHeartbeats 600000 in
theorem linearIndependent_squareEntry (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    LinearIndependent ℂ (M.squareEntry E hm hm' k) := by
  refine Fintype.linearIndependent_iff.mpr fun c h t => ?_
  obtain ⟨j,_,_⟩ := M.exists_ordered_chart t
  obtain ⟨J⟩ := realEllipticComplexification m d t.val j
  obtain ⟨x,hx,hx'⟩ := ((dense_simpleCoordinates m).inter_of_isOpen_left
    (dense_squareSimpleCoordinates m) (isOpen_simpleCoordinates m)).nonempty
  apply coefficient_eq_zero_of_sum_twistedEntry ha hp t c (x := x)
  filter_upwards [(isOpen_simpleCoordinates m).mem_nhds hx,
    (isOpen_squareSimpleCoordinates m).mem_nhds hx'] with u hu hs
  let δ := M.negativeCoset E hm hm'
  let b : NegativeCoset m d := ⟨j.rotate u * J.realMirror,by
    rw [J.det_realizes ((J.realizes_iff_realMirror _ u).mpr rfl)]; rfl⟩
  have hg : RegularCoordinates (δ (δ.symm b)).val (t.val,u) := by
    rw [δ.apply_symm_apply]
    exact ⟨⟨j,J,(J.realizes_iff_realMirror _ _).mpr rfl⟩,hu⟩
  let g : M.squareLocus E hm hm' := ⟨δ.symm b,(t.val,u),hg,hs⟩
  have hb : (β) none = 0 := by change (0 : ℕ) - 0 = 0; rfl
  have he (y : RotationSigns z) : M.squareEntry E hm hm' k y g = twistedEntry t.val β u y.val :=
    regularEntry_eq hb y.val hg
  refine ⟨hu,?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,he] using congrFun h g

end Frame.RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
