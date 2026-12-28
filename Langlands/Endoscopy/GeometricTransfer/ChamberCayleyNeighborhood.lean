import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyRoot
import Langlands.Endoscopy.GeometricTransfer.ChamberCayleySectors

/-! # Sector neighborhoods of a simple wall ray -/

noncomputable section
open Set Filter Topology MeasureTheory
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Walls
attribute [local instance] finite
variable {W : Walls U} {v : U} {c d : Set W.I} {i : W.I}

/-- Off its vanishing forms, a sector closure determines strict signs. -/
theorem sign_of_closure (hc : v ∈ closure (W.sector c)) (hi : W.form i v ≠ 0) :
    0 < W.form i v ↔ i ∈ c := by
  constructor
  · intro h
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp hc _
      (isOpen_lt continuous_const (W.form i).continuous) h
    rw [← hx'.2]
    exact hx
  · intro h
    apply lt_of_le_of_ne _ (Ne.symm hi)
    refine closure_minimal (s := W.sector c) (t := {x | 0 ≤ W.form i x}) ?_
      (isClosed_le continuous_const (W.form i).continuous) hc
    intro x hx
    rw [← hx.2] at h
    exact le_of_lt (show 0 < W.form i x from h)

/-- At every positive multiple of a simple wall direction the other signs
are locally fixed. The remaining sign alone decides sector membership off the wall. -/
theorem sector_near (hv : v ∈ W.simple) (hi : W.form i v = 0)
    (hc : v ∈ closure (W.sector c)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ y in 𝓝 (t • v), W.form i y ≠ 0 → (0 < W.form i y ↔ i ∈ c) → y ∈ W.sector c := by
  have h : ∀ᶠ y in 𝓝 (t • v), ∀ j, j ≠ i →
      W.form j y ≠ 0 ∧ (0 < W.form j y ↔ j ∈ c) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hji => (hji hj).elim
    have hn := (hv.2 j i hj).resolve_right (not_not.mpr hi)
    have hs := sign_of_closure hc hn
    rcases lt_or_gt_of_ne hn with h | h
    · have he : W.form j (t • v) < 0 := by
        rw [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg ht h
      filter_upwards [((W.form j).continuous.tendsto _).eventually (gt_mem_nhds he)] with y hy _
      exact ⟨ne_of_lt hy, (iff_of_false (not_lt.mpr hy.le) (not_lt.mpr h.le)).trans hs⟩
    · have he : 0 < W.form j (t • v) := by
        rw [map_smul, smul_eq_mul]
        exact mul_pos ht h
      filter_upwards [((W.form j).continuous.tendsto _).eventually (lt_mem_nhds he)] with y hy _
      exact ⟨ne_of_gt hy, (iff_of_true hy h).trans hs⟩
  filter_upwards [h] with y hy hn hs
  have hall : ∀ j, W.form j y ≠ 0 ∧ (0 < W.form j y ↔ j ∈ c) := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨hn, hs⟩
    · exact hy j hj
  exact ⟨fun j => (hall j).1, Set.ext fun j => (hall j).2⟩

/-- Two different sectors meeting along a simple wall differ in its sign. -/
theorem opposite (hv : v ∈ W.simple) (hi : W.form i v = 0)
    (hc : v ∈ closure (W.sector c)) (hd : v ∈ closure (W.sector d)) (hne : c ≠ d) :
    (i ∈ c ∧ i ∉ d) ∨ (i ∈ d ∧ i ∉ c) := by
  by_contra h
  apply hne
  ext j
  rcases eq_or_ne j i with rfl | hj
  · tauto
  · have hn := (hv.2 j i hj).resolve_right (not_not.mpr hi)
    exact (sign_of_closure hc hn).symm.trans (sign_of_closure hd hn)

end Walls

namespace Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}

/-- A regular value identity on the inverse image of one fixed sector in
exponential coordinates at the base point. -/
def SectorValue (hR : R.IsConnectedRealPoints) (hH : R.IsThetaStableCartan H)
    (hP : R.IsCartanPositiveSystem H P) (x : R.rhoCover H P)
    (ν : Measure (Langlands.QuotientIntegration.LeftQuotient (R.cartanSubgroup H)))
    (φ : R.zeroGroup → ℂ) (M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U)
    (W : Walls U) (c : Set W.I) (a : ℂ) (f : U → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
    let y := x * R.rhoCoverExp hR hH hP z
    y ∈ R.rhoCoverRegularSet H P → M z ∈ W.sector c →
      R.invariantIntegral H P ν φ y = a * f (M z)

set_option maxHeartbeats 1000000

theorem regular_im_ne (hR : R.IsConnectedRealPoints) (hH : R.IsThetaStableCartan H)
    (hP : R.IsCartanPositiveSystem H P) {α : H →ₗ[ℝ] ℂ} (ha : R.IsImaginaryCartanRoot H α)
    {x : R.rhoCover H P} (hx : (R.cartanRootCharacter H α x.val.1 : ℂ) = 1)
    {z : R.cartanZeroLieAlgebra H}
    (hr : x * R.rhoCoverExp hR hH hP z ∈ R.rhoCoverRegularSet H P) :
    (α (R.cartanZeroToCartan H z)).im ≠ 0 := by
  intro he
  have hz : α (R.cartanZeroToCartan H z) = 0 := Complex.ext (ha.2 _) he
  have h : (R.cartanRootCharacter H α (x * R.rhoCoverExp hR hH hP z).val.1 : ℂ) = 1 := by
    rw [cartanRootCharacter_mul_rhoCoverExp hR hH hP ha.1, hx, hz, Complex.exp_zero, one_mul]
  rcases (hP.1 α).mp ha.1 with hp | hp
  · exact hr α hp h
  · apply hr (-α) hp
    rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hH),
      Units.val_inv_eq_inv_val, h, inv_one]

/-- A fixed sector identity gives the corresponding germ for each sufficiently
small positive point on a simple wall ray. -/
theorem SectorValue.near {hR : R.IsConnectedRealPoints} {hH : R.IsThetaStableCartan H}
    {hP : R.IsCartanPositiveSystem H P} {x : R.rhoCover H P}
    {ν : Measure (Langlands.QuotientIntegration.LeftQuotient (R.cartanSubgroup H))}
    {φ : R.zeroGroup → ℂ} {M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U}
    {W : Walls U} {c : Set W.I} {a : ℂ} {f : U → ℂ}
    (h : SectorValue hR hH hP x ν φ M W c a f)
    {X : R.cartanZeroLieAlgebra H} {v : U} (hX : M X = v)
    (hv : v ∈ W.simple) {i : W.I} (hi : W.form i v = 0) (hc : v ∈ closure (W.sector c)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
      let y := x * R.rhoCoverExp hR hH hP (t • X) * R.rhoCoverExp hR hH hP z
      y ∈ R.rhoCoverRegularSet H P → W.form i (M z) ≠ 0 → (0 < W.form i (M z) ↔ i ∈ c) →
        R.invariantIntegral H P ν φ y = a * f (t • v + M z) := by
  have ht : Tendsto (fun t : ℝ => t • X) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht0.smul (tendsto_const_nhds (x := X))
  unfold SectorValue at h
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h), self_mem_nhdsWithin] with t ht ht0
  have h1 : Tendsto (fun z => t • X + z) (𝓝 0) (𝓝 (t • X)) := by
    simpa using (tendsto_const_nhds (x := t • X)).add (tendsto_id (x := 𝓝 (0 : R.cartanZeroLieAlgebra H)))
  have h2 : Tendsto (fun z => M (t • X + z)) (𝓝 0) (𝓝 (t • v)) := by
    rw [← hX, ← map_smul]
    exact (M.continuous_of_finiteDimensional.tendsto _).comp h1
  filter_upwards [h1.eventually ht, h2.eventually (Walls.sector_near hv hi hc ht0)] with z hz hs
  dsimp only at hz ⊢
  rw [mul_rhoCoverExp_add hR hH hP, map_add, map_smul, hX] at hz
  rw [map_add, map_smul, hX] at hs
  rw [map_add, map_smul, hi, smul_zero, zero_add] at hs
  exact fun hr hn he => hz hr (hs hn he)

/-- Two regular sector identities at the original base point give the full
source comparison along the moving simple wall. -/
theorem RootRay.source (S : RootRay R H P) (L : Wall R H H' P P')
    (hα : L.α = S.α) (hs : L.s = S.path)
    {φ : R.zeroGroup → ℂ} {M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U}
    {W : Walls U} {c d : Set W.I} {a : ℂ} {f g : U → ℂ}
    {v : U} (hX : M S.X = v) (hv : v ∈ W.simple) {i : W.I}
    (hi : ∀ z, W.form i (M z) = (S.α (R.cartanZeroToCartan H z)).im)
    (hc : v ∈ closure (W.sector c)) (hd : v ∈ closure (W.sector d))
    (hic : i ∈ c) (hid : i ∉ d)
    (hf : SectorValue S.connected S.cartan S.pos S.x L.ν φ M W c a f)
    (hg : SectorValue S.connected S.cartan S.pos S.x L.ν φ M W d a g) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
      let p := L.s t * R.rhoCoverExp L.connected L.cartan L.pos z
      p ∈ R.rhoCoverRegularSet H P →
        R.invariantIntegral H P L.ν φ p = a * (if 0 < L.axis z then f else g) (t • v + M z) := by
  have h0 : W.form i v = 0 := by rw [← hX, hi, S.tangent, Complex.zero_im]
  rw [hs]
  filter_upwards [hf.near hX hv h0 hc, hg.near hX hv h0 hd] with t ht hu
  filter_upwards [ht, hu] with z hfz hgz
  dsimp only
  intro hr
  have he : W.form i (M z) = L.axis z := by
    change W.form i (M z) = (L.α (R.cartanZeroToCartan H z)).im
    rw [hα, hi]
  have hn : W.form i (M z) ≠ 0 := by
    rw [hi]
    exact regular_im_ne L.connected L.cartan L.pos S.imaginary.1 (S.root t) hr
  split_ifs with hp
  · exact hfz hr hn (iff_of_true (he.symm ▸ hp) hic)
  · exact hgz hr hn (iff_of_false (he.symm ▸ hp) hid)

end Cayley
end Langlands.Endoscopy.GeometricTransfer
