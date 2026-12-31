import Langlands.Endoscopy.Real.ProductRealRotationTracePlanes
import Langlands.Endoscopy.Real.ProductRealRotationTraceSupport

/-! # Neighborhoods in the determinant minus one coset -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
open EllipticPlanes EllipticCohomology TorusCocycle Filter
open EvenOrthogonal (Half full special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

variable {m : ℕ} {d : ℝˣ} {y : PairSigns m} {j : Chart d y} (J : ComplexChart j)

/-- Twisted rotations with parameters in `W`, up to special orthogonal conjugacy. -/
def twistedChartSaturation (J : ComplexChart j) (W : Set (CompactElliptic m)) :
    Set (NegativeCoset m d) := {x | ∃ g : special m d, ∃ v ∈ W,
      g.val * x.val * g.val⁻¹ = j.rotate v * J.realMirror}

private theorem continuous_reflection (m : ℕ) : Continuous (compactReflection m) := by
  apply continuous_pi
  rintro (_ | i)
  · exact (continuous_apply none).inv
  · exact continuous_apply (some i)

private theorem mirror_conj (u v : CompactElliptic m) :
    (j.rotate u * J.realMirror)⁻¹ * j.rotate v * (j.rotate u * J.realMirror) =
      j.rotate (compactReflection m v) := by
  have he : (j.rotate u)⁻¹ * j.rotate v * j.rotate u = j.rotate v := by
    rw [← map_inv,← map_mul,← map_mul,mul_right_comm,inv_mul_cancel,one_mul]
  rw [mul_inv_rev,show J.realMirror⁻¹ = J.realMirror from inv_eq_of_mul_eq_one_right J.realMirror_sq,
    ← mul_assoc _ (j.rotate u) J.realMirror,mul_assoc J.realMirror (j.rotate u)⁻¹,
    mul_assoc J.realMirror _ (j.rotate u),he,J.realMirror_rotate,mul_assoc,J.realMirror_sq,mul_one]

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {e : Chart d z}
  {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "H" => R.cartanSubgroup 𝔥
local notation "ι" => M.normOneInclusion

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] in
private theorem component_conditions (x b : NegativeCoset m d) :
    x.val ^ 2 ∈ Set.range M.normOneInclusion ∧
    ∀ g, b.val⁻¹ * (ι g * x.val * (ι g)⁻¹) ∈ Set.range M.normOneInclusion := by
  constructor
  · rw [M.mem_range_normOneInclusion,sq,map_mul,Units.val_mul,x.property]; norm_num
  intro g
  have hg := (M.mem_range_normOneInclusion (x := ι g)).mp ⟨g,rfl⟩
  rw [M.mem_range_normOneInclusion,map_mul,map_inv,map_mul,map_mul,map_inv]
  simp only [Units.val_mul,Units.val_inv_eq_inv_val,x.property,b.property,hg]
  norm_num

include hm hm' hind hP in
theorem twistedChartSaturation_mem_nhds (p : Half m ≃ Index s)
    (hj : ∀ t : H, ι t.val = j.rotate (F.toTorus hc ht t ∘ p))
    {u : CompactElliptic m} (hu : u ∈ squareSimpleCoordinates m)
    {b : NegativeCoset m d} (hb : b.val = j.rotate u * J.realMirror)
    {W : Set (CompactElliptic m)} (hW : W ∈ 𝓝 u) :
    twistedChartSaturation J W ∈ 𝓝 b := by
  let v (t : H) := F.toTorus hc ht t ∘ p
  let f (t : H) := u * compactReflection m (v t)
  have hv : Continuous v := continuous_pi fun i =>
    (continuous_apply (p i)).comp (F.continuous_toTorus hc ht)
  have hf : Continuous f := continuous_const.mul ((continuous_reflection m).comp hv)
  have h1 : f 1 = u := by
    have h : v 1 = 1 := by unfold v; rw [map_one]; rfl
    rw [show f 1 = u * compactReflection m (v 1) from rfl,h,map_one,mul_one]
  have hV : f ⁻¹' W ∈ 𝓝 (1 : H) := hf.continuousAt.preimage_mem_nhds (by rwa [h1])
  have hn' (t : H) : ∃ a : H, b.val⁻¹ * ι t.val * b.val = ι a.val := by
    obtain ⟨a,ha,_⟩ := M.exists_normOneInclusion_rotate hind p hj (compactReflection m (v t))
    refine ⟨a,?_⟩
    rw [hb,hj,mirror_conj,ha]
  obtain ⟨t,he,hr⟩ := M.exists_regular_twistedSquare hind p hj hP J hu
  rw [← hb] at he
  have h := eventually_mem_cartanCosetSaturation hc ht ι b.val
    (M.isEmbedding_normOneInclusion hm hm') hn' he hr hV
  have h' := (continuous_subtype_val.tendsto b).eventually h
  filter_upwards [h'] with x hx
  obtain ⟨g,a,ha,hga⟩ := hx (M.component_conditions x b).1 (M.component_conditions x b).2
  refine ⟨M.iso g,f a,ha,?_⟩
  change ι g * x.val * (ι g)⁻¹ = _
  rw [hga,hb,hj,mul_assoc,J.realMirror_rotate,← mul_assoc,← map_mul]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
