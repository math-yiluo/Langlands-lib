import Langlands.Endoscopy.Real.ProductRealRotationTracePerturbation
import Langlands.Endoscopy.Real.ProductRealRotationTraceOperator
import Langlands.Endoscopy.Real.ProductRealRotationTraceCentralizers
import Langlands.Endoscopy.Real.ProductRealRotationTraceNeighborhood

/-! # Neighborhoods of all simple twisted rotations -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
open EllipticPlanes EllipticCohomology TorusCocycle Filter
open EvenOrthogonal (Half full special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

variable {m : ℕ} {d : ℝˣ} {y : PairSigns m} {j : Chart d y} (J : ComplexChart j)

private theorem mirror_ordinary (w : EvenOrthogonal.Space m ℝ) (i : Fin m) :
    j.coord (J.realMirror.val w) (some i) = j.coord w (some i) := by
  have h := J.realizes_realMirror
  rw [ComplexChart.Realizes,map_one,ComplexChart.twisted,map_one,one_mul] at h
  have he : ExtendsReal J.mirror J.realMirror := h
  have hh := congrFun (J.mirror_apply (realVector w)) (some i)
  rw [he w,J.real] at hh
  change _ = J.coord (realVector w) (some i) at hh
  rw [J.real] at hh
  exact congrArg Prod.fst hh

theorem orthogonalPerturbation_twisted {u v : CompactElliptic m} {c : ℝ}
    (h : AdmitsShift (j.rotate u * J.realMirror) c) (hv : IsRotationPerturbation u c v) :
    orthogonalPerturbation (j.rotate u * J.realMirror) c = j.rotate v := by
  apply orthogonalPerturbation_eq h
  intro w
  apply j.coord.injective
  funext i
  rw [mul_inv_rev,show J.realMirror⁻¹ = J.realMirror from inv_eq_of_mul_eq_one_right J.realMirror_sq,
    ← map_inv,J.realMirror_rotate,j.rotate_apply,map_add,map_add,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  change (v i : ℂ) * (j.coord ((j.rotate (compactReflection m u⁻¹)).val (J.realMirror.val w)) i + _) =
    j.coord ((j.rotate u).val (J.realMirror.val w)) i + _
  rw [j.rotate_apply,j.rotate_apply]
  cases i with
  | none =>
    rw [show compactReflection m u⁻¹ none = u none from inv_inv _,hv.1,Circle.coe_one,one_mul]
  | some i =>
    rw [mirror_ordinary J,show compactReflection m u⁻¹ (some i) = (u (some i))⁻¹ from rfl,
      Circle.coe_inv_eq_conj,← add_mul,← mul_assoc,hv.2,add_mul]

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

/-- A shift whose operator belongs to the image of the regular Cartan. -/
def IsRegularShift (M : F.RotationModel hc ht hn e) (x : full m d) (c : ℝ) : Prop :=
  AdmitsShift x c ∧ ∃ t : H, orthogonalPerturbation x c = M.normOneInclusion t.val ∧
    R.IsRegular (t.val : G)

include hind hP in
theorem eventually_isRegularShift (p : Half m ≃ Index s)
    (hj : ∀ t : H, ι t.val = j.rotate (F.toTorus hc ht t ∘ p))
    {u : CompactElliptic m} (hu : u ∈ simpleCoordinates m) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, M.IsRegularShift (j.rotate u * J.realMirror) c := by
  filter_upwards [(eventually_admitsShift (j.rotate u * J.realMirror)).filter_mono nhdsWithin_le_nhds,
    eventually_regular_rotationPerturbation hn p.symm hu] with c h hv
  obtain ⟨v,hv,hr⟩ := hv
  obtain ⟨t,he,ht'⟩ := M.exists_normOneInclusion_rotate hind p hj v
  refine ⟨h,t,(orthogonalPerturbation_twisted J h hv).trans he.symm,
    (F.regular_iff_denominator hc ht hP t).mpr ?_⟩
  rwa [← F.coords_toTorus hc ht,ht']

open private continuous_reflection mirror_conj component_conditions from
  Langlands.Endoscopy.Real.ProductRealRotationTraceNeighborhood

include hm hm' hind hP in
theorem twistedChartSaturation_mem_nhds_simple (p : Half m ≃ Index s)
    (hj : ∀ t : H, ι t.val = j.rotate (F.toTorus hc ht t ∘ p))
    {u : CompactElliptic m} (hu : u ∈ simpleCoordinates m)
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
  obtain ⟨c,hc',t,he,hr⟩ := (M.eventually_isRegularShift J hind hP p hj hu).exists
  rw [← hb] at hc' he
  have hx := continuous_subtype_val.tendsto b
  have hy : Tendsto (fun x : NegativeCoset m d => orthogonalPerturbation x.val c) (𝓝 b)
      (𝓝 (ι t.val)) := by
    rw [← he]
    exact (continuousAt_orthogonalPerturbation hc').tendsto.comp hx
  have hs : orthogonalPerturbation b.val c ∈ special m d := he.symm ▸ (M.iso t.val).property
  have h := eventually_mem_saturation_of_commuting_limit hc ht ι b.val
    (M.isEmbedding_normOneInclusion hm hm') hn' hr hV hx hy
    ((hx.eventually hc'.eventually).mono fun _ h => commute_orthogonalPerturbation h)
    ((hx.eventually (eventually_special_orthogonalPerturbation hc' hs)).mono fun x h =>
      ⟨M.iso.symm ⟨_,h⟩,congrArg Subtype.val (M.iso.apply_symm_apply _)⟩)
    (Eventually.of_forall fun x => (component_conditions M x b).2)
  filter_upwards [h] with x hx'
  obtain ⟨g,a,ha,hga⟩ := hx'
  refine ⟨M.iso g,f a,ha,?_⟩
  change ι g * x.val * (ι g)⁻¹ = _
  rw [hga,hb,hj,mul_assoc,J.realMirror_rotate,← mul_assoc,← map_mul]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
