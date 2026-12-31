import Langlands.Endoscopy.Real.ProductRealRotationTraceNeighborhood
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Positive measure of the nonvanishing locus of a regular trace row -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
open EllipticPlanes EllipticCohomology TorusCocycle Filter MeasureTheory
open EvenOrthogonal (Half full special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

variable {m : ℕ} {d : ℝˣ} {y t z : PairSigns m} {j : Chart d t} {e : Chart d z}
  {b : Half m → ℕ} {x : NegativeCoset m d}

theorem regularEntry_ne_of_mem_saturation (hb : b none = 0) (J : ComplexChart j)
    (hx : x ∈ twistedChartSaturation J (nonzeroCoordinates t b y)) :
    regularEntry b y x.val ≠ 0 := by
  obtain ⟨g,v,⟨hv,hv'⟩,he⟩ := hx
  rw [← regularEntry_conjugate hb y g.val,he]
  rw [regularEntry_eq hb y (a := (t,v)) ⟨⟨j,J,(J.realizes_iff_realMirror _ _).mpr rfl⟩,hv⟩]
  exact hv'

theorem signature_of_regularEntry_ne (e : Chart d z) {δ : full m d} (h : regularEntry b y δ ≠ 0) :
    positivePlanes y = positivePlanes z := by
  by_cases hδ : ∃ a, RegularCoordinates δ a
  · rw [regularEntry,ite_eq_left hδ] at h
    obtain ⟨⟨f,_,_⟩,_⟩ := selectedCoordinates_spec hδ
    have hz := ((realEllipticSignature m d).1 z).mp ⟨e⟩
    have hf := ((realEllipticSignature m d).1 (selectedCoordinates δ).1).mp ⟨f⟩
    have h' : y none = (selectedCoordinates δ).1 none ∧
        positivePlanes y = positivePlanes (selectedCoordinates δ).1 := by
      rw [← (realEllipticWeylSum m (selectedCoordinates δ).1).1 y]
      by_contra! hn
      exact h (by simp [twistedEntry,hn])
    exact h'.2.trans (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hf.trans hz.symm))
  · exact (h (by simp [regularEntry,hδ])).elim

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {hn : s.NO = 2 * (m + 1)} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

/-- Part of the norm-one slice in the regular elliptic locus where the specified row is nonzero. -/
def nonzeroSlice (b : Half m → ℕ) (y : PairSigns m) : Set R.zeroGroup :=
  {g | g ∈ M.regularLocus E hm hm' ∧ M.regularSlice E hm hm' b y g ≠ 0}

theorem mem_nonzeroSlice_iff {g : R.zeroGroup} : g ∈ M.nonzeroSlice E hm hm' b y ↔
    M.regularSlice E hm hm' b y g ≠ 0 := by
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply exists_regularCoordinates_iff.mp
  by_contra hn'
  exact h (by simp [regularSlice,regularEntry,hn'])

variable (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P) {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)

local notation "β" => stableWeight k - torusRho m

include hind hP ha hp in
theorem nonempty_interior_nonzeroSlice_iff :
    (interior (M.nonzeroSlice E hm hm' β y)).Nonempty ↔ positivePlanes y = positivePlanes z := by
  constructor
  · rintro ⟨g,hg⟩
    exact signature_of_regularEntry_ne e (M.mem_nonzeroSlice_iff E hm hm' |>.mp (interior_subset hg))
  intro hy
  obtain ⟨f,p,hf⟩ := M.exists_ordered_chart ⟨y,hy⟩
  obtain ⟨J⟩ := realEllipticComplexification m d y f
  obtain ⟨u,hu,hs⟩ := (dense_nonzeroCoordinates_square ha hp y y rfl rfl).nonempty
  let x : NegativeCoset m d := ⟨f.rotate u * J.realMirror, by
    rw [J.det_realizes ((J.realizes_iff_realMirror _ u).mpr rfl)]; rfl⟩
  have hx := M.twistedChartSaturation_mem_nhds J hm hm' hind hP p hf hs (b := x) rfl
    ((isOpen_nonzeroCoordinates _ _ _).mem_nhds hu)
  let D := M.negativeCoset E hm hm'
  refine ⟨D.symm x,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hD := D.continuous.continuousAt (x := D.symm x) |>.preimage_mem_nhds
    (show twistedChartSaturation J (nonzeroCoordinates y β y) ∈ 𝓝 (D (D.symm x)) by
      rwa [D.apply_symm_apply])
  exact Filter.mem_of_superset hD fun g hg => (M.mem_nonzeroSlice_iff E hm hm').mpr
    (regularEntry_ne_of_mem_saturation (b := β) (y := y) rfl J (x := D g) hg)

variable (μ : Measure R.zeroGroup) [μ.IsOpenPosMeasure]

include hind hP ha hp in
theorem measure_nonzeroSlice_pos_iff :
    0 < μ (M.nonzeroSlice E hm hm' β y) ↔ positivePlanes y = positivePlanes z := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := nonempty_of_measure_ne_zero h.ne'
    exact signature_of_regularEntry_ne e ((M.mem_nonzeroSlice_iff E hm hm').mp hg)
  exact fun h => Measure.measure_pos_of_nonempty_interior μ
    ((M.nonempty_interior_nonzeroSlice_iff E hm hm' hind hP ha hp).mpr h)

include hind hP ha hp in
theorem regularSlice_not_ae_zero_iff :
    (¬ M.regularSlice E hm hm' β y =ᵐ[μ.restrict (M.regularLocus E hm hm')] 0) ↔
      positivePlanes y = positivePlanes z := by
  rw [← M.measure_nonzeroSlice_pos_iff E hm hm' hind hP ha hp μ, pos_iff_ne_zero,
    Filter.EventuallyEq,ae_restrict_iff' (M.measurableSet_regularLocus E hm hm'),ae_iff]
  simp only [Pi.zero_apply,not_forall,exists_prop,nonzeroSlice]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame.RotationModel
