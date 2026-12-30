import Langlands.Endoscopy.Real.ProductRealRotationTraceCoset
import Langlands.Endoscopy.Real.RealEllipticComplexificationProof

/-! # Measurability of the regular elliptic chart locus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticCohomology EvenOrthogonal
open scoped _root_.Topology

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e f : Chart d s}

/-- Compact torus coordinates giving simple spectrum for the twisted element. -/
def simpleCoordinates (m : ℕ) : Set (CompactElliptic m) :=
  {u | Function.Injective (eigenvalues (includeCircle m u))}

theorem continuous_twisted_eigenvalue (i : Index m) :
    Continuous (fun u : CompactElliptic m => eigenvalues (includeCircle m u) i) := by
  rcases i with (_ | i) | (_ | i)
  · exact continuous_const
  · exact continuous_subtype_val.comp (continuous_apply (some i))
  · exact continuous_const
  · change Continuous (fun u : CompactElliptic m => (((u (some i))⁻¹ : Circle) : ℂ))
    exact continuous_subtype_val.comp (show Continuous (fun u : CompactElliptic m => (u (some i))⁻¹) from
      (continuous_apply (some i)).inv)

theorem isOpen_simpleCoordinates (m : ℕ) : IsOpen (simpleCoordinates m) := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  change Function.Injective (eigenvalues (includeCircle m u)) at hu
  change ∀ᶠ v in 𝓝 u, ∀ ⦃i j : Index m⦄, eigenvalues (includeCircle m v) i =
    eigenvalues (includeCircle m v) j → i = j
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · have h := isOpen_ne_fun (continuous_twisted_eigenvalue i) (continuous_twisted_eigenvalue j)
    filter_upwards [h.mem_nhds (show eigenvalues (includeCircle m u) i ≠
      eigenvalues (includeCircle m u) j from fun he => hij (hu he))] with v hv
    exact fun hv' => (hv hv').elim

/-- The part of the full orthogonal group realized in some chart of the prescribed signs. -/
def regularChartSet (d : ℝˣ) (s : PairSigns m) : Set (full m d) :=
  {δ | ∃ (e : Chart d s) (E : ComplexChart e) (u : CompactElliptic m),
    E.Realizes δ u ∧ u ∈ simpleCoordinates m}

theorem ComplexChart.transport_twisted_real (E : ComplexChart e) (F : ComplexChart f)
    (u : CompactElliptic m) :
    e.transport f rfl * (e.rotate u * E.realMirror) * (e.transport f rfl)⁻¹ =
      f.rotate u * F.realMirror := by
  rw [mul_inv_eq_iff_eq_mul]
  have ht : ExtendsReal (E.transition F) (e.transport f rfl) := E.transition_real F rfl
  have he : ExtendsReal (E.twisted (includeCircle m u)) (e.rotate u * E.realMirror) :=
    (E.realizes_iff_realMirror _ _).mpr rfl
  have hf : ExtendsReal (F.twisted (includeCircle m u)) (f.rotate u * F.realMirror) :=
    (F.realizes_iff_realMirror _ _).mpr rfl
  have h := ht.mul he
  rw [E.transition_twisted F] at h
  exact h.unique (hf.mul ht)

theorem regularChartSet_eq_range (E : ComplexChart e) :
    regularChartSet d s = Set.range (fun x : full m d × simpleCoordinates m =>
      x.1 * (e.rotate x.2.val * E.realMirror) * x.1⁻¹) := by
  ext δ
  constructor
  · rintro ⟨f,F,u,hδ,hu⟩
    refine ⟨(e.transport f rfl,⟨u,hu⟩),?_⟩
    exact (E.transport_twisted_real F u).trans ((F.realizes_iff_realMirror _ _).mp hδ).symm
  · rintro ⟨⟨g,u⟩,rfl⟩
    obtain ⟨F⟩ := realEllipticComplexification m d s (e.conjugate g)
    refine ⟨e.conjugate g,F,u.val,(F.realizes_iff_realMirror _ _).mpr ?_,u.property⟩
    simpa only [e.conjugate_transport] using E.transport_twisted_real F u.val

theorem isSigmaCompact_regularChartSet (d : ℝˣ) (s : PairSigns m) [SigmaCompactSpace (full m d)] :
    IsSigmaCompact (regularChartSet d s) := by
  by_cases he : Nonempty (Chart d s)
  · obtain ⟨e⟩ := he
    obtain ⟨E⟩ := realEllipticComplexification m d s e
    have : LocallyCompactSpace (simpleCoordinates m) := (isOpen_simpleCoordinates m).locallyCompactSpace
    rw [regularChartSet_eq_range E]
    apply isSigmaCompact_range
    exact (continuous_fst.mul ((e.continuous_rotate.comp
      (continuous_subtype_val.comp continuous_snd)).mul continuous_const)).mul continuous_fst.inv
  · have hz : regularChartSet d s = ∅ := Set.eq_empty_of_forall_notMem fun _ h => he ⟨h.choose⟩
    rw [hz]
    exact isSigmaCompact_empty

end EllipticPlanes

namespace ProductGlobalization.Cartan.Frame.RotationModel

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {d : ℝˣ} {e : Chart d z} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

/-- The locus on the slice admitting regular compact coordinates in some signed chart. -/
def regularLocus (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) : Set R.zeroGroup :=
  {g | ∃ t : PairSigns m, (M.negativeCoset E hm hm' g).val ∈ regularChartSet d t}

theorem measurableSet_regularLocus : MeasurableSet (M.regularLocus E hm hm') := by
  let H := (homeomorphProd (M.mirrorAction E)).symm.trans (M.mirrorHomeomorph E hm hm').toHomeomorph
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace G := R.locallyCompactSpace
  have : SecondCountableTopology G := R.secondCountableTopology
  have : T2Space (full m d) := H.t2Space
  have : SigmaCompactSpace (full m d) := by
    rw [← isSigmaCompact_univ_iff,← H.surjective.range_eq]
    exact isSigmaCompact_range H.continuous
  have h := isSigmaCompact_iUnion (regularChartSet (m := m) d) (fun t => isSigmaCompact_regularChartSet d t)
  obtain ⟨K,hK,hU⟩ := h
  let δ (g : R.zeroGroup) := (M.negativeCoset E hm hm' g).val
  have hδ : Continuous δ := continuous_subtype_val.comp (M.negativeCoset E hm hm').continuous
  have he : M.regularLocus E hm hm' = δ ⁻¹' (⋃ i, K i) := by
    rw [hU]
    ext g
    exact Set.mem_iUnion.symm
  rw [he,Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun i => ((hK i).isClosed.preimage hδ).measurableSet

end ProductGlobalization.Cartan.Frame.RotationModel
end Langlands.Endoscopy.Real
