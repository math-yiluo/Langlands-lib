import Langlands.Covering.KazhdanPatterson.KPLeviBlockEquiv
import Langlands.Covering.GenuineUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPLocalFiniteCellLevel
import Langlands.GroupTheory.RestrictedProductLocalCharts

/-! # Continuity of KP block inclusions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Filter Set GeneralLinear KTheory NumberField Covering.GenuineAutomorphic WeilHilbertSymbol
open scoped _root_.Topology RestrictedProduct
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

/-- A locally homeomorphic homomorphism transports power neighborhoods from
the base to the covering group. -/
theorem PowerMapOpenAtOne.of_localHomeomorph {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    {p : G →* H} (hp : IsLocalHomeomorph p) {n : ℕ} (h : PowerMapOpenAtOne H n) :
    PowerMapOpenAtOne G n := by
  apply le_antisymm
  · exact show Tendsto (fun x : G => x ^ n) (𝓝 1) (𝓝 1) by
      simpa using (continuous_pow n).tendsto (1 : G)
  intro S hS
  obtain ⟨V,hV,h1,hi⟩ := hp.isLocallyInjective (1 : G)
  let W := (fun x : G => x ^ n) ⁻¹' (S ∩ V)
  have hW : W ∈ 𝓝 (1 : G) := by
    refine inter_mem (show (fun x : G => x ^ n) ⁻¹' S ∈ 𝓝 (1 : G) from hS) ?_
    exact (continuous_pow n).continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds h1)
  have hpW : p '' W ∈ 𝓝 (1 : H) := map_one p ▸ hp.isOpenMap.image_mem_nhds hW
  have hpS : (fun y : H => y ^ n) '' (p '' W) ∈ 𝓝 (1 : H) := by
    rw [← show Filter.map (fun y : H => y ^ n) (𝓝 1) = 𝓝 1 from h]
    exact image_mem_map hpW
  have ht : Tendsto p (𝓝 (1 : G)) (𝓝 1) := by simpa using hp.continuous.tendsto (1 : G)
  apply mem_of_superset (inter_mem (hV.mem_nhds h1) (ht hpS))
  rintro y ⟨hy,z,⟨x,hx,rfl⟩,he⟩
  have hxy := hi hx.2 hy ((map_pow p x n).trans he)
  exact hxy ▸ hx.1

open scoped Filter

/-- For homomorphisms from a subgroup it suffices that each coordinate is
continuous and that almost all level conditions are preserved on that subgroup. -/
theorem continuous_restrictedHom_of_levels {ι : Type*} {G H : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, IsTopologicalGroup (H i)]
    (A : ∀ i, Subgroup (G i)) (B : ∀ i, Subgroup (H i))
    (ha : ∀ᶠ i in cofinite, IsOpen (A i : Set (G i)))
    (hb : ∀ᶠ i in cofinite, IsOpen (B i : Set (H i)))
    (P : Subgroup (Πʳ i, [G i, A i])) (f : P →* Πʳ i, [H i, B i])
    (hc : ∀ i, Continuous (fun x : P => f x i))
    (hl : ∀ᶠ i in cofinite, ∀ x : P, x.val i ∈ A i → f x i ∈ B i) :
    Continuous f := by
  classical
  let := RestrictedProduct.isTopologicalGroup_of_eventually_open A ha
  let := RestrictedProduct.isTopologicalGroup_of_eventually_open B hb
  apply continuous_of_continuousAt_one f
  let T := {i | IsOpen (A i : Set (G i)) ∧ ∀ x : P, x.val i ∈ A i → f x i ∈ B i}
  have hT : T ∈ cofinite := ha.and hl
  let W (i : ι) : Set (G i) := if i ∈ T then A i else univ
  have hW (i : ι) : IsOpen (W i) := by
    unfold W
    split
    · exact ‹i ∈ T›.1
    · exact isOpen_univ
  have hA (i : ι) : (A i : Set (G i)) ⊆ W i := by
    unfold W
    split
    · exact Subset.rfl
    · exact subset_univ _
  let U : Set P := Subtype.val ⁻¹' RestrictedProduct.coordinateBox (A := fun i => A i) W
  have hU : IsOpen U := (RestrictedProduct.isOpen_coordinateBox W hW
    (Eventually.of_forall hA)).preimage continuous_subtype_val
  have h1 : (1 : P) ∈ U := fun i => hA i (one_mem _)
  suffices ContinuousOn f U from this.continuousAt (hU.mem_nhds h1)
  let g : U → Πʳ i, [H i, B i]_[𝓟 T] := fun x => ⟨fun i => f x.val i, by
    refine eventually_principal.mpr fun i hi => hi.2 x.val ?_
    have hx : x.val.val i ∈ W i := x.property i
    rwa [show W i = A i from ite_eq_left hi] at hx⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi fun i => (hc i).comp continuous_subtype_val)
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((RestrictedProduct.continuous_inclusion (le_principal_iff.mpr hT)).comp hg)

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => NumberFieldPlace K
local notation "S" X:arg w:arg => (KPTraceCoverData.datum X).localCocycle w

theorem powerMapOpenAtOne_placeGL (v : V) :
    PowerMapOpenAtOne (GeneralLinear r (placeCompletion K v)) n := by
  have hn := place_degree_ne_zero (n := n) v
  cases v with
  | inl p =>
    let : NontriviallyNormedField (placeCompletion K (.inl p)) :=
      (NontriviallyNormedField.ofNormNeOne (exists_norm_ne_one_adicAbvCompletion p) :
        NontriviallyNormedField (NumberField.HeightOneSpectrum.adicAbv K p).Completion)
    have : CompleteSpace (placeCompletion K (.inl p)) :=
      inferInstanceAs (CompleteSpace (NumberField.HeightOneSpectrum.adicAbv K p).Completion)
    exact powerMapOpenAtOne_generalLinear r n hn
  | inr w =>
    let : NontriviallyNormedField (placeCompletion K (.inr w)) :=
      ({ (inferInstance : NormedField w.Completion) with
        non_trivial := by
          refine ⟨2, ?_⟩
          have h := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            (map_zero (InfinitePlace.Completion.extensionEmbedding w)) (2 : w.Completion)
          rw [← h]
          norm_num only [map_ofNat, Complex.norm_ofNat] } : NontriviallyNormedField w.Completion)
    have : CompleteSpace (placeCompletion K (.inr w)) :=
      inferInstanceAs (CompleteSpace w.Completion)
    exact powerMapOpenAtOne_generalLinear r n hn

/-- At each place small powers fill a neighborhood in the place cover. -/
theorem powerMapOpenAtOne_place (v : V) : letI := C.topology v
    PowerMapOpenAtOne (C.datum.localCocycle v).Extension n := by
  let := C.topology v
  let := C.group v
  apply PowerMapOpenAtOne.of_localHomeomorph (C.proj v)
  exact powerMapOpenAtOne_placeGL v

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

theorem continuous_placeBlockInclusion (v : V) (i : Fin B.length) :
    letI := C.topology v
    letI := (X i).topology v
    Continuous (C.placeBlockInclusion v B X hr i) := by
  let := C.topology v
  let := (X i).topology v
  let := C.group v
  let := (X i).group v
  have hb : Continuous (ambientBlock (F := placeCompletion K v) B i) :=
    (B.leviEmbeddingContinuous (placeCompletion K v)).continuous.comp
      (continuous_mulSingle (A := fun j => GeneralLinear (B.size j) (placeCompletion K v)) i)
  exact continuous_lift_of_isLocalHomeomorph (C.proj v) ((X i).powerMapOpenAtOne_place v)
    (S C v).ker_projection_le_center ((S C v).ker_projection_pow n coefficient_pow)
    ((ambientBlock B i).comp (projection (S (X i) v))) (hb.comp ((X i).proj v).continuous)
    _ (C.placeBlockInclusion_right v B X hr i)


theorem continuous_restrictedBlockInclusion (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    Continuous (C.restrictedBlockInclusion B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := (X i).group
  refine continuous_restrictedHom_of_levels (X i).datum.liftedLevel C.datum.liftedLevel
    (X i).levels C.levels (X i).powerFamilies (C.restrictedBlockInclusion B X hr i) ?_ ?_
  · intro v
    exact (C.continuous_placeBlockInclusion B X hr v i).comp
      ((RestrictedProduct.continuous_eval v).comp continuous_subtype_val)
  · filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n] with v hv x hx
    cases v with
    | inl p => exact C.placeBlockInclusion_tame p B X hr hv i _ hx (x.property (.inl p))
    | inr w => exact False.elim hv

theorem powerCoverMap_isOpenQuotientMap :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsOpenQuotientMap C.powerCoverMap := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  exact (C.datum.coverMap_isOpenQuotientMap C.levels).restrictPreimage (C.adelicPower : Set _)

theorem continuous_adelicBlockInclusion (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    Continuous (C.adelicBlockInclusion B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  apply (X i).powerCoverMap_isOpenQuotientMap.continuous_comp_iff.mp
  exact ((C.datum.coverMap_isOpenQuotientMap C.levels).continuous.comp
    (C.continuous_restrictedBlockInclusion B X hr i)).congr fun x =>
      (C.adelicBlockInclusion_powerCoverMap B X hr i x).symm

/-- The continuous inclusion of the lower-rank adelic cover with local power
determinants into the ambient cover. -/
def continuousAdelicBlockInclusion (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    ContinuousMonoidHom (X i).adelicPower C.datum.cocycle.Extension :=
  letI := C.topology
  letI := (X i).topology
  letI := C.datum.adelicTopology
  letI := (X i).datum.adelicTopology
  { C.adelicBlockInclusion B X hr i with
    continuous_toFun := C.continuous_adelicBlockInclusion B X hr i }

end KPTraceCoverData
end Langlands.KazhdanPatterson
