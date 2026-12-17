import Langlands.Covering.KazhdanPatterson.KPUnipotentDualTests
import Langlands.Covering.KazhdanPatterson.KPJointLevelSubgroupProof
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.PlaceSetRestriction

/-! Removing the spherical factors outside a finite set from smooth cover tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology Global BaseChange Covering.CentralCover
open NormalizedTwoCocycle.Extension (inl sectionMap inl_mul_sectionMap)
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction
open private open_outside from Langlands.Covering.KazhdanPatterson.KPJointLevelSubgroupProof

namespace RestrictedProductCocycleData
variable {I : Type} {G : I → Type} [∀ i, Group (G i)] {J : ∀ i, Subgroup (G i)}
  {A : Type} [CommGroup A] (D : RestrictedProductCocycleData J A)

/-- The outside anti-genuine unit, with the unnormalized value one on the lifted level. -/
def outsideUnit (ε : FaithfulCoefficientCharacter A) (S : Set I)
    (x : D.RestrictedLocalCovers) : ℂ :=
  if ∀ i ∉ S, (x i).right ∈ J i then
    ↑((ε.val (D.coverMap (D.restrictIn Sᶜ x)).left)⁻¹ : ℂˣ) else 0

private theorem section_mem_away (S : Set I) (x : D.RestrictedLocalCovers)
    (h : ∀ i ∉ S, (x i).right ∈ J i) :
    sectionMap D.cocycle (D.coverMap (D.restrictIn Sᶜ x)).right ∈ D.liftedLevelAway S := by
  let y := D.restrictIn Sᶜ x
  let t (i : I) := sectionMap (D.localCocycle i) (y i).right
  have ht (i : I) : t i ∈ D.liftedLevel i := by
    refine (D.mem_liftedLevel_iff i _).mpr ⟨rfl, ?_⟩
    change (D.restrictIn Sᶜ x i).right ∈ J i
    by_cases hi : i ∈ S
    · rw [D.restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hi)]
      exact (J i).one_mem
    · rw [D.restrictIn_apply_of_mem x hi]
      exact h i hi
  let z : D.RestrictedLocalCovers := ⟨t, Eventually.of_forall ht⟩
  refine D.mem_liftedLevelAway_iff.mpr ⟨z, ht, ?_, ?_⟩
  · intro i hi
    change sectionMap (D.localCocycle i) (D.restrictIn Sᶜ x i).right = 1
    rw [D.restrictIn_apply_of_notMem x (Set.notMem_compl_iff.mpr hi)]
    rfl
  · refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    change (∏ᶠ _ : I, (1 : A)) = 1
    simp

/-- A right level together with a support condition gives the factorization on every
family of lifts, including families with nontrivial outside central coordinates. -/
theorem factor_outsideUnit (ε : FaithfulCoefficientCharacter A) (S : Set I)
    {f : D.cocycle.Extension → ℂ} (ha : kpTraceAntiGenuine (inl D.cocycle) ε f)
    (hl : IsRightInvariantUnder (D.liftedLevelAway S) f)
    (hs : ∀ g, f g ≠ 0 → ∀ i ∉ S, g.right i ∈ J i) (x : D.RestrictedLocalCovers) :
    f (D.coverMap x) = D.outsideUnit ε S x * f (D.coverMap (D.restrictIn S x)) := by
  unfold outsideUnit
  split_ifs with h
  · let a := D.coverMap (D.restrictIn S x)
    let b := D.coverMap (D.restrictIn Sᶜ x)
    have he : D.coverMap x = inl D.cocycle b.left * a * sectionMap D.cocycle b.right := by
      have hc := Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center b.left) a
      rw [← hc, mul_assoc, inl_mul_sectionMap]
      exact (D.coverMap_restrictIn_mul_restrictIn_compl S x).symm
    rw [he, hl _ (D.section_mem_away S x h), ha]
  · rw [zero_mul]
    exact Classical.byContradiction fun hn => h (hs _ hn)

variable [Nonempty I] [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- Compact sets in the adelic quotient are integral off a uniform finite set. -/
theorem eventually_integral_compact
    (ho : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))
    {R : Set D.cocycle.Extension} (hR : letI := D.adelicTopology; IsCompact R) :
    ∀ᶠ S : Finset I in atTop, ∀ g ∈ R, ∀ i ∉ S, g.right i ∈ J i := by
  let := D.adelicTopology
  let p (S : Finset I) (i : I) := i ∉ S ∧ IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension)
  let W (S : Finset I) : Set D.RestrictedLocalCovers := {x | ∀ i, p S i → x i ∈ D.liftedLevel i}
  let V (S : Finset I) := D.coverMap '' W S
  have hv (S) : IsOpen (V S) := (D.coverMap_isOpenQuotientMap ho).isOpenMap _
    (open_outside (fun i => (D.liftedLevel i : Set (D.localCocycle i).Extension)) (p S)
      fun _ hi => hi.2)
  have hm : Monotone V := by
    intro S T hST
    exact Set.image_mono fun _ hx i hi => hx i ⟨fun h => hi.1 (hST h), hi.2⟩
  have hc : R ⊆ ⋃ S, V S := by
    intro g _
    obtain ⟨x, rfl⟩ := D.coverMap_surjective g
    have hx := eventually_cofinite.mp x.eventually
    exact Set.mem_iUnion.mpr ⟨hx.toFinset, x,
      fun i hi => Classical.byContradiction fun h => hi.1 (hx.mem_toFinset.mpr h), rfl⟩
  obtain ⟨S, hS⟩ := hR.elim_directed_cover V hv hc hm.directed_le
  have hbad := eventually_cofinite.mp ho
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop hbad.toFinset] with T hST hb
  intro g hg i hi
  obtain ⟨x, hx, rfl⟩ := hm hST (hS hg)
  exact ((D.mem_liftedLevel_iff i _).mp (hx i ⟨hi,
    Classical.byContradiction fun h => hi (hb (hbad.mem_toFinset.mpr h))⟩)).2

end RestrictedProductCocycleData

namespace KPTraceCoverData
open GeneralLinearGroupPoints
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
local notation "E" => C.datum.cocycle.Extension
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "V" => KTheory.NumberFieldPlace K

/-- A finite level on the KP cover contains every sufficiently far outside level. -/
theorem eventually_liftedLevelAway_le (L : Subgroup E) :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsFiniteLevelSubgroup π L →
      ∀ᶠ S : Finset V in atTop, C.datum.liftedLevelAway (S : Set V) ≤ L := by
  let := C.topology
  let := C.datum.adelicTopology
  rintro ⟨-, U, hu, h⟩
  obtain ⟨T, ht⟩ := C.datum.exists_finset_coverMap_mem_of_mem_nhds_one hu
  filter_upwards [eventually_ge_atTop T] with S hs
  intro g hg
  obtain ⟨x, hx, he, rfl⟩ := C.datum.mem_liftedLevelAway_iff.mp hg
  apply h _ (ht x hx (fun i hi => he i (hs hi)))
  rw [← (infiniteHomeomorph K r).injective.eq_iff, map_one, infiniteHomeomorph_infinite]
  change AdelicGL.infinite K r (adelicEquiv K r ((adelicEquiv K r).symm _)) = 1
  rw [MulEquiv.apply_symm_apply]
  exact C.datum.infinite_kpNumberFieldAdelicProjection_coverMap hx

/-- A single finite set works for every anti-genuine test in the fixed bounds.
Enlarging the finite set preserves the factorization. -/
theorem eventually_factor_outsideUnit (R : Set E) (L : Subgroup E) :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsCompact R → IsFiniteLevelSubgroup π L →
    ∀ᶠ S : Finset V in atTop, ∀ f, kpTraceAntiGenuine κ C.ε f → IsBoundedCoverTest π R L f →
      ∀ x, f (C.datum.coverMap x) = C.datum.outsideUnit C.ε (S : Set V) x *
        f (C.datum.coverMap (C.datum.restrictIn (S : Set V) x)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  intro hR hL
  filter_upwards [C.datum.eventually_integral_compact C.levels hR,
    C.eventually_liftedLevelAway_le L hL] with S hs hl
  intro f ha ht
  exact C.datum.factor_outsideUnit C.ε S ha (fun y hy => ht.right y (hl hy))
    (fun g hg => hs g (ht.support (subset_tsupport f hg)))

end KPTraceCoverData
end Langlands.KazhdanPatterson
