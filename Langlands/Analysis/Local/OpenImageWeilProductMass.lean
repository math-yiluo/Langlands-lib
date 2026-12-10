import Langlands.Analysis.Local.OpenImageKernelWeilData
import Langlands.Analysis.Local.QuotientFiberMass

/-! # Weil masses of sets over an open homomorphism -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory Set Topology
open scoped ENNReal Pointwise

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
  {f : G →* D} {Γ : Subgroup G}
  [MeasurableSpace f.range] [BorelSpace f.range]
  [MeasurableSpace f.rangeRestrict.ker] [BorelSpace f.rangeRestrict.ker]
  [MeasurableSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [BorelSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient f.rangeRestrict.ker)]
  [BorelSpace (LeftQuotient f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]
  {μG : Measure G} {μD : Measure D}

local notation "q" => MonoidHom.rangeRestrict f
local notation "K" => MonoidHom.ker q
local notation "π" => leftQuotientMap K

namespace OpenImageKernelWeilData

variable (w : OpenImageKernelWeilData f Γ μG μD)

/-- Every kernel fiber through a point of `A` has the prescribed mass. -/
def HasConstantFiberMass (A : Set G) (c : ℝ≥0∞) : Prop :=
  ∀ g ∈ A, w.kernelMeasure (rightCosetFiber K A g) = c

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [T2Space D] in
/-- In the Weil normalization, the mass of the quotient image of an open set
is its image mass in the target group. -/
theorem quotientMeasure_image_eq (hf : Continuous f) (hopen : IsOpenMap f)
    {A : Set G} (hA : IsOpen A) :
    w.quotientMeasure (π '' A) = μD (f '' A) := by
  let e := leftQuotientDescendHom q K le_rfl
  have hq : Continuous q := hf.subtype_mk _
  have he : Measurable e := (continuous_leftQuotientDescendHom q K le_rfl hq).measurable
  have hei : Injective e := by
    intro a b hab
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      change q a = q b at hab
      apply Quotient.sound
      change QuotientGroup.rightRel K a b
      rw [QuotientGroup.rightRel_apply, MonoidHom.mem_ker, map_mul, map_inv, hab,
        mul_inv_cancel]
  have hqA : IsOpen (q '' A) := (hopen.subtype_mk _) A hA
  have hAimage : e '' (π '' A) = q '' A := by
    rw [Set.image_image]
    rfl
  have hpre : e ⁻¹' (q '' A) = π '' A := by
    rw [← hAimage, hei.preimage_image]
  have hj := (isOpenEmbedding_rangeSubtype f hopen).measurableEmbedding
  calc
    _ = (w.quotientMeasure.map e) (q '' A) := by rw [Measure.map_apply he hqA.measurableSet, hpre]
    _ = _ := by
      rw [w.quotientMap_eq, hj.comap_apply, Set.image_image]
      rfl

variable [IsFiniteMeasureOnCompacts μG]

/-- An open set of constant kernel-fiber mass has mass equal to that constant
times the target Haar mass of its image. -/
theorem measure_eq_mul_of_constant_fiber_mass (hf : Continuous f) (hopen : IsOpenMap f)
    {A : Set G} (hA : IsOpen A) (c : ℝ≥0∞)
    (hc : w.HasConstantFiberMass A c) :
    μG A = c * μD (f '' A) := by
  let := w.kernelHaar
  let := w.kernelRightInvariant
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage (hf.subtype_mk _)
  rw [← w.quotientMeasure_image_eq hf hopen hA]
  exact w.quotientCompatible.measure_eq_mul_of_constant_fiber_mass hK hA.measurableSet
    ((leftQuotient_isOpenQuotientMap K).isOpenMap _ hA).measurableSet c hc

/-- An open product of a kernel set with an injective section has mass equal
to the kernel mass times the target mass of the section image. -/
theorem measure_mul_of_injOn (hf : Continuous f) (hopen : IsOpenMap f)
    {U : Set K} {C : Set G} (hU : U.Nonempty) (hC : InjOn f C)
    (hA : IsOpen ((Subtype.val '' U) * C)) :
    μG ((Subtype.val '' U) * C) = w.kernelMeasure U * μD (f '' C) := by
  let := w.kernelRightInvariant
  have hk (k : K) : f k.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp k.property)
  have himage : f '' ((Subtype.val '' U) * C) = f '' C := by
    ext d
    constructor
    · rintro ⟨_, hg, rfl⟩
      obtain ⟨_, ⟨k, _, rfl⟩, z, hz, rfl⟩ := Set.mem_mul.mp hg
      exact ⟨z, hz, by rw [map_mul, hk, one_mul]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hku⟩ := hU
      exact ⟨k.val * z, Set.mul_mem_mul ⟨k, hku, rfl⟩ hz, by rw [map_mul, hk, one_mul]⟩
  rw [← himage]
  apply w.measure_eq_mul_of_constant_fiber_mass hf hopen hA
  intro g hg
  obtain ⟨_, ⟨k, _, rfl⟩, z, hz, rfl⟩ := Set.mem_mul.mp hg
  have hfiber :
      rightCosetFiber K ((Subtype.val '' U) * C) (k.val * z) =
        (fun h : K => h * k) ⁻¹' U := by
    ext h
    change h.val * (k.val * z) ∈ (Subtype.val '' U) * C ↔ h * k ∈ U
    constructor
    · intro hm
      obtain ⟨_, ⟨j, hju, rfl⟩, y, hy, heq⟩ := Set.mem_mul.mp hm
      have hfy : f y = f z := by
        simpa only [map_mul, hk, one_mul] using congrArg f heq
      obtain rfl := hC hy hz hfy
      have hj : j = h * k := Subtype.ext (mul_right_cancel (heq.trans (mul_assoc _ _ _).symm))
      simpa only [← hj] using hju
    · intro hm
      exact Set.mem_mul.mpr ⟨(h * k).val, ⟨h * k, hm, rfl⟩, z, hz, mul_assoc _ _ _⟩
  rw [hfiber, measure_preimage_mul_right]

/-- The mass of an open subgroup factors into its kernel mass and its image
mass. -/
theorem measure_openSubgroup_eq_mul (hf : Continuous f) (hopen : IsOpenMap f)
    (J : OpenSubgroup G) :
    μG (J : Set G) = w.kernelMeasure (J.toSubgroup.subgroupOf K : Set K) *
      μD (f '' (J : Set G)) := by
  let := w.kernelHaar
  let := w.kernelRightInvariant
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage (hf.subtype_mk _)
  rw [← w.quotientMeasure_image_eq hf hopen J.isOpen]
  exact w.quotientCompatible.measure_openSubgroup_eq_mul hK J

end OpenImageKernelWeilData

end Langlands.QuotientIntegration
