import Langlands.BaseChange.Unitary.SimilitudeLeviProductBorelLevel
import Langlands.Shimura.Unitary.KottwitzSplitChartMeasureNormalization

/-! # Volume-one Haar measures in similitude Levi product coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.GeneralLinear Langlands.Shimura

namespace Langlands.BaseChange.Unitary

section Product

variable {H A : Type*} {ι : Type*} [Fintype ι] {L : ι → Type*}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
  [∀ i, SecondCountableTopology (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]

/-- The product measure of the volume-one measures of the leading and last levels. -/
def productLevelHaar (K : ∀ i, CompactOpenLevel (L i)) (KA : CompactOpenLevel A) :
    Measure ((∀ i, L i) × A) :=
  (Measure.pi fun i => Measure.haarMeasure (levelPositiveCompacts (K i))).prod
    (Measure.haarMeasure (levelPositiveCompacts KA))

/-- If the level is a product in continuous group coordinates, its volume-one
Haar measure is the corresponding product of volume-one Haar measures. -/
theorem haarMeasure_eq_map_productLevelHaar
    (e : H ≃ₜ* (∀ i, L i) × A) (KH : CompactOpenLevel H)
    (K : ∀ i, CompactOpenLevel (L i)) (KA : CompactOpenLevel A)
    (he : ∀ h : H, h ∈ KH.subgroup ↔
      (∀ i, (e h).1 i ∈ (K i).subgroup) ∧ (e h).2 ∈ KA.subgroup) :
    Measure.haarMeasure (levelPositiveCompacts KH) =
      Measure.map e.symm (productLevelHaar K KA) := by
  let μ (i : ι) := Measure.haarMeasure (levelPositiveCompacts (K i))
  let ν := Measure.haarMeasure (levelPositiveCompacts KA)
  have : ∀ i, SigmaFinite (μ i) := fun _ => Measure.sigmaFinite_haarMeasure
  have : SigmaFinite ν := Measure.sigmaFinite_haarMeasure
  have : ∀ i, (μ i).IsHaarMeasure := fun _ => inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure
  have : ν.IsHaarMeasure := inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure
  have : BorelSpace (∀ i, L i) := Pi.borelSpace
  have : (productLevelHaar K KA).IsHaarMeasure := inferInstanceAs ((Measure.pi μ).prod ν).IsHaarMeasure
  apply KottwitzLocal.eq_map_symm_of_measure_eq_one e _ _ (KH.subgroup : Set H)
    KH.openSubgroup.isOpen.measurableSet Measure.haarMeasure_self
  have hpre : e.symm ⁻¹' (KH.subgroup : Set H) =
      (Set.univ.pi fun i => ((K i).subgroup : Set (L i))) ×ˢ (KA.subgroup : Set A) := by
    ext p
    show e.symm p ∈ KH.subgroup ↔ p ∈ _
    rw [he, e.apply_symm_apply, Set.mem_prod, Set.mem_univ_pi]
    rfl
  rw [hpre, productLevelHaar, Measure.prod_prod, Measure.pi_pi]
  have hK (i : ι) : μ i ((K i).subgroup : Set (L i)) = 1 := Measure.haarMeasure_self
  have hKA : ν (KA.subgroup : Set A) = 1 := Measure.haarMeasure_self
  change (∏ i, μ i ((K i).subgroup : Set (L i))) * ν (KA.subgroup : Set A) = 1
  simp only [hK, hKA, Finset.prod_const_one, mul_one]

end Product

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
  (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

local instance linearSecondCountable (k : ℕ) :
    SecondCountableTopology (GeneralLinear k C.M) := by
  let (w : C.unitary.W) : SecondCountableTopology (C.unitary.B w) :=
    LocalFieldTopology.secondCountableTopology (C.unitary.B w)
  let : SecondCountableTopology C.M :=
    inferInstanceAs (SecondCountableTopology (∀ w, C.unitary.B w))
  let R := Matrix (Fin k) (Fin k) C.M
  let : SecondCountableTopology R :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → C.M))
  let : SecondCountableTopology Rᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

local instance (k : ℕ) : SecondCountableTopology (upperUnipotent k C.M) := by
  let := linearSecondCountable C k
  exact TopologicalSpace.Subtype.secondCountableTopology _

local instance {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (J : Subgroup G) : SecondCountableTopology J :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance (k : ℕ) : MeasurableSpace (GeneralLinear k C.M) := borel _
local instance (k : ℕ) : BorelSpace (GeneralLinear k C.M) := ⟨rfl⟩

open private isClosed_T from Langlands.BaseChange.Unitary.SimilitudeSatake

local instance : LocallyCompactSpace C.T := (isClosed_T C).locallyCompactSpace

include hO in
/-- The normalized Levi Haar is the product of those of the leading factors
and the smaller similitude factor when the middle block is present. -/
theorem leviHaar_eq_map_productMiddle (i : MiddleBlock B) [NeZero (B.size i.val)] :
    C.leviHaar P = Measure.map (C.leviProductEquivMiddle B P hP hB i).symm
      (productLevelHaar (fun j => C.linearBlockLevel (B.size j.val))
        (C.antidiagonalRank (B.size i.val)).K) :=
  haarMeasure_eq_map_productLevelHaar _ (C.leviLevel P) _ _
    (fun g => C.mem_leviLevel_iff_product_middle B P hP hB O hO g i)

include hO in
/-- The normalized torus Haar is the product of the normalized diagonal Haar
measures and the smaller similitude torus Haar. -/
theorem torusHaar_eq_map_productMiddle (i : MiddleBlock B) [NeZero (B.size i.val)] :
    C.torusHaar = Measure.map (C.leviTorusEquivMiddle B P hP hB i).symm
      (productLevelHaar (fun j => C.diagonalBlockLevel (B.size j.val))
        (C.antidiagonalRank (B.size i.val)).torusLevel) :=
  haarMeasure_eq_map_productLevelHaar _ C.torusLevel _ _
    (C.mem_torusLevel_iff_productMiddle B P hP hB O hO i)

include hO in
/-- The normalized radical Haar is the product of the normalized upper
unitriangular measures and the smaller similitude radical Haar. -/
theorem leviBorelRadicalVolume_eq_map_productMiddle (i : MiddleBlock B) [NeZero (B.size i.val)] :
    C.leviBorelRadicalVolume P = Measure.map (C.leviRadicalEquivMiddle B P hP hB i).symm
      (productLevelHaar (fun j => C.upperUnipotentBlockLevel (B.size j.val))
        (C.antidiagonalRank (B.size i.val)).radicalLevel) :=
  haarMeasure_eq_map_productLevelHaar _ (C.leviBorelRadicalLevel P) _ _
    (C.mem_leviBorelRadicalLevel_iff_productMiddle B P hP hB O hO i)

section Multiplier

variable [SecondCountableTopology S] (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S))

local instance : MeasurableSpace Sˣ := borel _
local instance : BorelSpace Sˣ := ⟨rfl⟩

local instance : SecondCountableTopology Sˣ := by
  let : SecondCountableTopology Sᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

/-- The multiplier torus level, viewed as a level of the full subgroup of units. -/
def multiplierTorusLevel : CompactOpenLevel (⊤ : Subgroup Sˣ) :=
  levelOfClosedSubgroup (multiplierLevel O ho hc) _ (by simp)

/-- The multiplier radical level on the identity subgroup. -/
def multiplierRadicalLevel : CompactOpenLevel (⊥ : Subgroup Sˣ) :=
  levelOfClosedSubgroup (multiplierLevel O ho hc) _ (by simp)

include hO in
/-- With no middle block the last factor of Levi Haar is the normalized Haar on multiplier units. -/
theorem leviHaar_eq_map_productMultiplier (h : IsEmpty (MiddleBlock B)) :
    C.leviHaar P = Measure.map (C.leviProductEquivMultiplier B P hP hB h).symm
      (productLevelHaar (fun j => C.linearBlockLevel (B.size j.val))
        (multiplierLevel O ho hc)) :=
  haarMeasure_eq_map_productLevelHaar _ (C.leviLevel P) _ _
    (fun g => C.mem_leviLevel_iff_product_multiplier B P hP hB O hO g h)

include hO in
/-- With no middle block the last torus measure gives integral multiplier units volume one. -/
theorem torusHaar_eq_map_productMultiplier (h : IsEmpty (MiddleBlock B)) :
    C.torusHaar = Measure.map (C.leviTorusEquivMultiplier B P hP hB h).symm
      (productLevelHaar (fun j => C.diagonalBlockLevel (B.size j.val))
        (multiplierTorusLevel O ho hc)) :=
  haarMeasure_eq_map_productLevelHaar _ C.torusLevel _ _
    (C.mem_torusLevel_iff_productMultiplier B P hP hB O hO h)

include hO in
/-- With no middle block the last radical measure has mass one on the identity multiplier. -/
theorem leviBorelRadicalVolume_eq_map_productMultiplier (h : IsEmpty (MiddleBlock B)) :
    C.leviBorelRadicalVolume P =
      Measure.map (C.leviRadicalEquivMultiplier B P hP hB (NeZero.pos n) h).symm
        (productLevelHaar (fun j => C.upperUnipotentBlockLevel (B.size j.val))
          (multiplierRadicalLevel O ho hc)) := by
  refine haarMeasure_eq_map_productLevelHaar _ (C.leviBorelRadicalLevel P) _ _ fun u =>
    (C.mem_leviBorelRadicalLevel_iff_productMultiplier B P hP hB O hO h u).trans
      (and_iff_left ?_).symm
  let p := C.leviRadicalEquivMultiplier B P hP hB (NeZero.pos n) h u
  change (p.2 : Sˣ) ∈ O.toSubmonoid.units
  rw [Subgroup.mem_bot.mp p.2.property]
  exact one_mem _

end Multiplier

end SimilitudeModel

end Langlands.BaseChange.Unitary
