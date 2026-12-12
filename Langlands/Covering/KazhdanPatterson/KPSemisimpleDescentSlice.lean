import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization

/-! # A lifted semisimple descent slice -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F A R : Type*} [Field F] [Ring R] [Algebra F R] [CommGroup A]
  (σ : CentralTwoCocycle Rˣ A) (s : σ.Extension)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra α

private def fixedUnitToCentralizer :
    Sˣ →* Subgroup.centralizer ({projection σ s} : Set Rˣ) :=
  (Units.map (S).val.toMonoidHom).codRestrict _ fun u => by
    let v := Units.map (S).val.toMonoidHom u
    let g := projection σ s
    have h : g * v * g⁻¹ = v := Units.ext (by exact u.val.property)
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using (congrArg (· * g) h).symm

/-- The commutator character on the units of the fixed algebra at the chosen lift. -/
def fixedUnitCommutatorCharacter : Sˣ →* A :=
  (σ.centralizerCommutatorCharacter (projection σ s)).comp (fixedUnitToCentralizer (F := F) σ s)

/-- Membership in the kernel of the fixed-unit character tests commutation of any lift. -/
theorem fixedUnitCommutatorCharacter_eq_one_iff (u : Sˣ) (a : σ.Extension)
    (ha : projection σ a = Units.map (S).val.toMonoidHom u) :
    fixedUnitCommutatorCharacter (F := F) σ s u = 1 ↔ Commute s a := by
  have haC : projection σ a ∈ Subgroup.centralizer ({projection σ s} : Set Rˣ) :=
    ha ▸ (fixedUnitToCentralizer (F := F) σ s u).property
  have h := centralizerCommutatorCharacter_eq_one_iff σ s a haC
  have heq : (⟨projection σ a, haC⟩ : Subgroup.centralizer ({projection σ s} : Set Rˣ)) =
      fixedUnitToCentralizer (F := F) σ s u := Subtype.ext ha
  rw [heq] at h
  exact h

section OpenKernel

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The fixed units that admit lifts centralizing `s` form an open subgroup. -/
theorem isOpen_fixedUnitCommutatorCharacter_ker (D : LocalSplitData (projection σ)) :
    IsOpen ((fixedUnitCommutatorCharacter (F := F) σ s).ker : Set Sˣ) := by
  have h : Continuous (Units.map (S).val.toMonoidHom) := Units.continuous_map continuous_subtype_val
  exact (isOpen_centralizerCommutatorCharacter_ker σ D s).preimage
    (h.subtype_mk fun u => (fixedUnitToCentralizer (F := F) σ s u).property)

end OpenKernel

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [NormedAlgebra F R]
  [CompleteSpace R] [FiniteDimensional F R]
  (σ : CentralTwoCocycle Rˣ A) (D : LocalSplitData (projection σ)) (s : σ.Extension)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α

/-- A lift of the slice `1 + Y` on a fixed-unit invariant, open part of the semisimple
conjugation domain. -/
structure CoverSemisimpleSlice where
  domain : Set S
  isOpen_domain : IsOpen domain
  zero_mem : (0 : S) ∈ domain
  subset_conjugationDomain : domain ⊆ U
  conj_mem_iff (u : Sˣ) (y : S) : conjugationHomeomorph u y ∈ domain ↔ y ∈ domain
  lift : domain → σ.Extension
  continuous_lift : @Continuous domain σ.Extension _ D.topology lift
  projects (y : domain) : (projection σ (lift y) : R) = 1 + y.val.val
  lift_zero : lift ⟨0, zero_mem⟩ = 1
  lift_conj (u : Sˣ) (a : σ.Extension)
      (ha : projection σ a = Units.map (S).val.toMonoidHom u) (y : domain) :
    lift ⟨conjugationHomeomorph u y.val, (conj_mem_iff u y.val).mpr y.property⟩ =
      a * lift y * a⁻¹

/-- The equivariant exponential chart lifts a portion of the linear semisimple slice. -/
theorem exists_coverSemisimpleSlice (E : CoverExponentialChart σ D)
    (hs : Module.End.IsSemisimple (α).toLinearMap) :
    Nonempty (CoverSemisimpleSlice (F := F) σ D s) := by
  let := D.topology
  obtain ⟨C, hC, hC0, hCconj, hCexp⟩ := invariantExponentialDomain F R
  let W := C ∩ E.domain
  have hWo : IsOpen W := hC.isOpen.inter E.isOpen_domain
  have hW0 : (0 : R) ∈ W := ⟨hC0, E.zero_mem⟩
  have hWconj (u : Rˣ) (x : R) : conjugationHomeomorph u x ∈ W ↔ x ∈ W := by
    simp only [W, mem_inter_iff, hCconj, E.conj_mem_iff]
  let L : W → σ.Extension := E.lift ∘ inclusion inter_subset_right
  let e (x : W) : R := (projection σ (L x) : R) - 1
  have he (x : W) : e x = NormedSpace.exp x.val - 1 := congrArg (· - 1) (E.projects _)
  have hEmb : IsOpenEmbedding e := by
    rw [funext he]
    exact hCexp.comp (IsOpenEmbedding.inclusion inter_subset_left
      (hWo.preimage continuous_subtype_val))
  have hL0 : L ⟨0, hW0⟩ = 1 := E.lift_zero
  have he0 : e ⟨0, hW0⟩ = 0 := by simp [e, hL0]
  let cw (u : Rˣ) (x : W) : W :=
    ⟨conjugationHomeomorph u x.val, (hWconj u x.val).mpr x.property⟩
  have hLconj (a : σ.Extension) (x : W) :
      L (cw (projection σ a) x) = a * L x * a⁻¹ :=
    E.lift_conj a (inclusion inter_subset_right x)
  have heConj (a : σ.Extension) (x : W) :
      e (cw (projection σ a) x) = conjugationHomeomorph (projection σ a) (e x) := by
    change (projection σ (L (cw (projection σ a) x)) : R) - 1 =
      conjugationHomeomorph (projection σ a) ((projection σ (L x) : R) - 1)
    rw [hLconj, map_mul, map_mul, map_inv, conjugationHomeomorph_apply]
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  let V : Set S := U ∩ (Subtype.val : S → R) ⁻¹' range e
  have hVo : IsOpen V := (isOpen_adjointConjugationDomain α).inter
    (hEmb.isOpen_range.preimage continuous_subtype_val)
  have hV0 : (0 : S) ∈ V := ⟨zero_mem_adjointConjugationDomain α hs, ⟨⟨0, hW0⟩, he0⟩⟩
  have hcoe (u : Sˣ) (y : S) :
      ((conjugationHomeomorph u y : S) : R) =
        conjugationHomeomorph (Units.map (S).val.toMonoidHom u) y.val := rfl
  have hVmem (u : Sˣ) (y : S) (hy : y ∈ V) :
      conjugationHomeomorph u y ∈ V := by
    refine ⟨adjointConjugationDomain_conjugation α u hy.1, ?_⟩
    obtain ⟨a, ha⟩ := projection_surjective σ (Units.map (S).val.toMonoidHom u)
    obtain ⟨x, hx⟩ := hy.2
    refine ⟨cw (projection σ a) x, ?_⟩
    rw [heConj, hx, ha, hcoe]
  have hVconj (u : Sˣ) (y : S) : conjugationHomeomorph u y ∈ V ↔ y ∈ V := by
    refine ⟨fun h => ?_, hVmem u y⟩
    have h' := hVmem u⁻¹ _ h
    rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h'
  let h := hEmb.isEmbedding.toHomeomorph
  let pick (y : V) : W := h.symm ⟨y.val.val, y.property.2⟩
  have hpick (y : V) : e (pick y) = y.val.val :=
    congrArg Subtype.val (h.apply_symm_apply ⟨y.val.val, y.property.2⟩)
  let l (y : V) : σ.Extension := L (pick y)
  have hl : Continuous l := E.isOpenEmbedding_lift.continuous.comp
    (continuous_subtype_val.subtype_mk _ |>.comp
      (h.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
  refine ⟨⟨V, hVo, hV0, inter_subset_left, hVconj, l, hl, ?_, ?_, ?_⟩⟩
  · intro y
    have h' := congrArg (1 + ·) (hpick y)
    simpa only [e, add_comm (1 : R), sub_add_cancel] using h'
  · have h' : pick ⟨0, hV0⟩ = ⟨0, hW0⟩ := hEmb.injective (by rw [hpick, he0]; rfl)
    exact (congrArg L h').trans hL0
  · intro u a ha y
    let z : V := ⟨conjugationHomeomorph u y.val, (hVconj u y.val).mpr y.property⟩
    have h' : pick z = cw (projection σ a) (pick y) := by
      apply hEmb.injective
      rw [hpick, heConj, hpick, ha]
      exact hcoe u y.val
    exact (congrArg L h').trans (hLconj a (pick y))

namespace CoverSemisimpleSlice

variable {σ D s} (B : CoverSemisimpleSlice (F := F) σ D s)

/-- The conjugation map with the lifted slice through `s`. -/
def conjugation (z : σ.Extension × B.domain) : σ.Extension :=
  z.1 * (s * B.lift z.2) * z.1⁻¹

omit [CharZero F] [CompleteSpace R] in
theorem continuous_conjugation :
    @Continuous (σ.Extension × B.domain) σ.Extension
      (@instTopologicalSpaceProd _ _ D.topology _) D.topology B.conjugation := by
  let := D.topology
  have := D.isTopologicalGroup
  exact (continuous_fst.mul (continuous_const.mul
    (B.continuous_lift.comp continuous_snd))).mul continuous_fst.inv

omit [CharZero F] [CompleteSpace R] in
/-- Projection intertwines the lifted slice and the ordinary semisimple descent map. -/
theorem projection_conjugation (z : σ.Extension × B.domain) :
    projection σ (B.conjugation z) =
      adjointConjugationOnUnits α
        (projection σ z.1, inclusion B.subset_conjugationDomain z.2) * projection σ s := by
  let g := projection σ s
  let y := inclusion B.subset_conjugationDomain z.2
  let t := adjointSliceUnit α y
  have hmap (u : Rˣ) : Units.map (α).toMonoidHom u = g * u * g⁻¹ := Units.ext rfl
  have hfix : g * t * g⁻¹ = t := (hmap t).symm.trans (adjointSliceUnit_fixed α y)
  have hc : g * t = t * g := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * g) hfix
  have he : projection σ (B.lift z.2) = t :=
    Units.ext ((B.projects z.2).trans (adjointSliceUnit_val α y).symm)
  rw [conjugation, map_mul, map_mul, map_mul, map_inv, he, adjointConjugationOnUnits, hmap]
  change projection σ z.1 * (g * t) * (projection σ z.1)⁻¹ =
    projection σ z.1 * t * (g * projection σ z.1 * g⁻¹)⁻¹ * g
  rw [hc]
  group

omit [CharZero F] [CompleteSpace R] in
/-- Conjugation of the slice by a fixed unit uses the inverse of any centralizing lift
on the right of the conjugating variable. -/
theorem conjugation_right (u : Sˣ) (a : σ.Extension)
    (ha : projection σ a = Units.map (S).val.toMonoidHom u)
    (hu : fixedUnitCommutatorCharacter (F := F) σ s u = 1) (z : σ.Extension × B.domain) :
    B.conjugation
        (z.1 * a⁻¹, ⟨conjugationHomeomorph u z.2.val, (B.conj_mem_iff u _).mpr z.2.property⟩) =
      B.conjugation z := by
  have hc := (fixedUnitCommutatorCharacter_eq_one_iff (F := F) σ s u a ha).mp hu
  change (z.1 * a⁻¹) * (s * B.lift _) * (z.1 * a⁻¹)⁻¹ = z.1 * (s * B.lift z.2) * z.1⁻¹
  rw [B.lift_conj u a ha]
  calc
    _ = z.1 * a⁻¹ * (s * a) * B.lift z.2 * z.1⁻¹ := by group
    _ = z.1 * a⁻¹ * (a * s) * B.lift z.2 * z.1⁻¹ := by rw [hc.eq]
    _ = _ := by group

end CoverSemisimpleSlice

end Langlands.KazhdanPatterson
