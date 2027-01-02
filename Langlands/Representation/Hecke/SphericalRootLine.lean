import Langlands.Geometry.Building.Admissible.SplitAdaptedFixedPoint
import Langlands.Geometry.Building.Admissible.SplitAdaptedRootScaling
import Langlands.Geometry.Building.Admissible.SplitAdaptedSpecialPoint
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.Geometry.Building.SimplyConnectedNormalizerAffineWeylAssembly

/-! # Split root lines with normalized valuation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.BruhatTits
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Hecke.SphericalTranslation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (B : ValuationBuildingData G) (hm : IsMaximalTorus B.i)

local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of F) 1

abbrev ord (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : AddValuation F (WithTop ℝ) :=
  IntegerValuation.additiveOrder (FML.normalizedMultiplicativeValuation F)

include hm in
theorem no_double {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
    (2 : ℕ) • a ∉ relativeRoots B.i :=
  (IntegerValuationBuildingData.ofLocal B).two_nsmul_not_mem_split_relativeRoots hm ha

private def scaledLine (z : Ga ⟶ G) (t : F) : Multiplicative F →* rationalPoints G where
  toFun r := splitRootLinePoint z (r.toAdd * t)
  map_one' := by
    rw [toAdd_one, zero_mul, splitRootLinePoint, ofAdd_zero, map_one, MonObj.one_comp]
  map_mul' r s := by
    rw [toAdd_mul, add_mul, splitRootLinePoint, splitRootLinePoint, splitRootLinePoint,
      ofAdd_add, map_mul, MonObj.mul_comp]

omit [IsAffineHom G.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
private theorem scaledLine_inj {z : Ga ⟶ G} (hz : Mono z.hom.hom) {t : F} (ht : t ≠ 0) :
    Function.Injective (scaledLine z t) := by
  intro r s h
  change gaRationalEquiv F (Multiplicative.ofAdd (r.toAdd * t)) ≫ z.hom.hom =
    gaRationalEquiv F (Multiplicative.ofAdd (s.toAdd * t)) ≫ z.hom.hom at h
  exact Multiplicative.toAdd.injective (mul_right_cancel₀ ht
    (Multiplicative.ofAdd.injective ((gaRationalEquiv F).injective ((cancel_mono _).mp h))))

include hm in
private theorem raw_line (a : relativeRoots B.i) (x : B.Apartment) :
    ∃ (z : Ga ⟶ G) (d : ℝ), Mono z.hom.hom ∧
      (∀ g, g ∈ B.rootGroup a ↔ ∃ r : F, splitRootLinePoint z r = g) ∧
      ∀ r : F, x.val a (splitRootLinePoint z r) = ord F r + (d : WithTop ℝ) := by
  let := B.isConnectedReductive.smooth
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have he (r : Fˣ) : ord F (r : F) = (localFieldOrder F r : WithTop ℝ) := by
    rw [ord, IntegerValuation.additiveOrder_unit, IntegerValuation.order_normalized]
  obtain ⟨z, hz, hz', hval⟩ := exists_rootParametrization_value_of_isSplitTorus G
    B.isConnectedReductive B.S hS B.i hm (ord F) (localFieldOrder F) he
    (IntegerValuation.additiveOrder_three_le_encard _
      (FML.normalizedMultiplicativeValuation_surjective F)) B.apartment a.property
  have hhigh := B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i hS
    (by simpa only [two_zsmul, two_nsmul] using no_double B hm a.property)
  have hrep := hz.represents_root B.isConnectedReductive hS hm a.property hhigh
  obtain ⟨d, hd⟩ := hval x.val x.mem
  refine ⟨z, d, hz', ?_, hd⟩
  intro g
  change g ∈ (RelativeRoot.subgroup B.i a).carrier (Over.mk (𝟙 _)) ↔ _
  rw [← hrep.2, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := (gaRationalEquiv F).surjective q
    exact ⟨r.toAdd, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨gaRationalEquiv F (Multiplicative.ofAdd r), rfl⟩

include hm in
theorem root_line (a : relativeRoots B.i) (x : B.Apartment) {p : rationalPoints G}
    (hp : p ∈ B.rootGroup a) (h0 : x.val a p = 0) :
    ∃ f : Multiplicative F →* rationalPoints G, Function.Injective f ∧
      f.range = B.rootGroup a ∧ ∀ r, x.val a (f r) = ord F r.toAdd := by
  obtain ⟨z, d, hz, hr, hd⟩ := raw_line B hm a x
  obtain ⟨t, rfl⟩ := (hr _).mp hp
  rw [hd] at h0
  have ht : t ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero, WithTop.top_add] at h0
    exact WithTop.top_ne_coe (a := (0 : ℝ)) h0
  refine ⟨scaledLine z t, scaledLine_inj hz ht, ?_, ?_⟩
  · ext g
    rw [hr]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r.toAdd * t, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨Multiplicative.ofAdd (r / t), ?_⟩
      change splitRootLinePoint z (r / t * t) = _
      rw [div_mul_cancel₀ _ ht]
  · intro r
    change x.val a (splitRootLinePoint z (r.toAdd * t)) = _
    rw [hd, AddValuation.map_mul, add_assoc, h0, add_zero]

theorem jump_iff (a : relativeRoots B.i) {ψ : B.Apartment →ᵃ[ℝ] ℝ}
    (ha : ψ.linear = rootForm B.i a) (x : B.Apartment) :
    B.apartment.affineRootGroupPlus a ψ ≠ B.apartment.affineRootGroup a ψ ↔
      ∃ p ∈ B.rootGroup a, x.val a p = (ψ x : WithTop ℝ) := by
  constructor
  · intro h
    have h' : ¬ B.apartment.affineRootGroup a ψ ≤ B.apartment.affineRootGroupPlus a ψ :=
      fun hle => h (le_antisymm (B.apartment.affineRootGroupPlus_le _ _) hle)
    obtain ⟨p, hp, hp'⟩ := Set.not_subset.mp h'
    obtain ⟨hp₁, hp₂⟩ := (B.apartment.mem_affineRootGroup_iff ha x).mp hp
    exact ⟨p, hp₁, le_antisymm (not_lt.mp fun hlt =>
      hp' ((B.apartment.mem_affineRootGroupPlus_iff ha x).mpr ⟨hp₁, hlt⟩)) hp₂⟩
  · rintro ⟨p, hp, he⟩ h
    have hu := (B.apartment.mem_affineRootGroup_iff ha x).mpr ⟨hp, he.ge⟩
    rw [← h] at hu
    exact he.not_gt ((B.apartment.mem_affineRootGroupPlus_iff ha x).mp hu).2

variable (F) in
def integers : Subgroup (Multiplicative F) where
  carrier := {r | 0 ≤ ord F r.toAdd}
  one_mem' := by change 0 ≤ ord F 0; rw [AddValuation.map_zero]; exact le_top
  mul_mem' := fun {r s} hr hs => (le_min hr hs).trans ((ord F).map_add _ _)
  inv_mem' := fun {r} hr => by change 0 ≤ ord F (-r.toAdd); rw [AddValuation.map_neg]; exact hr

variable (F) in
def ideal : Subgroup (Multiplicative F) where
  carrier := {r | 0 < ord F r.toAdd}
  one_mem' := by change 0 < ord F 0; rw [AddValuation.map_zero]; exact WithTop.coe_lt_top (0 : ℝ)
  mul_mem' := fun {r s} hr hs => (lt_min hr hs).trans_le ((ord F).map_add _ _)
  inv_mem' := fun {r} hr => by change 0 < ord F (-r.toAdd); rw [AddValuation.map_neg]; exact hr

variable (F) in
def residueIndex := (ideal F).relIndex (integers F)

include hm in
theorem jump_index (a : relativeRoots B.i) {ψ : B.Apartment →ᵃ[ℝ] ℝ}
    (ha : ψ.linear = rootForm B.i a)
    (hj : B.apartment.affineRootGroupPlus a ψ ≠ B.apartment.affineRootGroup a ψ) :
    (B.apartment.affineRootGroupPlus a ψ).relIndex (B.apartment.affineRootGroup a ψ) =
      residueIndex F := by
  obtain ⟨x, hx⟩ := AffineRootSystem.exists_apply_eq_zero
    (show ψ.linear ≠ 0 by
      have he : ψ ∈ B.apartment.affineRoots := by
        rw [B.apartment.affineRoots_eq_extendedAffineRoots_of_no_double (fun _ h => no_double B hm h)]
        exact ⟨a, ha, hj⟩
      exact B.linear_ne_zero_affineRoots_of_oppositePairs B.hasOppositeFactorPairs he)
  obtain ⟨p, hp, he⟩ := (jump_iff B _ ha x).mp hj
  rw [hx, WithTop.coe_zero] at he
  obtain ⟨f, hf, hr, hv⟩ := root_line B hm a x hp he
  have hu : B.apartment.affineRootGroup a ψ = (integers F).map f := by
    ext g
    rw [B.apartment.mem_affineRootGroup_iff ha x, hx, WithTop.coe_zero]
    change (g ∈ B.rootGroup a ∧ 0 ≤ x.val a g) ↔ _
    rw [← hr]
    constructor
    · rintro ⟨⟨r, rfl⟩, h⟩
      rw [hv] at h
      exact ⟨r, h, rfl⟩
    · rintro ⟨r, h, rfl⟩
      rw [hv]
      exact ⟨⟨r, rfl⟩, h⟩
  have hu' : B.apartment.affineRootGroupPlus a ψ = (ideal F).map f := by
    ext g
    rw [B.apartment.mem_affineRootGroupPlus_iff ha x, hx, WithTop.coe_zero]
    change (g ∈ B.rootGroup a ∧ 0 < x.val a g) ↔ _
    rw [← hr]
    constructor
    · rintro ⟨⟨r, rfl⟩, h⟩
      rw [hv] at h
      exact ⟨r, h, rfl⟩
    · rintro ⟨r, h, rfl⟩
      rw [hv]
      exact ⟨⟨r, rfl⟩, h⟩
  rw [hu, hu', Subgroup.relIndex_map_map_of_injective _ _ hf]
  rfl

end Langlands.Hecke.SphericalTranslation
