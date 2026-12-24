import Langlands.Endoscopy.Weighted.FaceDiscriminant
import Langlands.Endoscopy.Weighted.UnitLocalHeights

/-! # Relative discriminants at a transverse root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
local notation "K" => SeparableClosure F
local notation "ordK" => LocalField.algebraicExtensionAddValuation F K

/-- Relative to the roots `S`, a single opposite pair has order one.
The order on the separable closure takes value one on a base uniformizer. -/
structure ToralPoint.Transverse (Z : ToralPoint D K) (S : Set D.I) (i : D.I) : Prop where
  outside : i ∉ S
  simple : ordK (Z (D.datum.root i)) = 1
  unit (j : D.I) : j ∉ S → j ≠ i → j ≠ D.datum.reflectionPerm i i →
    ordK (Z (D.datum.root j)) = 0

variable {F} {Z : ToralPoint D (SeparableClosure F)} {S : Set D.I} {i : D.I}

theorem ToralPoint.productOn_mul_compl {k : Type*} [Field k] (Z : ToralPoint D k) (R : Set D.I) :
    Z.productOn R * Z.productOn Rᶜ = Z.rootProduct := by
  classical
  let := Fintype.ofFinite D.I
  refine Eq.trans ?_ (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ R)
    (fun i => Z (D.datum.root i)))
  simp only [ToralPoint.productOn]
  apply congrArg₂ (· * ·)
  all_goals
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

private theorem ordK_prod_zero {I : Type*} (f : I → K) (s : Finset I)
    (hf : ∀ j ∈ s, ordK (f j) = 0) : ordK (∏ j ∈ s, f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, AddValuation.map_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, AddValuation.map_mul, hf j (Finset.mem_insert_self _ _),
      zero_add, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

theorem ToralPoint.productOn_compl_unit (Z : ToralPoint D K) (R : Set D.I)
    (hu : ∀ j ∉ R, ordK (Z (D.datum.root j)) = 0) : ordK (Z.productOn Rᶜ) = 0 := by
  let := Fintype.ofFinite (Rᶜ : Set D.I)
  exact ordK_prod_zero (fun j : (Rᶜ : Set D.I) => Z (D.datum.root j.val)) Finset.univ
    (fun j _ => hu j.val j.property)

variable {Γ : Type v} [Group Γ] {ρ : Γ →* D.datum.Aut}
namespace ToralPoint.Transverse
variable (ht : Transverse F Z S i) (d : InvariantCut.Direction ρ) (hs : S ⊆ d.zeros)

private theorem opposite_mem : D.datum.reflectionPerm i i ∈ d.zeros ↔ i ∈ d.zeros := by
  have hn : D.datum.root (D.datum.reflectionPerm i i) = -D.datum.root i :=
    D.datum.root_eq_neg_iff.mpr rfl
  change d.z _ = 0 ↔ d.z _ = 0
  rw [hn, map_neg, neg_eq_zero]

include ht hs in
theorem unit_of_mem (hi : i ∈ d.zeros) : ordK (Z.productOn d.zerosᶜ) = 0 := by
  apply Z.productOn_compl_unit
  exact fun j hj => ht.unit j (fun h => hj (hs h)) (fun h => hj (h.symm ▸ hi))
    (fun h => hj (h.symm ▸ (opposite_mem d).mpr hi))

include ht hs in
theorem order_of_notMem (hi : i ∉ d.zeros) :
    ordK (Z.productOn d.zerosᶜ) = ((2 : ℝ) : WithTop ℝ) := by
  classical
  let J := (d.zerosᶜ : Set D.I)
  let := Fintype.ofFinite J
  let a : J := ⟨i, hi⟩
  let b : J := ⟨D.datum.reflectionPerm i i, fun h => hi ((opposite_mem d).mp h)⟩
  let f (j : J) := Z (D.datum.root j.val)
  have hba : b ≠ a := by
    intro h
    have he : D.datum.reflectionPerm i i = i := congrArg Subtype.val h
    have hp := D.datum.pairing_reflectionPerm_self_left i i
    rw [he, D.datum.pairing_same] at hp
    norm_num at hp
  have hb : b ∈ (Finset.univ.erase a) := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩
  have ha' : ordK (f a) = 1 := ht.simple
  have hb' : ordK (f b) = 1 := by
    change ordK (Z (D.datum.root (D.datum.reflectionPerm i i))) = 1
    rw [show D.datum.root (D.datum.reflectionPerm i i) = -D.datum.root i from
      D.datum.root_eq_neg_iff.mpr rfl, map_neg, AddValuation.map_neg, ht.simple]
  have hu : ordK (∏ j ∈ (Finset.univ.erase a).erase b, f j) = 0 := by
    apply ordK_prod_zero
    intro j hj
    obtain ⟨hj', hj''⟩ := Finset.mem_erase.mp hj
    exact ht.unit j.val (fun h => j.property (hs h))
      (fun h => (Finset.mem_erase.mp hj'').1 (Subtype.ext h)) (fun h => hj' (Subtype.ext h))
  change ordK (∏ j, f j) = _
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a), ← Finset.mul_prod_erase _ f hb,
    AddValuation.map_mul, AddValuation.map_mul, ha', hb', hu, add_zero]
  norm_num

end ToralPoint.Transverse

private theorem sqrt_ratio {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℤ}
    (he : ordK (algebraMap F K y) =
      ordK (algebraMap F K x) + (((2 * n : ℤ) : ℝ) : WithTop ℝ)) :
    Real.sqrt (LocalField.residueNormalizedAbsoluteValue F x) /
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F y) =
        (LocalField.residueCardinality F : ℝ) ^ n := by
  have hq : 0 < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast zero_lt_one.trans (LocalField.residueCardinality_gt_one F)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, FML.ord F x = (a : WithTop ℤ) := ⟨_, FML.ord_of_ne_zero F hx⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, FML.ord F y = (b : WithTop ℤ) := ⟨_, FML.ord_of_ne_zero F hy⟩
  rw [LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ hb,
    LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ ha,
    ← WithTop.coe_add, WithTop.coe_inj, ← Int.cast_add, Int.cast_inj] at he
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ha,
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hb,
    ← Real.sqrt_div (by positivity), ← zpow_sub₀ hq.ne',
    show -a - -b = n * 2 by omega, zpow_mul, zpow_ofNat, Real.sqrt_sq (by positivity)]

namespace LocalLieFamily
attribute [local instance] affine_cell affine_cell_source finiteType_cell

variable [Finite Γ] {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (hz : toralOrbit S Z = b.val)

include hz in
/-- Half the order of the omitted root product is the exponent of the
inverse relative discriminant factor. -/
theorem face_ratio_of_order {n : ℤ}
    (ho : ordK (Z.productOn (C.direction ν).zerosᶜ) = (((2 * n : ℤ) : ℝ) : WithTop ℝ))
    (c : LeviClasses (U.y b)) :
    lieDiscriminantFactor F (U.facePoint h ν hs b c) /
      lieDiscriminantFactor F ((U.family.data b).point c) =
        (LocalField.residueCardinality F : ℝ) ^ n := by
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ _) b Z hz
  have hr := toralRegular_of_toralOrbit b hz
  have hx := A.face_discriminant h ν hs c
  have hy := A.discriminant hr c
  have hn := hr.rootProduct_ne_zero
  rw [← Z.productOn_mul_compl (C.direction ν).zeros] at hn
  apply sqrt_ratio
  · exact (map_ne_zero (algebraMap F K)).mp (hx.trans_ne (left_ne_zero_of_mul hn))
  · exact (map_ne_zero (algebraMap F K)).mp (hy.trans_ne hr.rootProduct_ne_zero)
  · rw [hx, hy, ← Z.productOn_mul_compl (C.direction ν).zeros, AddValuation.map_mul, ho]

include hz in
theorem face_ratio_of_unit_roots
    (hu : ∀ j ∉ (C.direction ν).zeros, ordK (Z (D.datum.root j)) = 0)
    (c : LeviClasses (U.y b)) :
    lieDiscriminantFactor F (U.facePoint h ν hs b c) /
      lieDiscriminantFactor F ((U.family.data b).point c) = 1 := by
  simpa using U.face_ratio_of_order h ν hs b hz (n := 0)
    (by simpa using Z.productOn_compl_unit _ hu) c

variable (ht : ToralPoint.Transverse F Z S i)
include hz ht

theorem faceUnitRatio_of_transverse (hi : i ∈ (C.direction ν).zeros) :
    U.FaceUnitRatio h ν hs b := by
  intro c
  have hr := U.face_ratio_of_order h ν hs b hz (n := 0)
    (by simpa using ht.unit_of_mem (C.direction ν) hs hi) c
  exact le_of_eq (by simpa using hr)

theorem face_ratio_of_transverse (hi : i ∉ (C.direction ν).zeros)
    (c : LeviClasses (U.y b)) :
    lieDiscriminantFactor F (U.facePoint h ν hs b c) /
      lieDiscriminantFactor F ((U.family.data b).point c) = (LocalField.residueCardinality F : ℝ) := by
  simpa using U.face_ratio_of_order h ν hs b hz (n := 1)
    (by simpa using ht.order_of_notMem (C.direction ν) hs hi) c

theorem chart_ratio_of_transverse (a : Fin (C.parabolics.n + 1)) (c : LeviClasses (U.y b)) :
    lieDiscriminantFactor F (U.facePoint h (C.chartVector a) (C.chart_zeros a).ge b c) /
      lieDiscriminantFactor F ((U.family.data b).point c) = (LocalField.residueCardinality F : ℝ) :=
  U.face_ratio_of_transverse h _ _ b hz ht (by rw [C.chart_zeros]; exact ht.outside) c

end LocalLieFamily
end Langlands.Endoscopy.Weighted
