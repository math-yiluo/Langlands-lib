import Langlands.Ngo.Hitchin.DiscSheetEvaluation
import Langlands.Ngo.Local.TameLeadingProof

/-! # The orders of a point parameter on the generic sheets -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open Local Scheme.IdealSheafData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

/-- If the closed point misses the mark, the inverse image ideal is the unit ideal. -/
lemma branchIdeal_top {S : Scheme.{u}} {y : S} (hy : IsClosed {y})
    {R : Type u} [CommRing R] [IsLocalRing R] {f : Spec (.of R) ⟶ S}
    (h : f (IsLocalRing.closedPoint R) ≠ y) : branchIdeal y hy f = ⊤ := by
  have he : (vanishingIdeal (X := S) ⟨{y}, hy⟩).comap f = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    ext z
    change f z ∈ ((vanishingIdeal (X := S) ⟨{y}, hy⟩).support : Set S) ↔ False
    rw [coe_support_vanishingIdeal]
    exact iff_false_intro fun hz => h (((IsLocalRing.specializes_closedPoint z).map
      f.continuous).mem_closed hy hz)
  rw [branchIdeal, he]
  exact Ideal.map_top _

variable {k F : Type u} [Field k] [Field F]
  [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F] [FiniteDimensional (LaurentSeries k) F]
  (c : Coordinates k F)

local notation "O" => PowerSeries k
local notation "S" => integralClosure (PowerSeries k) F

/-- A generator of the maximal ideal has tame order one in the field. -/
theorem order_of_maximal {a : S} {x : Fˣ} (ha : (Ideal.span {a}).IsMaximal)
    (hx : x.val = a.val) : (tameOrder c x).toAdd = 1 := by
  have h := IsLocalRing.eq_maximalIdeal (ha.map_bijective c.integerEquiv c.integerEquiv.bijective)
  rw [Ideal.map_span, Set.image_singleton, PowerSeries.maximalIdeal_eq_span_X] at h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  let b : Sˣ := Units.map c.integerEquiv.symm.toMonoidHom u
  have hv : x = tameParameter c * integralUnit k F b := by
    apply Units.ext
    apply c.fieldEquiv.injective
    change c.fieldEquiv x.val = c.fieldEquiv (c.u * b.val.val)
    rw [hx, map_mul, ← c.integer_map, ← c.integer_map, c.map_u, ← hu, map_mul]
    change _ = _ * algebraMap O (LaurentSeries k) (c.integerEquiv (c.integerEquiv.symm u.val))
    rw [RingEquiv.apply_symm_apply]
  rw [hv, map_mul, (tame_integral_spec c b).1, mul_one, (tame_parameter_spec c).1]

variable {X Z : Over (Spec (.of k))}
  {H : CommGroupScheme X.left} {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀)
  {J : CommGroupScheme X.left} {p : Z ⟶ X} [IsFinite p.left]
  {G : Type v} [Group G] (τ : G →* Aut (Over.mk p.left)) (E : UnitRestriction p.left J)

/-- On a branch where the inverse image is a reduced closed point the parameter
has order one. Translates moving the point have order zero. -/
theorem branch_orders [IsLocalRing S] (m : d.branchTest S ⟶ Over.mk p.left)
    {y : Z.left} {hy : IsClosed {y}} {x : d.loops J} (hx : d.IsParameter p E y hy x)
    (h : G) (hI : (branchIdeal y hy m.left).IsMaximal)
    (hm : ∀ g, g ∉ Subgroup.zpowers h →
      (m.left ≫ (τ g⁻¹).asIso.hom.left) (IsLocalRing.closedPoint S) ≠ y) :
    let a := d.loopValues E τ (d.branchRestriction (F := F) S ≫ m) d.genericPoint d.branchRing x
    (tameOrder c (a 1)).toAdd = 1 ∧ ∀ g, g ∉ Subgroup.zpowers h → tameOrder c (a g) = 1 := by
  dsimp only
  constructor
  · obtain ⟨a, ha, he⟩ := d.branch_parameter τ (F := F) m E hx 1
    rw [inv_one, map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left, Category.comp_id] at ha
    rw [ha] at hI
    exact order_of_maximal c hI he
  · intro g hg
    obtain ⟨a, ha, he⟩ := d.branch_parameter τ (F := F) m E hx g
    have hu : IsUnit a := Ideal.span_singleton_eq_top.mp (ha.symm.trans
      (branchIdeal_top hy (hm g hg)))
    exact (tameOrder_one_iff c _).mpr ⟨hu.unit, Units.ext he.symm⟩

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
