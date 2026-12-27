import Langlands.Endoscopy.Weighted.InertiaJacobian
import Langlands.Endoscopy.Weighted.TameLeviCoordinates
import Langlands.Endoscopy.Weighted.TameJacobianBound
import Langlands.Endoscopy.Weighted.TransverseOrders

/-! # Positive character values over a simple discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open LocalGalois LocalGalois.Separable Nonstandard Ngo MvPolynomial

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {S : Set D.I} {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

namespace RegularParameter

/-- Representatives on which the chosen character takes a value of positive order. -/
def PositiveFibre (b : RegularParameter π ρ S) (a : D.X) :=
  {Z : ToralPoint D K // toralOrbit S Z = b.val ∧ 0 < ν (Z a)}

variable {b : RegularParameter π ρ S} {a : D.X}

instance : Finite (b.PositiveFibre a) := by
  obtain ⟨Z, hz, _⟩ := b.property.1
  let g : leviWeyl D S → ToralPoint D K := fun w => weylPoint w.val Z
  have ht : {Y : ToralPoint D K | toralOrbit S Y = b.val ∧ 0 < ν (Y a)} ⊆ Set.range g := by
    intro Y hY
    obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp (hz.trans hY.1.symm)
    exact ⟨⟨w, hw⟩, he⟩
  exact ((Set.finite_range g).subset ht).to_subtype

namespace PositiveFibre

private def move (σ : Gal(SeparableClosure F/F)) (hs : σ ∈ separableInertia F)
    (Z : b.PositiveFibre a) : b.PositiveFibre a := by
  have hg := b.property.2 σ Z.val Z.property.1
  rw [show π.proj σ = 1 from π.inertia hs, map_one,
    show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one] at hg
  refine ⟨changePoint 1 (galoisValues σ) Z.val, hg, ?_⟩
  change 0 < ν (σ (Z.val a))
  rw [LocalField.algebraicExtensionAddValuation_invariant]
  exact Z.property.2

private def perm (σ : Gal(SeparableClosure F/F)) (hs : σ ∈ separableInertia F) :
    Equiv.Perm (b.PositiveFibre a) where
  toFun := move σ hs
  invFun := move σ⁻¹ ((separableInertia F).inv_mem hs)
  left_inv Z := Subtype.ext (LinearMap.ext fun x => σ.symm_apply_apply (Z.val x))
  right_inv Z := Subtype.ext (LinearMap.ext fun x => σ.apply_symm_apply (Z.val x))

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
    [Module.Free ℤ U] [Module.Finite ℤ U]
    (C : LeviQuotientChart D S P) (B : Module.Basis (Fin (Module.finrank ℤ U)) ℤ U)
local notation "I" => Fin (Module.finrank ℤ U)

private def coords (hb : b.Integral) (Z : b.PositiveFibre a) (i : I) : O :=
  ((Facet.integers_iff _).mp ((b.integral_iff Z.property.1).mp hb (C.weight.symm (B i)))).choose

omit [Module.Free ℤ U] [Module.Finite ℤ U] in
private theorem coords_val (hb : b.Integral) (Z : b.PositiveFibre a) (i : I) :
    algebraMap O K (coords C B hb Z i) = Z.val (C.weight.symm (B i)) :=
  ((Facet.integers_iff _).mp ((b.integral_iff Z.property.1).mp hb (C.weight.symm (B i)))).choose_spec

variable {k : Type*} [Field k] [Algebra k (extensionIntegers F (SeparableClosure F))]
    [Algebra k (SeparableClosure F)] [IsScalarTower k (extensionIntegers F (SeparableClosure F))
      (SeparableClosure F)]

omit [Module.Free ℤ U] [Module.Finite ℤ U] in
private theorem eval_coords (hb : b.Integral) (Z : b.PositiveFibre a) (z : toralInvariants k P) :
    algebraMap O K (aeval (coords C B hb Z) (toralCoordinates k B z.val)) = C.point k Z.val z := by
  let g := IsScalarTower.toAlgHom k O K
  have he : (C.lift k Z.val).comp (toralCoordinates k B).symm.toAlgHom =
      g.comp (aeval (coords C B hb Z)) := by
    ext i : 1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    change C.lift k Z.val ((toralCoordinates k B).symm (X i)) =
      algebraMap O K (coords C B hb Z i)
    rw [coords_val, ← toralCoordinates_linear k B i, AlgEquiv.symm_apply_apply]
    simpa only [LinearEquiv.apply_symm_apply] using C.lift_linear k Z.val (C.weight.symm (B i))
  change (g.comp (aeval (coords C B hb Z))) _ = _
  rw [← he, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  rfl

private theorem inertia (hb : b.Integral) (T : ToralGenerators k P) :
    InertiaFibre F (T.polynomial B) (coords (a := a) C B hb) (fun Z => Z.val a) := by
  constructor
  · intro Z W he
    apply Subtype.ext
    apply (B.map C.weight.symm).ext
    intro i
    exact (coords_val C B hb Z i).symm.trans (by rw [he, coords_val]; rfl)
  · intro Z W i
    apply IsFractionRing.injective O K
    rw [ToralGenerators.polynomial, eval_coords, eval_coords,
      C.point_eq k (Z.property.1.trans W.property.1.symm)]
  · intro σ hs
    refine ⟨perm σ hs, fun Z => ⟨fun i => ?_, rfl⟩⟩
    rw [coords_val, coords_val]
    rfl
  · exact fun Z => Z.property.2

private theorem half_le {j t : WithTop ℝ} (hj : j + j ≤ 1) (ht : 1 ≤ j + t) :
    ((1 / 2 : ℝ) : WithTop ℝ) ≤ t := by
  cases j with
  | top => simp at hj
  | coe j =>
    cases t with
    | top => exact le_top
    | coe t =>
      rw [← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_le_coe] at hj ht
      rw [WithTop.coe_le_coe]
      linarith

variable [Finite ι] [P.IsReduced]

include C B in
private theorem bound (hb : b.Integral) (T : ToralGenerators k P)
    (hw : IsUnit (Nat.card P.weylGroup : k)) (Z : b.PositiveFibre a)
    (ho : ν (Z.val.productOn S) = 1) :
    ((1 / 2 : ℝ) : WithTop ℝ) ≤ ν (Z.val a) := by
  let := Fintype.ofFinite (b.PositiveFibre a)
  have ht := (inertia C B hb T (a := a)).jacobian_bound Z
  refine half_le ?_ ht
  let g : MvPolynomial I k →+* K := (algebraMap O K).comp (aeval (coords C B hb Z)).toRingHom
  change ν (g (T.jacobian B)) + ν (g (T.jacobian B)) ≤ 1
  obtain ⟨G, hG⟩ := tameJacobianBound_of_unit T hw B
  have he : g (toralCoordinates k B (rootDiscriminant k P).val) = Z.val.productOn S :=
    (eval_coords C B hb Z _).trans (C.point_discriminant k Z.val)
  have hn : 0 ≤ ν (g G) := (Facet.integers_iff _).mpr ⟨aeval (coords C B hb Z) G, rfl⟩
  rw [← he, hG, map_mul, map_pow, sq, AddValuation.map_mul, AddValuation.map_mul] at ho
  exact (le_add_of_nonneg_right hn).trans_eq ho

omit [Algebra k (extensionIntegers F (SeparableClosure F))] [Algebra k (SeparableClosure F)]
  [IsScalarTower k (extensionIntegers F (SeparableClosure F)) (SeparableClosure F)] in
include C in
/-- At order one of the root product, every positive character order is at least
one half, in the normalization of the base field. -/
theorem character_bound (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hb : b.Integral) (Z : b.PositiveFibre a)
    (ho : ν (Z.val.productOn S) = 1) :
    ((1 / 2 : ℝ) : WithTop ℝ) ≤ ν (Z.val a) := by
  let : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let : CharP O p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff K p n, ← map_natCast (algebraMap O K),
      map_eq_zero_iff _ (IsFractionRing.injective O K)]⟩
  let := ZMod.algebra O p
  let := ((algebraMap O K).comp (algebraMap (ZMod p) O)).toAlgebra
  let : IsScalarTower (ZMod p) O K := IsScalarTower.of_algebraMap_eq' rfl
  have hu : IsUnit (Nat.card D.datum.weylGroup : K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff K p]
  obtain ⟨_, _, hr⟩ := b.property.1
  obtain ⟨T⟩ := C.generators_of_regular (ZMod p) hr hu
  exact bound C (Module.finBasis ℤ U) hb T (C.weyl_unit (ZMod p) hu) Z ho

end PositiveFibre
end RegularParameter
end Langlands.Endoscopy.Weighted
