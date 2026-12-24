import Langlands.Endoscopy.Weighted.TransverseDiscriminant
import Langlands.Endoscopy.Weighted.InducedDiagramProof
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.Ngo.ComplementaryRootsProof

/-! # Integral orders of root products on unramified quotients -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard InducedDiagramProof Ngo LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Nonnegative integral order on the subsystem and nonnegative even order
on its complement, normalized using the base local field. -/
def ToralPoint.IntegralRootOrders (Z : ToralPoint D Ω) (R : Set D.I) : Prop :=
  ∃ a c : ℕ, ν (Z.productOn R) = ((a : ℝ) : WithTop ℝ) ∧
    ν (Z.productOn Rᶜ) = ((2 * (c : ℝ) : ℝ) : WithTop ℝ)

namespace RegularParameter
variable {F} {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F

private theorem inertia_subdatum (hz : toralOrbit S Z = b.val) {R : Set D.I}
    (hr : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R) (hs : S ⊆ R)
    (τ : Gal(SeparableClosure F/F)) (hτ : τ ∈ separableInertia F) :
    ∃ w : (subDatum R hr).weylGroup, ∀ x : D.X, τ (Z x) = Z (w • x) := by
  have hg := b.property.2 τ Z hz
  rw [show π.proj τ = 1 from π.inertia hτ, map_one,
    show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one] at hg
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp (hz.trans hg.symm)
  have hi := (leviWeyl D S).inv_mem hw
  rw [← leviWeyl_sub R hr S hs] at hi
  have ht := leviWeyl_le _ hi
  rw [leviWeyl_univ] at ht
  obtain ⟨v, hv⟩ := ht
  refine ⟨v, fun x => ?_⟩
  change v.val.weightEquiv = w⁻¹ at hv
  change τ (Z x) = Z (v.val.weightEquiv x)
  rw [hv]
  exact (DFunLike.congr_fun he x).symm

private theorem nat_order_prod (hb : b.Integral) (hz : toralOrbit S Z = b.val)
    {I : Type*} (s : Finset I) (f : I → D.X)
    (hn : (∏ i ∈ s, Z (f i)) ≠ 0) (hf : (∏ i ∈ s, Z (f i)) ∈ inertiaFixedField F) :
    ∃ n : ℕ, ν (∏ i ∈ s, Z (f i)) = ((n : ℝ) : WithTop ℝ) := by
  have hnn : ∀ t : Finset I, 0 ≤ ν (∏ i ∈ t, Z (f i)) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, AddValuation.map_one]
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, AddValuation.map_mul]
      exact add_nonneg ((b.integral_iff hz).mp hb _) ih
  obtain ⟨n, he⟩ := exists_int_addValuation_of_mem_inertiaFixedField hf hn
  have h := hnn s
  rw [he, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
  have hn' : 0 ≤ n := by exact_mod_cast h
  refine ⟨n.toNat, ?_⟩
  rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg hn']

/-- Every reflection-stable subsystem containing the orbit group gives an
integral order and an even complementary order. -/
theorem integralRootOrders (hb : b.Integral) (hz : toralOrbit S Z = b.val)
    {R : Set D.I} (hr : ∀ i ∈ R, ∀ j ∈ R, D.datum.reflectionPerm i j ∈ R) (hs : S ⊆ R) :
    Z.IntegralRootOrders F R := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite D.I
  let H := subDatum R hr
  have hGH : IsRootSubdatum D.datum H := ⟨rfl, fun j => ⟨j.val, rfl, rfl⟩⟩
  obtain ⟨_, ⟨U, hu⟩, hp⟩ := complementaryRoots D.I R D.X D.Y D.datum H hGH
  obtain ⟨hfix, _, he⟩ := hp U hu _ Z.toAddMonoidHom
  let r := ∏ x ∈ U, Z x
  have hR : Z.productOn R ∈ inertiaFixedField F := by
    apply (mem_inertiaFixedField_iff F _).mpr
    intro τ hτ
    obtain ⟨w, hw⟩ := inertia_subdatum hz hr hs τ hτ
    change τ (∏ j : R, Z (H.root j)) = ∏ j : R, Z (H.root j)
    simp only [map_prod, hw, H.weylGroup_apply_root]
    exact Equiv.prod_comp (H.weylGroupToPerm w) (fun j => Z (H.root j))
  have hU : r ∈ inertiaFixedField F := by
    apply (mem_inertiaFixedField_iff F _).mpr
    intro τ hτ
    obtain ⟨w, hw⟩ := inertia_subdatum hz hr hs τ hτ
    simp only [r, map_prod, hw]
    exact hfix w
  have hg := (toralRegular_of_toralOrbit b hz).rootProduct_ne_zero
  have hf : Z.rootProduct = Z.productOn R * (-1) ^ U.card * r ^ 2 := he
  rw [hf] at hg
  have hn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).1).1
  have hn' : r ≠ 0 := fun h => hg (by rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero])
  have hcompl : Z.productOn Rᶜ = (-1) ^ U.card * r ^ 2 := by
    apply mul_left_cancel₀ hn
    rw [Z.productOn_mul_compl, hf, mul_assoc]
  obtain ⟨a, ha⟩ := nat_order_prod hb hz Finset.univ (fun j : R => H.root j) hn hR
  obtain ⟨c, hc⟩ := nat_order_prod hb hz U (fun x => x) hn' hU
  refine ⟨a, c, ha, ?_⟩
  change ν r = ((c : ℝ) : WithTop ℝ) at hc
  rw [hcompl, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_neg,
    AddValuation.map_one, smul_zero, zero_add, AddValuation.map_pow, hc,
    ← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

end RegularParameter
end Langlands.Endoscopy.Weighted
