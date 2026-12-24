import Langlands.Endoscopy.Weighted.AdmittedLocalModel
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.Endoscopy.Weighted.TameStage

/-! # Inertia fixes the representatives of an integral regular Levi reduction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalGalois.Separable IsLocalRing InducedDiagramProof

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {σ : Γ →* D.datum.Aut} {M : Set D.I}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "O" => sepClosureIntegers F

namespace ToralPoint
variable {Z : ToralPoint D (SeparableClosure F)}
  (h : ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z x))

/-- Integral character evaluations before passing to the geometric residue field. -/
def integerValues : D.X →ₗ[ℤ] O where
  toFun x := ⟨Z x, (mem_sepClosureIntegers_iff_addValuation _).mpr (h x)⟩
  map_add' x y := by apply Subtype.ext; exact map_add Z x y
  map_smul' n x := by apply Subtype.ext; exact map_smul Z n x

/-- Reduction in all the character coordinates. -/
def residuePoint : ToralPoint D (ResidueField O) :=
  (residue O).toAddMonoidHom.toIntLinearMap.comp (integerValues h)

theorem residuePoint_root_ne_zero (i : D.I) (hu : ν (Z (D.datum.root i)) = 0) :
    residuePoint h (D.datum.root i) ≠ 0 := by
  intro he
  have hh := (residue_eq_zero_iff_addValuation (integerValues h (D.datum.root i))).mp he
  exact (ne_of_gt hh) hu

theorem residuePoint_free (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hr : ∀ i ∈ M, ∀ j ∈ M, D.datum.reflectionPerm i j ∈ M)
    (hu : ∀ i ∈ M, ν (Z (D.datum.root i)) = 0)
    {w : D.X ≃ₗ[ℤ] D.X} (hwM : w ∈ leviWeyl D M)
    (hf : ∀ x, residuePoint h (w x) = residuePoint h x) : w = 1 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hp : (p : O) = 0 := by
    apply Subtype.ext
    simp
  have : CharP (ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (residue O), hp, map_zero])
  let B := subBased M hr
  have hW : IsUnit (Nat.card B.datum.weylGroup : ResidueField O) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (ResidueField O) p]
    exact fun hd => hw (hd.trans (subBased_weyl_dvd M hr))
  have hreg : ToralRegular (D := B) (residuePoint h) :=
    fun j => residuePoint_root_ne_zero h j.val (hu _ j.property)
  rw [← leviWeyl_sub M hr M (Set.Subset.refl _)] at hwM
  exact toralRegular_free (D := B) (residuePoint h) hreg hW
    (S := {j | j.val ∈ M}) w hwM hf

end ToralPoint

namespace RegularParameter
variable {b : RegularParameter π σ M} {Z : ToralPoint D (SeparableClosure F)}

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local instance : CompleteSpace F := LocalGalois.localNormedField_complete F

/-- The inertia correction in the Levi Weyl group is trivial, since it
fixes the reduced toral point which is regular in the Levi. -/
theorem unramified_of_unit_roots (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hr : ∀ i ∈ M, ∀ j ∈ M, D.datum.reflectionPerm i j ∈ M)
    (hz : toralOrbit M Z = b.val) (hb : b.Integral)
    (hu : ∀ i ∈ M, ν (Z (D.datum.root i)) = 0) (x : D.X) :
    Z x ∈ inertiaFixedField F := by
  have h := (b.integral_iff hz).mp hb
  apply (mem_inertiaFixedField_iff F _).mpr
  intro τ hτ
  have hg := b.property.2 τ Z hz
  rw [show π.proj τ = 1 from π.inertia hτ, map_one,
    show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one] at hg
  obtain ⟨w, hwM, he⟩ := toralOrbit_eq_iff.mp (hz.trans hg.symm)
  have heq (y : D.X) : Z (w⁻¹ y) = τ (Z y) := DFunLike.congr_fun he y
  have hw1 : w⁻¹ = 1 := by
    refine ToralPoint.residuePoint_free h p hw hr hu ((leviWeyl D M).inv_mem hwM) ?_
    intro y
    have hv := (mem_separableInertia_iff F τ).mp hτ (ToralPoint.integerValues h y)
    have he' : LocalGalois.integerAut F K τ (ToralPoint.integerValues h y) =
        ToralPoint.integerValues h (w⁻¹ y) := Subtype.ext (heq y).symm
    rw [he'] at hv
    exact hv
  rw [hw1] at heq
  exact (heq x).symm

end RegularParameter
end Langlands.Endoscopy.Weighted
