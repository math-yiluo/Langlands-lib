import Langlands.Endoscopy.SL2Model
import Langlands.Endoscopy.Weighted.RamifiedPoleObstruction

/-! # Scaling two simple poles by a coroot unit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo Matrix
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence GroupScheme.LocalSplitCell
open GroupScheme.LinkedRootParametrization GroupScheme.CocharacterUniformizer PinnedTransition
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "O" => sepClosureIntegers F

namespace RamifiedRootStage
open IsLocalRing Plancherel

/-- A unit scaling one pole into another by the square character of a coroot. -/
structure PoleScale (Q : RamifiedRootStage F) (s t : Q.Kˣ) (z : Ωˣ) : Prop where
  equation : (z : Ω) ^ 2 * (s.val : Ω) = (t.val : Ω)
  unit : ν (z : Ω) = 0
  fixed : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ (z : Ω) = z

private theorem fixed_root_of_unit (p : ℕ) [Fact p.Prime] [CharP F p] (hp : Odd p)
    {z : Ω} (hz : ν z = 0) {σ : Gal(Ω/F)} (hσ : σ ∈ separableInertia F)
    (hs : σ z ^ 2 = z ^ 2) : σ z = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact he
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have h0 : (p : O) = 0 := by apply Subtype.ext; simp
  have : CharP (ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (residue O), h0, map_zero])
  have h2 : (2 : ResidueField O) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun hd => (Nat.not_even_iff_odd.mpr hp)
      (by rw [(Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd]; decide)
    simpa using (mt (CharP.cast_eq_zero_iff (ResidueField O) p 2).mp hn)
  let a : O := ⟨z, (mem_sepClosureIntegers_iff_addValuation _).mpr hz.ge⟩
  have hv := (mem_separableInertia_iff F σ).mp hσ a
  have hw : integerAut F Ω σ a = -a := Subtype.ext he
  rw [hw, map_neg] at hv
  have h : 2 * residue (O) a = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact hv
  have ht := (residue_eq_zero_iff_addValuation a).mp ((mul_eq_zero.mp h).resolve_left h2)
  exact (lt_irrefl _ (ht.trans_eq hz)).elim

variable {Q : RamifiedRootStage F} {s t : Q.Kˣ}

private theorem ratio_valuation (h : (fieldOrderUnits Q.K s).toAdd =
    (fieldOrderUnits Q.K t).toAdd) : ν (Q.K.val ((t / s : Q.Kˣ) : Q.K)) = 0 := by
  have ho : (fieldOrderUnits Q.K (t / s)).toAdd = 0 := by rw [map_div, toAdd_div, h, sub_self]
  have hm (u : Q.Kˣ) (hu : (fieldOrderUnits Q.K u).toAdd = 0) : 0 ≤ ν (Q.K.val u.val) := by
    apply (Q.integral_iff u.val).mpr
    rw [← FML.ord_nonneg_iff_mem_integer, fieldOrderUnits_ord, hu]
    norm_num
  have hi := hm (t / s)⁻¹ (by rw [map_inv, toAdd_inv, ho, neg_zero])
  have hz : ν (Q.K.val (t / s : Q.Kˣ).val) + ν (Q.K.val ((t / s : Q.Kˣ)⁻¹).val) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, Units.mul_inv, map_one, AddValuation.map_one]
  exact le_antisymm ((le_add_of_nonneg_right hi).trans_eq hz) (hm _ ho)

theorem exists_poleScale (p : ℕ) [Fact p.Prime] [CharP F p] (hp : Odd p)
    (h : (fieldOrderUnits Q.K s).toAdd = (fieldOrderUnits Q.K t).toAdd) :
    ∃ z, Q.PoleScale s t z := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have : NeZero ((2 : ℕ) : Ω) := ⟨fun he => (Nat.not_even_iff_odd.mpr hp) (by
    rw [(Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((CharP.cast_eq_zero_iff Ω p 2).mp he)]
    decide)⟩
  let u : Q.K := (t / s : Q.Kˣ).val
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (Q.K.val u) 2
  have hn : z ≠ 0 := by
    intro he
    apply (t / s).ne_zero
    apply Q.K.val.injective
    change Q.K.val u = Q.K.val 0
    rw [← hz, he]
    simp
  have hv : ν z = 0 := by
    have hv := ratio_valuation h
    rw [← hz, pow_two, AddValuation.map_mul] at hv
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr hn)
    rw [← hr, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hv
    rw [← hr, show r = 0 by linarith, WithTop.coe_zero]
  refine ⟨Units.mk0 z hn, ?_, hv, fun σ hσ he => fixed_root_of_unit p hp hv hσ ?_⟩
  · change z ^ 2 * Q.K.val s.val = Q.K.val t.val
    rw [hz, ← map_mul]
    exact congrArg Q.K.val (congrArg Units.val (div_mul_cancel t s))
  · rw [← map_pow, hz]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (Q.fixed σ hσ he) u u.property

end RamifiedRootStage

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1)) {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
local notation "pin" => C.P.toSplitPinning
local notation "d" => fun u => overField Ω C.M (N.binary r (sl2Diag u))
variable {Q : RamifiedRootStage F} {s t : Q.Kˣ} {z : (SeparableClosure F)ˣ}

theorem poleScale_upper (hQ : Q.K.fixingSubgroup ≤ π.proj.ker) (hz : Q.PoleScale s t z) :
    (d) z * towerPoint Ω C.M (A.upperAt r N hQ s) =
      towerPoint Ω C.M (A.upperAt r N hQ t) * (d) z := by
  dsimp only
  rw [upperAt_spec, upperAt_spec, ← N.binary_upper, ← N.binary_upper, ← map_mul,
    ← map_mul, ← map_mul, ← map_mul, SL2.root_action, hz.equation]

open private GeometricLie.overField_eq from Langlands.Endoscopy.Weighted.GeometricIntegralPoint

theorem poleScale_mem (hz : Q.PoleScale s t z) : (d) z ∈ modelPoints A.levi := by
  have he : (d) z = Lie.affineBaseChangeEquiv F Ω C.M Ω
      (cartanCoroot pin i z ≫ (pin).inclusion.hom.hom) := by
    dsimp only
    rw [N.binary_diag, SplitPinning.cocharacterPoint_eq_map, GeometricLie.overField_eq,
      cartanCoroot, Category.assoc]
    symm
    change Facet.CocharacterDescent.value (CommGroupScheme.groupHom ((pin).rootDatum.coroot i) ≫
      (pin).inclusion) z = _
    rw [Facet.CocharacterDescent.value_eq]
    apply Over.OverMorphism.ext
    rw [affineCocharacterValue_left, baseChangeCoeffEquiv_left, Grp.comp_hom_hom,
      Over.comp_left, ← Category.assoc]
    rfl
  rw [he]
  exact A.coroot_mem i _ hz.unit

theorem poleScale_fixed (hz : Q.PoleScale s t z) (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F)
    (hr : σ Q.root = Q.root) : σ • ((d) z) = (d) z := by
  have hw : σ • overField Ω C.M (N.binary r sl2Weyl) = overField Ω C.M (N.binary r sl2Weyl) := by
    have he : σ.restrictNormal (inertiaFixedField F) = 1 := by
      apply AlgEquiv.ext
      intro y
      exact (inertiaFixedField F).val.injective ((σ.restrictNormal_commutes _ y).trans
        ((mem_inertiaFixedField_iff F _).mp y.property σ hσ))
    rw [← A.unramifiedWeyl_spec, ← towerPoint_restrictNormal, he, rationalConjugate_one]
  have h := π.inertia hσ
  have ha : σ (-((z⁻¹ : Ωˣ) : Ω)) = -((z⁻¹ : Ωˣ) : Ω) := by
    rw [map_neg, Units.val_inv_eq_inv_val, map_inv₀, hz.fixed _ hσ hr]
  apply mul_right_cancel (b := overField Ω C.M (N.binary r sl2Weyl))
  dsimp only
  rw [← hw, ← smul_mul', hw, ← map_mul, ← map_mul, ← sl2Lower_mul_sl2Upper_mul_sl2Lower]
  simp only [map_mul, N.binary_lower, N.binary_upper, smul_mul', A.lower_transport r N h,
    A.upper_transport r N h, ha, hz.fixed _ hσ hr]

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
