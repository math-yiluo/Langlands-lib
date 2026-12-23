import Langlands.Endoscopy.SimultaneousTransfer.TorusRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus
open Langlands.GroupScheme LocalDuality
open private adjointPower.translate from Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} {m : RegularModel α p} {E : m.EnclosingTorus}

local notation "K" => AlgebraicClosure F
local notation "a₀" => adjointAt α p
local notation "toGrpHom" => CommGroupScheme.groupHom

namespace Restriction
variable (R : E.Restriction)

/-- Product of iterates on torus points, written additively on morphisms. -/
def norm (n : ℕ) : E.T ⟶ E.T := ∑ i ∈ Finset.range n, R.iter i

theorem norm_fixed {n : ℕ} (hn : R.iter n = 𝟙 _) : R.norm n ≫ R.f = R.norm n := by
  have he : ∑ i ∈ Finset.range n, R.iter (i+1) = ∑ i ∈ Finset.range n, R.iter i := by
    apply add_right_cancel (b := (𝟙 E.T))
    have h := (Finset.sum_range_succ' R.iter n).symm.trans (Finset.sum_range_succ R.iter n)
    rw [hn] at h
    exact h
  rw [norm, Preadditive.sum_comp]
  exact he

theorem fixed_norm (n : ℕ) : E.j ≫ R.norm n = n • E.j := by
  simp only [norm, Preadditive.comp_sum, R.fixed, Finset.sum_const, Finset.card_range]

private theorem lands {n : ℕ} (hn : R.iter n = 𝟙 _) :
    SubgroupFunctor.range (toGrpHom (R.norm n) ≫ E.t) ≤ endomorphismFixedSubgroup (a₀).hom := by
  apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
  rw [Category.assoc, ← R.fac, ← Category.assoc]
  exact congrArg (fun f : E.T ⟶ E.T => toGrpHom f ≫ E.t) (R.norm_fixed hn)

/-- The norm with values in the full twisted centralizer. -/
def toCentralizer {n : ℕ} (hn : R.iter n = 𝟙 _) : E.T ⟶ m.full :=
  Additive.ofMul (m.represents.liftOfLE _ (R.lands hn))

theorem toCentralizer_fac {n : ℕ} (hn : R.iter n = 𝟙 _) :
    R.toCentralizer hn ≫ E.j = R.norm n := by
  suffices he : toGrpHom (R.toCentralizer hn) ≫ toGrpHom E.j = toGrpHom (R.norm n) from
    congrArg Additive.ofMul he
  apply FiniteOrderStableTorusReduction.cancel_of_mono E.t E.maximal.2.1.mono_overHom
  rw [Category.assoc, E.fac]
  exact m.represents.liftOfLE_comp _ (R.lands hn)

theorem centralizer_power {n : ℕ} (hn : R.iter n = 𝟙 _) :
    E.j ≫ R.toCentralizer hn = n • 𝟙 m.full := by
  have he : (E.j ≫ R.toCentralizer hn) ≫ E.j = (n • 𝟙 m.full) ≫ E.j := by
    rw [Category.assoc, R.toCentralizer_fac, R.fixed_norm, Preadditive.nsmul_comp, Category.id_comp]
  suffices h : toGrpHom (E.j ≫ R.toCentralizer hn) = toGrpHom (n • 𝟙 m.full) from
    congrArg Additive.ofMul h
  apply FiniteOrderStableTorusReduction.cancel_of_mono m.i m.represents.1
  rw [← E.fac, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun f : m.full ⟶ E.T => toGrpHom f ≫ E.t) he

end Restriction

private theorem h1_nsmul {T : CommGroupScheme (Spec (CommRingCat.of F))} (n : ℕ)
    (y : TorusH1 F K T) : torusH1Map F K (n • 𝟙 T) y = y ^ n := by
  obtain ⟨c, z, hz, rfl⟩ := y
  induction n with
  | zero =>
    rw [zero_smul, pow_zero]
    apply Subtype.ext
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => comp_groupHom_zero
      (G := T) (H := T) (z.val σ)))
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    apply Subtype.ext
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    apply (comp_groupHom_add (z.val σ) (n • 𝟙 T) (𝟙 T)).trans
    rw [show (toGrpHom (𝟙 T)).hom.hom = 𝟙 _ from rfl, Category.comp_id]
    rfl

theorem Restriction.map_norm {n : ℕ} (R : E.Restriction) (hn : R.iter n = 𝟙 _)
    (y : TorusH1 F K m.full) :
    torusH1Map F K (R.toCentralizer hn) (torusH1Map F K E.j y) = y ^ n := by
  rw [← h1_nsmul, ← R.centralizer_power hn]
  exact schemeH1Map_comp F K (toGrpHom E.j) (toGrpHom (R.toCentralizer hn)) y

variable (E)

theorem kernel_pow (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    {n : ℕ} (hn : GeometricallyInner (adjointPower α p n))
    {y : TorusH1 F K m.full} (hy : torusH1Map F K E.j y = 1) : y ^ n = 1 := by
  obtain ⟨R⟩ := E.exists_restriction hG hα
  rw [← R.map_norm (R.iter_eq_id hG hα hn), hy, map_one]

theorem kernel_pow_of_innerPower (hG : IsConnectedReductive G)
    (hα : FiniteGeometricOuterOrder α) {n : ℕ}
    (hn : GeometricallyInner ((fun e : G ≅ G => e ≪≫ α)^[n] (Iso.refl G)))
    {y : TorusH1 F K m.full} (hy : torusH1Map F K E.j y = 1) : y ^ n = 1 := by
  apply E.kernel_pow hG hα _ hy
  obtain ⟨x, hx⟩ := hn
  obtain ⟨q, hq⟩ := adjointPower.translate α p n
  refine ⟨baseChangeBasePoint (toAlgebraicClosure F) G q * x, Iso.ext ?_⟩
  rw [Functor.mapIso_hom, hq, Functor.map_comp, ← Functor.mapIso_hom, hx,
    innerIso_mul_hom, baseChange_innerIso_hom]

theorem injective_of_inner (hG : IsConnectedReductive G) (hα : GeometricallyInner α) :
    Function.Injective (torusH1Map F K E.j) := by
  have hf : FiniteGeometricOuterOrder α := by
    obtain ⟨t, ht⟩ := hα
    exact ⟨1, Nat.one_pos, t, (Iso.refl_trans _).trans ht⟩
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  have hn : GeometricallyInner ((fun e : G ≅ G => e ≪≫ α)^[1] (Iso.refl G)) := by
    change GeometricallyInner (Iso.refl _ ≪≫ α)
    rw [Iso.refl_trans]
    exact hα
  simpa only [pow_one] using E.kernel_pow_of_innerPower hG hf hn hy

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus
