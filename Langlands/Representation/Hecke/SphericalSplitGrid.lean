import Langlands.Representation.Hecke.SphericalRootLine
import Langlands.Representation.Hecke.SphericalRootGrid
import Langlands.GroupScheme.Rational.IndivisibleRealRootReduced
import Langlands.Geometry.Building.ReducedRelativeApartmentRoots

/-! # Integral levels at a special point of a split apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.BruhatTits
open Langlands.GroupScheme.RealTorusSpace Langlands.Geometry.Building.AffineRootSystem

namespace Langlands.Hecke.SphericalTranslation

private theorem vanishing_direction {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    {Ψ : Set (A →ᵃ[ℝ] ℝ)} (hsys : IsAffineRootSystemWithRankZero Ψ)
    (hr : hsys.derivativePairing.IsReduced) {x : A} (hx : IsSpecialPoint Ψ x)
    {a : Module.Dual ℝ V} (ha : a ∈ derivativeRoots Ψ) :
    ∃ ψ ∈ Ψ, ψ.linear = a ∧ ψ x = 0 := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_derivativeRoots.mp ha
  obtain ⟨θ, ⟨hθ, h0⟩, hk⟩ := (isSpecialPoint_iff_ker hsys.linear_ne_zero x).mp hx ψ hψ
  obtain ⟨v, hv, _⟩ := hsys.exists_isCoroot θ hθ
  have hd : ¬ LinearIndependent ℝ ![ψ.linear, θ.linear] := by
    intro hi
    apply (linearIndependent_fin2.mp hi).2 (ψ.linear v / 2)
    change (ψ.linear v / 2) • θ.linear = ψ.linear
    ext w
    have hw : w - (θ.linear w / 2) • v ∈ LinearMap.ker ψ.linear := by
      rw [hk, LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul]
      ring
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hw
    rw [LinearMap.smul_apply, smul_eq_mul]
    linarith
  rcases hr.eq_or_eq_neg ⟨_, linear_mem_derivativeRoots hψ⟩
      ⟨_, linear_mem_derivativeRoots hθ⟩ hd with h | h
  · exact ⟨θ, hθ, h.symm, h0⟩
  · exact ⟨-θ, hsys.neg_mem hθ, h.symm, by simp [h0]⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (B : ValuationBuildingData G) (hm : IsMaximalTorus B.i)

private theorem ord_range (t : ℝ) :
    (∃ r : F, ord F r = (t : WithTop ℝ)) ↔ ∃ n : ℤ, t = n := by
  let v := FML.normalizedMultiplicativeValuation F
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hr
      exact WithTop.coe_ne_top hr.symm
    let u := Units.mk0 r hr0
    refine ⟨(IntegerValuation.orderUnits v u).toAdd, WithTop.coe_injective ?_⟩
    exact hr.symm.trans (IntegerValuation.additiveOrder_unit v u)
  · rintro ⟨n, rfl⟩
    obtain ⟨a, ha⟩ := IntegerValuation.exists_order_eq_int v
      (FML.normalizedMultiplicativeValuation_surjective F) n
    exact ⟨a, (IntegerValuation.additiveOrder_unit v a).trans (congrArg (fun t : ℝ => (t : WithTop ℝ)) ha)⟩

include hm in
theorem split_grid (hsys : IsAffineRootSystemWithRankZero B.affineRoots)
    {x : B.Apartment} (hx : IsSpecialPoint B.affineRoots x)
    (hne : (relativeRoots B.i).Nonempty) : RootGrid B.affineRoots x := by
  have hn : ∀ a ∈ relativeRoots B.i, (2 : ℕ) • a ∉ relativeRoots B.i :=
    fun _ ha => no_double B hm ha
  have he : derivativeRoots B.affineRoots = Set.range (rootForm B.i) :=
    B.apartment.derivativeRoots_affineRoots_of_no_double hn
  have hs := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hinj : Function.Injective (rootForm B.i) := by
    intro a b hab
    apply (B.apartment.relativeRootDerivativeEquivOfNoDouble hn hs).injective
    exact Subtype.ext hab
  have hr : hsys.derivativePairing.IsReduced := by
    let := hsys.finite_derivativeRoots.to_subtype
    apply RootPairing.isReduced_of_no_double
    intro i j hij
    change j.val = (2 : ℝ) • i.val at hij
    obtain ⟨a, ha⟩ := (show i.val ∈ Set.range (rootForm B.i) by rw [← he]; exact i.property)
    obtain ⟨b, hb⟩ := (show j.val ∈ Set.range (rootForm B.i) by rw [← he]; exact j.property)
    rw [← ha, ← hb] at hij
    have hab : b.val = (2 : ℕ) • a.val := by
      apply eval_injective hs
      apply LinearMap.ext
      intro v
      have h := congrArg (fun f : Module.Dual ℝ (TranslationSpace B.i) =>
        f (Submodule.Quotient.mk v)) hij
      simpa only [LinearMap.smul_apply, rootForm_mk, smul_eq_mul,
        eval_nsmul_char, Nat.cast_ofNat] using h
    exact hn a a.property (hab ▸ b.property)
  refine ⟨hsys, hr, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hne
    rw [he]
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩⟩
  intro ψ
  have hjump (a : relativeRoots B.i) (ha : ψ.linear = rootForm B.i a) :
      B.apartment.affineRootGroupPlus a ψ ≠ B.apartment.affineRootGroup a ψ ↔
        ∃ n : ℤ, ψ x = n := by
    have ha' : rootForm B.i a ∈ derivativeRoots B.affineRoots := he.symm ▸ Set.mem_range_self a
    obtain ⟨θ, hθ, hd, h0⟩ := vanishing_direction hsys hr hx ha'
    obtain ⟨b, hb, hj⟩ := B.apartment.affineRoots_subset_extendedAffineRoots hθ
    have : b = a := hinj (hb.symm.trans hd)
    subst b
    obtain ⟨p, hp, hv⟩ := (jump_iff B a hb x).mp hj
    rw [h0, WithTop.coe_zero] at hv
    obtain ⟨f, _, hf, hval⟩ := root_line B hm a x hp hv
    rw [jump_iff B a ha x, ← hf, ← ord_range (F := F)]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, h⟩
      exact ⟨r.toAdd, (hval r).symm.trans h⟩
    · rintro ⟨r, h⟩
      exact ⟨_, ⟨Multiplicative.ofAdd r, rfl⟩, (hval _).trans h⟩
  have he' : B.affineRoots = B.apartment.extendedAffineRoots :=
    B.apartment.affineRoots_eq_extendedAffineRoots_of_no_double hn
  rw [he, he']
  constructor
  · rintro ⟨a, ha, hj⟩
    exact ⟨⟨a, ha.symm⟩, (hjump a ha).mp hj⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    exact ⟨a, ha.symm, (hjump a ha.symm).mpr h⟩

end Langlands.Hecke.SphericalTranslation
