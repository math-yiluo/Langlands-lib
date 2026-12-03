import Langlands.Geometry.Building.IntegerValuationAffineWeylProof
import Langlands.Geometry.Building.ReducedRelativeApartmentRoots
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.BruhatTits.Cartan.RelativeWeylChamber

/-! # Root values at a special point of a split group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (B : IntegerValuationBuildingData v G)

/-- The relative roots of a split connected reductive group have no doubles. -/
theorem two_nsmul_not_mem_split_relativeRoots (hmax : IsMaximalTorus B.i)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
    (2 : ℕ) • a ∉ relativeRoots B.i := by
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence k G B.isConnectedReductive B.S hS B.i hmax
  have : P.IsReduced := hred
  exact hP.two_nsmul_not_mem_relativeRoots hS ha

private theorem affineRoot_linear_eq_or_eq_neg_of_ker_eq (hmax : IsMaximalTorus B.i)
    {ψ θ : B.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ B.affineRoots) (hθ : θ ∈ B.affineRoots)
    (hker : LinearMap.ker ψ.linear = LinearMap.ker θ.linear) :
    ψ.linear = θ.linear ∨ ψ.linear = -θ.linear := by
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨c, hc⟩ := B.exists_isCoroot_affineRoots hθ
  obtain ⟨m, hm⟩ := B.coroot_integral_affineRoots hψ hθ hc
  have hprop (w : TranslationSpace B.i) : 2 * ψ.linear w = (m : ℝ) * θ.linear w := by
    have hw : w - (θ.linear w / 2) • c ∈ LinearMap.ker θ.linear := by
      simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hc.1]
      ring
    rw [← hker] at hw
    have h := LinearMap.mem_ker.mp hw
    simp only [map_sub, map_smul, smul_eq_mul, hm] at h
    linarith
  obtain ⟨a, ha, _⟩ := hψ
  obtain ⟨b, hb, _⟩ := hθ
  have hab : (2 : ℤ) • a.val = m • b.val := by
    apply eval_injective hS
    refine LinearMap.ext fun w => ?_
    rw [Cartan.eval_zsmul_left, Cartan.eval_zsmul_left]
    simpa only [ha, hb, rootForm_mk, Int.cast_ofNat] using hprop (Submodule.Quotient.mk w)
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence k G B.isConnectedReductive B.S hS B.i hmax
  have : P.IsReduced := hred
  have hroots : relativeRoots B.i = Set.range P.root := (relativeRoots_eq_roots B.i).trans hP.2.1.symm
  have hamem : a.val ∈ Set.range P.root := hroots ▸ a.property
  have hbmem : b.val ∈ Set.range P.root := hroots ▸ b.property
  obtain ⟨j, hj⟩ := hamem
  obtain ⟨l, hl⟩ := hbmem
  have hdep : ¬ LinearIndependent ℤ ![P.root j, P.root l] := by
    intro hind
    apply (show (2 : ℤ) ≠ 0 by norm_num)
    exact (LinearIndependent.pair_iff.mp hind 2 (-m) (by
      rw [hj, hl, neg_smul, hab, add_neg_cancel])).1
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) j l hdep with h | h
  · rw [hj, hl] at h
    left
    rw [ha, hb, show a = b from Subtype.ext h]
  · rw [hj, hl] at h
    right
    refine LinearMap.ext fun w => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [ha, hb, LinearMap.neg_apply, rootForm_mk, rootForm_mk, h, eval_neg_char]

/-- At a special point of a split group, every root has a nonidentity point of value zero. -/
theorem exists_root_value_eq_zero_of_isSpecialPoint
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1) (hmax : IsMaximalTorus B.i)
    {x : B.Apartment} (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x)
    (a : relativeRoots B.i) :
    ∃ g ∈ B.rootGroup a, g ≠ 1 ∧ x.val a g = 0 := by
  have hsys := B.isAffineRootSystemWithRankZero_affineRoots hunit
  have hext := B.apartment.affineRoots_eq_extendedAffineRoots_of_no_double
    (fun _ ha => B.two_nsmul_not_mem_split_relativeRoots hmax ha)
  obtain ⟨g, hg, hgtop⟩ := x.isValuation.exists_ne_top a.property
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hgtop
  let ψ := B.apartment.affineFunctional a x r
  have hψ : ψ ∈ B.affineRoots := by
    change ψ ∈ B.apartment.affineRoots
    rw [hext]
    exact B.apartment.affineFunctional_mem_extendedAffineRoots (a := a) hg hr.symm
  have hψlin : ψ.linear = rootForm B.i a := rfl
  obtain ⟨θ, ⟨hθ, hθx⟩, hker⟩ :=
    (AffineRootSystem.isSpecialPoint_iff_ker (fun _ => B.linear_ne_zero_affineRoots) x).mp hx ψ hψ
  have hex : ∃ (ζ : B.Apartment →ᵃ[ℝ] ℝ),
      ζ ∈ B.affineRoots ∧ ζ x = 0 ∧ ζ.linear = rootForm B.i a := by
    rcases B.affineRoot_linear_eq_or_eq_neg_of_ker_eq hmax hψ hθ hker with h | h
    · exact ⟨θ, hθ, hθx, h.symm.trans hψlin⟩
    · exact ⟨-θ, hsys.neg_mem hθ, by simp [hθx], by simpa using h.symm.trans hψlin⟩
  obtain ⟨ζ, hζ, hζx, hζlin⟩ := hex
  have hζ' := B.apartment.affineRoots_subset_extendedAffineRoots hζ
  rw [← B.reflectionAffineRoots_eq] at hζ'
  obtain ⟨b, u, hu, hu1, rfl⟩ := hζ'
  rw [B.reflectionFunctional_linear] at hζlin
  have hba := (B.apartment.relativeRootDerivativeEquivOfNoDouble
    (fun _ ha => B.two_nsmul_not_mem_split_relativeRoots hmax ha)
    B.isMaximalSplitTorus.isSplitSubtorus.1).injective (Subtype.ext hζlin)
  subst b
  refine ⟨u, hu, hu1, ?_⟩
  rw [← B.coe_reflectionFunctional_apply hu hu1 x, hζx, WithTop.coe_zero]

end Langlands.Geometry.Building.IntegerValuationBuildingData
