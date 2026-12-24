import Langlands.Stabilization.Geometric.LeviRemainder
import Mathlib.GroupTheory.CosetCover

/-! # Reflection of Levi containment at places preserving relative rank -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme Langlands.GMFamily
open MulAction
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

variable {Λ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Type*} [AddCommGroup B] [Module ℝ B]

/-- Localization into the local apartment modulo its centre. The closed chamber
meets each local orbit at most once, and the global Weyl action suffices to move
localized global points into it. -/
structure LeviChamberLocalization (R : Finset E) (a : Λ → Submodule ℝ E)
    (W : Type*) [Group W] [MulAction W Λ] (U : Type*) [Group U] (B : Type*)
    [AddCommGroup B] [Module ℝ B] [MulAction U B] where
  action : W →* (E ≃ₗ[ℝ] E)
  permutes : ∀ w L, (a L).map (action w).toLinearMap = a (w • L)
  loc : E →ₗ[ℝ] B
  ker : LinearMap.ker loc = centralSpace R
  b : Λ → Submodule ℝ B
  inside : ∀ L, (a L).map loc ≤ b L
  compatible : ∀ (w : W) (x : E), loc (action w x) ∈ orbit U (loc x)
  chamber : Set B
  move : ∀ x : E, ∃ w : W, loc (action w x) ∈ chamber
  unique : ∀ x ∈ chamber, ∀ y ∈ chamber, x ∈ orbit U y → x = y

namespace LeviChamberLocalization

variable {R : Finset E} {a : Λ → Submodule ℝ E} {W : Type*} [Group W] [MulAction W Λ]
    {U : Type*} [Group U] [MulAction U B] (H : LeviChamberLocalization R a W U B)
    (ha : ∀ L, IsLeviSpace R (a L)) (M L : Λ)

/-- Containment tested in the local apartment, with a single local Weyl element. -/
def contains : Prop := ∃ u : U, ∀ x ∈ H.b L, u • x ∈ H.b M

include ha in
theorem lift_orbit {x y : E} (hy : y ∈ a M) (h : H.loc x ∈ orbit U (H.loc y)) :
    ∃ w : W, x ∈ a (w • M) := by
  obtain ⟨v, hv⟩ := H.move x
  obtain ⟨w, hw⟩ := H.move y
  have he := H.unique _ hv _ hw (mem_orbit_trans (H.compatible v x)
    (mem_orbit_trans h (mem_orbit_symm.mp (H.compatible w y))))
  have hz : H.action v x - H.action w y ∈ centralSpace R := by
    rw [← H.ker, LinearMap.mem_ker, map_sub, he, sub_self]
  have hy' : H.action w y ∈ a (w • M) := by
    rw [← H.permutes]
    exact ⟨y, hy, rfl⟩
  have hx : H.action v x ∈ a (w • M) := by
    simpa only [sub_add_cancel] using (a (w • M)).add_mem
      (centralSpace_le_of_isLeviSpace (ha (w • M)) hz) hy'
  refine ⟨v⁻¹ * w, ?_⟩
  rw [mul_smul, ← H.permutes]
  refine ⟨H.action v x, hx, ?_⟩
  change H.action (v⁻¹) (H.action v x) = x
  rw [map_inv]
  exact (H.action v).symm_apply_apply x

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
include ha in
theorem image_rank : Module.finrank ℝ ((a M).map H.loc) = relativeRank R (a M) := by
  have hd := (H.loc.domRestrict (a M)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, H.ker,
    inf_of_le_right (centralSpace_le_of_isLeviSpace (ha M))] at hd
  unfold relativeRank
  omega

variable [Finite W]

include ha in
theorem reflect (he : Module.finrank ℝ (H.b M) = relativeRank R (a M))
    (hc : H.contains M L) : ∃ N ∈ orbit W M, a L ≤ a N := by
  have hm := Submodule.eq_of_le_of_finrank_eq (H.inside M) ((H.image_rank ha M).trans he.symm)
  obtain ⟨u, hu⟩ := hc
  let p : W → Submodule ℝ (a L) := fun w => (a (w • M)).comap (a L).subtype
  have cover : ⋃ w, (p w : Set (a L)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hx := hu (H.loc x) (H.inside L ⟨x.val, x.property, rfl⟩)
    rw [← hm] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨w, hw⟩ := H.lift_orbit ha M hy (mem_orbit_symm.mp (mem_orbit_iff.mpr ⟨u, hxy.symm⟩))
    exact Set.mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨w, hw⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
  refine ⟨w • M, mem_orbit_iff.mpr ⟨w, rfl⟩, ?_⟩
  exact Submodule.comap_subtype_eq_top.mp hw

include ha in
theorem detects {ι : Type*} (C : CuspidalFamily ι Λ) (j : ι)
    (hi : Function.Injective a)
    (he : Module.finrank ℝ (H.b M) = relativeRank R (a M))
    (hc : ∀ N, C.contains j (C.atPlace j N) → H.contains M N) :
    C.detects M (fun N => relativeRank R (a N)) W j := by
  intro N ho h
  obtain ⟨K, hk, hle⟩ := H.reflect ha M N he (hc N h)
  have hne : a N ≠ a K := fun eq => ho ((hi eq).symm ▸ hk)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  obtain ⟨w, rfl⟩ := mem_orbit_iff.mp hk
  rw [← H.permutes, LinearEquiv.finrank_map_eq] at hlt
  have hz := Submodule.finrank_mono (centralSpace_le_of_isLeviSpace (ha N))
  change relativeRank R (a N) < relativeRank R (a M)
  unfold relativeRank
  omega

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
    {M₀ G : GroupScheme (Spec (CommRingCat.of F))} (i : M₀ ⟶ G)

include ha in
theorem detects_of_distinguished (C : CuspidalFamily V Λ) (j : V) (hj : j ∈ distinguished V i)
    (hi : Function.Injective a) (hg : Module.finrank ℝ (relativeHeight i) = relativeRank R (a M))
    (e : relativeHeight ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F j.val))).map i) ≃ₗ[ℝ]
      H.b M)
    (hc : ∀ N, C.contains j (C.atPlace j N) → H.contains M N) :
    C.detects M (fun N => relativeRank R (a N)) W j := by
  have hb := ((mem_geometricPlaces V i j.val).mp ((mem_distinguished i j).mp hj)).2.2
  exact H.detects ha M C j hi (e.finrank_eq.symm.trans
    ((LinearEquiv.ofBijective _ hb).finrank_eq.trans hg)) hc

end LeviChamberLocalization

namespace ParabolicTerms

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {TV : GeometricTests ζ V} (P : ParabolicTerms TV) (M : P.Levi)
    (W : Type*) [Group W] [MulAction W P.Levi] (R : Finset E) (a : P.Levi → Submodule ℝ E)
    (m : ∀ L, (P.term L).M.Index) (C : CuspidalFamily V P.Levi) (g : ∀ j, C.H j)

/-- The two detecting places can be chosen separately for each test product. -/
theorem remainder_zero_of_two (J : P.Levi → ℂ) {i j : V} (hne : i ≠ j)
    (hi : g i ∈ C.spaces i) (hj : g j ∈ C.spaces j)
    (di : C.detects M (fun N => relativeRank R (a N)) W i)
    (dj : C.detects M (fun N => relativeRank R (a N)) W j) :
    P.remainder M W (P.possible M R a m C g) J = 0 := by
  apply P.remainder_zero
  intro L ho
  exact C.not_possible_of_two M _ (fun N => P.places N (m N)) g L W ho hne hi hj di dj

end ParabolicTerms
end Langlands.Stabilization.Geometric
