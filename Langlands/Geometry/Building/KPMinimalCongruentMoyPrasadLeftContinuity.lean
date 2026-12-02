import Langlands.Geometry.Building.TorusFiltration.LeftContinuity
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGroups
import Langlands.Geometry.Building.IntegerAffineRootLocalFiniteness

/-! # Left continuity of the minimal congruent Moy–Prasad groups over `K = F^ur` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

/-- A finite set of reals below `r` lies below some `s < r` that is at least `r - 1`. -/
theorem exists_lt_forall_le_of_finite {r : ℝ} {V : Set ℝ} (hV : V.Finite) (hVr : ∀ t ∈ V, t < r) :
    ∃ s < r, r - 1 ≤ s ∧ ∀ t ∈ V, t ≤ s := by
  classical
  let A : Finset ℝ := insert (r - 1) hV.toFinset
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  refine ⟨A.max' hA, ?_, A.le_max' _ (Finset.mem_insert_self _ _),
    fun t ht => A.le_max' _ (Finset.mem_insert_of_mem (hV.mem_toFinset.mpr ht))⟩
  obtain hmem := A.max'_mem hA
  rcases Finset.mem_insert.mp hmem with h | h
  · rw [h]
    linarith
  · exact hVr _ (hV.mem_toFinset.mp h)

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (B : IntegerValuationBuildingData v G)

/-- **Left continuity of the root filtrations.** For every point `x`, relative root `a` and
real `r`, there is `s < r` with `U_{a,x,u} = U_{a,x,r}` for all `u ∈ (s, r]`: only finitely
many values `x_a(g)` of the nontrivial elements of `U_a(k)` lie in `[r - 1, r]`. -/
theorem filtration_exists_left_const (x : B.Apartment) (a : relativeRoots B.i) (r : ℝ) :
    ∃ s < r, ∀ u : ℝ, s < u → u ≤ r → B.filtration x a u = B.filtration x a r := by
  have hfin := B.finite_bounded_reflectionFunctionals_of_oppositePairs B.hasOppositeFactorPairs
    a x (|r| + 1)
  let V : Set ℝ := ((fun ψ : B.Apartment →ᵃ[ℝ] ℝ => ψ x) '' {ψ : B.Apartment →ᵃ[ℝ] ℝ |
      ∃ g ∈ B.rootGroup a, g ≠ 1 ∧ ψ = B.reflectionFunctional a g ∧ |ψ x| ≤ |r| + 1}) ∩
    Set.Iio r
  obtain ⟨s, hsr, hs1, hsV⟩ := exists_lt_forall_le_of_finite ((hfin.image _).subset
    Set.inter_subset_left) (fun t ht => ht.2)
  refine ⟨s, hsr, fun u hsu hur => le_antisymm ?_ (B.apartment.filtration_antitone x a hur)⟩
  intro g hg
  rw [KPApartmentData.mem_filtration] at hg ⊢
  refine ⟨hg.1, ?_⟩
  by_cases hg1 : g = 1
  · subst hg1
    exact ((B.filtration x a r).one_mem).2
  rw [← B.coe_reflectionFunctional_apply hg.1 hg1 x] at hg ⊢
  have hu := WithTop.coe_le_coe.mp hg.2
  rw [WithTop.coe_le_coe]
  by_contra hlt
  rw [not_le] at hlt
  have hmem : B.reflectionFunctional a g x ∈ V := by
    refine ⟨⟨B.reflectionFunctional a g, ⟨g, hg.1, hg1, rfl, ?_⟩, rfl⟩, hlt⟩
    rw [abs_le]
    constructor
    · linarith [neg_abs_le r]
    · linarith [le_abs_self r]
  linarith [hsV _ hmem]

/-- Left continuity of the root-generated part of the constant-depth Moy–Prasad groups. -/
theorem sharpFiltration_exists_left_const (x : B.Apartment) (r : ℝ) :
    ∃ s < r, ∀ u : ℝ, s < u → u ≤ r →
      B.apartment.sharpFiltration x (fun _ => u) = B.apartment.sharpFiltration x (fun _ => r) := by
  classical
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  let := (B.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots B.i).fintype
  choose t ht hconst using fun a : relativeRoots B.i => B.filtration_exists_left_const x a r
  obtain ⟨s, hsr, -, hst⟩ := exists_lt_forall_le_of_finite (Set.finite_range t)
    (by rintro _ ⟨a, rfl⟩; exact ht a)
  refine ⟨s, hsr, fun u hsu hur => ?_⟩
  rw [B.apartment.sharpFiltration_eq_iSup, B.apartment.sharpFiltration_eq_iSup]
  exact iSup_congr fun a => hconst a u ((hst _ ⟨a, rfl⟩).trans_lt hsu) hur

end IntegerValuationBuildingData

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- **Left continuity of `G(K)_{x,r}`.** For every point `x` and depth `r > 0` there is `s < r`
with `G(K)_{x,u} = G(K)_{x,r}` for all `u ∈ (s, r]`, for the minimal congruent Moy–Prasad
groups. -/
theorem minimalCongruentMoyPrasad_exists_left_const (x : B.Apartment) {r : ℝ≥0} (hr : 0 < r) :
    ∃ s < r, ∀ u : ℝ≥0, s < u → u ≤ r →
      B.minimalCongruentMoyPrasad hT x u = B.minimalCongruentMoyPrasad hT x r := by
  obtain ⟨s₁, hs₁, h₁⟩ := minimalCongruentPoints_exists_left_const F (B.centralizerTorus hT) hT hr
  obtain ⟨s₂, hs₂, h₂⟩ := IntegerValuationBuildingData.sharpFiltration_exists_left_const B x r
  refine ⟨max s₁ ⟨max s₂ 0, le_max_right _ _⟩, max_lt hs₁ ?_, fun u hsu hur => ?_⟩
  · change max s₂ 0 < (r : ℝ)
    exact max_lt hs₂ (by exact_mod_cast hr)
  have hu₁ : s₁ < u := (le_max_left _ _).trans_lt hsu
  have hu₂ : s₂ < (u : ℝ) := by
    have h : max s₂ 0 < (u : ℝ) := (le_max_right s₁ _).trans_lt hsu
    exact (le_max_left _ _).trans_lt h
  change (B.minimalCongruentTorusFiltration hT u).map (rationalPoints.map B.centralizer.j) ⊔
      B.apartment.sharpFiltration x (fun _ => (u : ℝ)) =
    (B.minimalCongruentTorusFiltration hT r).map (rationalPoints.map B.centralizer.j) ⊔
      B.apartment.sharpFiltration x (fun _ => (r : ℝ))
  rw [h₂ u hu₂ (by exact_mod_cast hur)]
  unfold minimalCongruentTorusFiltration
  rw [h₁ u hu₁ hur]

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
