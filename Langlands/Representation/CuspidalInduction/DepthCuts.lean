import Langlands.Representation.CuspidalInduction.ChartData
import Langlands.Geometry.Building.ChamberFiltration
/-! Depth cuts in the reduced apartment use every extended affine root,
including both gradients in a multipliable direction. The sign of the
shifted functional decides both root filtrations at the given depth. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem

def cuts (D : ParahoricBuildingData G) (L : List ℝ≥0) :
    Set (D.Apartment →ᵃ[ℝ] ℝ) :=
  {f | ∃ r ∈ L, ∃ ψ ∈ D.apartment.extendedAffineRoots,
    f = ψ - AffineMap.const ℝ _ (r : ℝ)}

variable {L M : List ℝ≥0} {x y : D.Apartment} {r : ℝ≥0}

theorem cuts_mono (sub : L ⊆ M) : cuts D L ⊆ cuts D M := by
  rintro _ ⟨s,hs,ψ,hψ,rfl⟩
  exact ⟨s,sub hs,ψ,hψ,rfl⟩

theorem cut_sign (hr : r ∈ L) (rel : facetRel (cuts D L) x y)
    {ψ : D.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ D.apartment.extendedAffineRoots) :
    SignType.sign (ψ x - r) = SignType.sign (ψ y - r) :=
  rel (ψ - AffineMap.const ℝ _ (r : ℝ)) ⟨r,hr,ψ,hψ,rfl⟩

theorem root_tests (hr : r ∈ L) (rel : facetRel (cuts D L) x y)
    (a : relativeRoots D.i) {g : rationalPoints G} (hg : g ∈ rootGroupPoints D.i a.val) :
    let t := ((r : ℝ) : WithTop ℝ)
    (t ≤ x.val a.val g ↔ t ≤ y.val a.val g) ∧
      (t < x.val a.val g ↔ t < y.val a.val g) := by
  dsimp only
  by_cases e : g = 1
  · rw [(x.isValuation.eq_top_iff a.val a.property g hg).2 e,
      (y.isValuation.eq_top_iff a.val a.property g hg).2 e]
    exact ⟨Iff.rfl,Iff.rfl⟩
  obtain ⟨ψ,hψ,_,v⟩ := D.apartment.exists_extendedAffineRoot_of_ne_one x a.property hg e
  have s := cut_sign hr rel hψ
  rw [v,v]
  constructor
  · rw [WithTop.coe_le_coe,WithTop.coe_le_coe,← sub_nonneg,← sub_nonneg (a := ψ y) (b := (r:ℝ)),
      ← sign_nonneg_iff,← sign_nonneg_iff (a := ψ y - (r:ℝ)),s]
  · rw [WithTop.coe_lt_coe,WithTop.coe_lt_coe,← sub_pos,← sub_pos (a := ψ y) (b := (r:ℝ)),
      ← sign_eq_one_iff,← sign_eq_one_iff (a := ψ y - (r:ℝ)),s]

theorem root_const (hr : r ∈ L) (rel : facetRel (cuts D L) x y)
    (a : relativeRoots D.i) :
    D.apartment.filtration x a.val r = D.apartment.filtration y a.val r ∧
    D.apartment.filtrationPlus x a.val r = D.apartment.filtrationPlus y a.val r := by
  constructor
  · ext g
    simp only [KPApartmentData.mem_filtration]
    exact and_congr_right fun hg => (root_tests hr rel a hg).1
  · ext g
    simp only [KPApartmentData.mem_filtrationPlus]
    exact and_congr_right fun hg => (root_tests hr rel a hg).2

end CuspidalInduction.RootMotion.Actual
