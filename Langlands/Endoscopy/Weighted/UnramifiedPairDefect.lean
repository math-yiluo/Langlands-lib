import Langlands.Endoscopy.Weighted.SingleRootDefect
import Langlands.Endoscopy.Weighted.UnramifiedToralLattice
import Langlands.Endoscopy.Weighted.BaseIntegralSupport

/-! # Descent at a single unramified pair of roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
    {d : ℝ} {n : ℤ}
local notation "L" => inertiaFixedField F
local notation "K" => SeparableClosure F
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

namespace LocalLevi.ToralModel

/-- A diagonalizer over the inertia fixed field whose target is integral and
whose geometric defects have the prescribed exceptional coroot factor. -/
def PairDiagonalization (A : C.ToralModel) (x : Space C.M)
    (Z : ToralPoint D (SeparableClosure F)) (i : D.I) : Prop :=
  ∃ (g : rationalPoints (baseChanged F (L) C.M)) (z : RegularCartan C.P.toSplitPinning)
      (a : C.P.toSplitPinning.rootIndex),
    C.Diagonalizes x Z (towerPoint K C.M g) ∧
    g • RationalLie.extend (L) x ∈ unramifiedLattice A.levi ∧
    z.x = C.L.coordinates Z ∧ C.PositiveException z (Z (D.datum.root i)) a ∧
    ∀ σ : Gal(K/F), (C.exceptionalFactor a (z.value a) σ)⁻¹ *
      (towerPoint K C.M g * (σ • towerPoint K C.M g)⁻¹) ∈ modelPoints A.levi

variable {A : C.ToralModel} {x : Space C.M}

theorem PairDiagonalization.finite (hd : A.PairDiagonalization x Z i)
    (hr : ToralRegular Z) {y : Space C.M} (hy : GeometricConjugate x y) :
    C.FiniteDiagonalization y Z := by
  obtain ⟨g, _, _, hg, -⟩ := hd
  exact (A.finiteDiagonalization hg).of_geometric hr hy

/-- If the exceptional root value is fixed, every defect is integral. -/
theorem PairDiagonalization.of_square (hd : A.PairDiagonalization x Z i)
    (r : ToralPoint.RootSquare F Z i n) (hs : IsSquare r.value) :
    A.UnramifiedDiagonalization x Z := by
  obtain ⟨g, z, a, hg, ht, -, ha, hc⟩ := hd
  refine ⟨g, hg, ht, fun σ => ?_⟩
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K σ
  change g * (rationalConjugate F (L) C.M (τ.restrictNormal (L)) g)⁻¹ ∈ _
  rw [← towerPoint_mem_modelPoints_iff, map_mul, map_inv, towerPoint_restrictNormal]
  have hf : τ (z.value a : K) = (z.value a : K) := by
    rcases ha.value with h | h <;> rw [h] <;> simp only [map_neg, r.isSquare_iff.mp hs τ]
  have h := hc τ
  rwa [exceptionalFactor, ite_eq_left hf, inv_one, one_mul] at h

end LocalLevi.ToralModel

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem pairDiagonalization (h : U.Integral) (A : C.ToralModel) (hz : toralOrbit S Z = b.val)
    (hb : b.Integral) (hu : ∀ x, Z x ∈ inertiaFixedField F) (ht : ToralPoint.OnePair F Z S i d) :
    A.PairDiagonalization (U.y b) Z i := by
  obtain ⟨x, z, a, hx, he, ha, hi, hc⟩ := U.singleRootDefect h A hz ht
  obtain ⟨g, hg⟩ := exists_unramified_towerPoint (x := x) fun τ hτ =>
    hi τ hτ fun j => (mem_inertiaFixedField_iff F _).mp (hu j) τ hτ
  subst x
  exact ⟨g, z, a, hx, A.diagonal_mem hx ((b.integral_iff hz).mp hb), he, ha, hc⟩

/-- Read membership of the distinguished class using the original pinned point. -/
theorem distinguished_mem_iff (h : U.Normalized) (A : C.ToralModel) (b : RegularParameter π ρ S) :
    U.distinguished b ∈ U.baseSupport h b ↔ ∃ g : rationalPoints C.M,
      g • U.y b ∈ lattice A.levi := by
  rw [U.mem_baseSupport_iff h b _ A.levi A.inclusion A.closed]
  let t : Transporter (Points K C.M) (GeometricLie.extend K C.M (U.y b)) :=
    ⟨1, by rw [one_smul]; exact (GeometricLie.extend K C.M (U.y b)).property⟩
  have ht : GeometricLie.endpoint K C.M (U.y b) t = U.y b := by
    apply (fixedEquiv K C.M).injective
    apply Subtype.ext
    exact (GeometricLie.extend_endpoint K C.M (U.y b) t).trans (one_smul _ _)
  obtain ⟨m, hm⟩ := (rationalClass_eq_iff K C.M (U.y b) ((U.orbit b).A.repr (U.distinguished b)) t).mp
    ((U.orbit b).A.class_repr (U.distinguished b))
  rw [ht] at hm
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹ * m, by rw [mul_smul, hm]; exact hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨(g * m⁻¹)⁻¹, by rw [inv_inv, ← hm, mul_smul, inv_smul_smul]; exact hg⟩

theorem distinguished_mem_of_square (h : U.Normalized) (hz : toralOrbit S Z = b.val)
    (hb : b.Integral) (hu : ∀ x, Z x ∈ inertiaFixedField F) (ht : ToralPoint.OnePair F Z S i d)
    (r : ToralPoint.RootSquare F Z i n) (hs : IsSquare r.value) :
    U.distinguished b ∈ U.baseSupport h b := by
  obtain ⟨A⟩ := C.exists_toralModel h.integral.pinning
  obtain ⟨g, -, hg, hc⟩ := (U.pairDiagonalization h.integral A hz hb hu ht).of_square r hs
  exact (U.distinguished_mem_iff h A b).mpr
    (exists_integral_of_defect A.levi A.reductive (U.y b) g hg hc)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
