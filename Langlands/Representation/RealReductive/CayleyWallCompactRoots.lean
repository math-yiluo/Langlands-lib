import Langlands.Representation.RealReductive.CayleyWallLeviLimit
import Langlands.Representation.RealReductive.CompactCartanKRootBasis

/-! # Regularity on compact roots descends through a wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical TensorProduct Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 1600000

namespace RealReductiveGroup
variable {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}

/-- A compact weight on a subspace of a compact Cartan extends to a compact
root if the weight is nonzero. -/
theorem exists_compactRoot_of_compactEigenvector (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) {B : Type*} [AddCommGroup B] [Module ℝ B]
    (J : B →ₗ[ℝ] t) {γ : B →ₗ[ℝ] ℂ} (hg : γ ≠ 0) {y : R.complexLieAlgebra}
    (hy : y ∈ R.kAlgebra) (hne : y ≠ 0)
    (h : ∀ X, ⁅(1 : ℂ) ⊗ₜ[ℝ] (J X : R.lieAlgebra), y⁆ = γ X • y) :
    ∃ η : t →ₗ[ℝ] ℂ, R.IsCompactRoot t η ∧ η.comp J = γ := by
  obtain ⟨X₀,hX₀,hpos⟩ := hΔ
  obtain ⟨S,α,_,hb,_,_⟩ := R.exists_sortedWeightBasis_kAlgebra ht X₀ hX₀ hpos
  let z : R.kAlgebra := ⟨y,hy⟩
  have hz : S.b.repr z ≠ 0 := (map_ne_zero_iff _ S.b.repr.injective).mpr
    (fun he => hne (congrArg Subtype.val he))
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hz
  change S.b.repr z i ≠ 0 at hi
  have he : (α i).comp J = γ := by
    ext1 X
    let H : R.kAlgebra := ⟨(1 : ℂ) ⊗ₜ[ℝ] (J X : R.lieAlgebra),
      Submodule.tmul_mem_baseChange_of_mem _ (ht.2 (J X).property)⟩
    let d := LieAlgebra.ad ℂ R.kAlgebra H
    have hz' : d z = γ X • z := Subtype.ext (h X)
    have hb' (j) : d (S.b j) = α j (J X) • S.b j := Subtype.ext ((R.mem_rootSpace t).mp (hb j) (J X))
    have hc : (S.b.coord i).comp d = α i (J X) • S.b.coord i := by
      apply S.b.ext
      intro j
      rw [LinearMap.comp_apply, hb', map_smul, LinearMap.smul_apply]
      by_cases hj : j = i
      · rw [hj]
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hj]
    have hx := LinearMap.congr_fun hc z
    rw [LinearMap.comp_apply, hz', map_smul, LinearMap.smul_apply] at hx
    exact mul_right_cancel₀ hi hx.symm
  have hn : α i ≠ 0 := fun hn => hg (by rw [← he,hn,LinearMap.zero_comp])
  have hb₀ : (S.b i : R.complexLieAlgebra) ≠ 0 := fun h => S.b.ne_zero i (Subtype.ext h)
  exact ⟨α i,(R.isCompactRoot_iff_mem_kAlgebra_of_rootVector ht hn (hb i) hb₀).mpr (S.b i).property,he⟩
end RealReductiveGroup

namespace ParabolicPair
variable (Q : ParabolicPair R)

/-- Every compact root of the zero Levi is obtained by restricting a compact
ambient root along the indicated Cartan inclusion. -/
def LiftsCompactRoots {B : LieSubalgebra ℝ Q.zeroLevi.lieAlgebra}
    {t : LieSubalgebra ℝ R.lieAlgebra} (J : B →ₗ[ℝ] t) : Prop :=
  ∀ γ, Q.zeroLevi.IsCompactRoot B γ → ∃ η, R.IsCompactRoot t η ∧ η.comp J = γ

theorem zeroLeviComplexInclusion_mem_kAlgebra {y : Q.zeroLevi.complexLieAlgebra}
    (hy : y ∈ Q.zeroLevi.kAlgebra) :
    Q.zeroLeviComplexInclusion RealReductive.zeroLeviLieAlgebra y ∈ R.kAlgebra := by
  change y ∈ Q.zeroLevi.kAlgebra.toSubmodule at hy
  rw [Q.zeroLevi.kAlgebra_toSubmodule_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨X,hX,rfl⟩ := h
    change (1 : ℂ) ⊗ₜ[ℝ] Q.zeroLeviLieHomInclusion RealReductive.zeroLeviLieAlgebra X ∈ R.kAlgebra
    apply Submodule.tmul_mem_baseChange_of_mem
    apply R.mem_realKAlgebra.mpr
    rw [Q.coe_zeroLeviLieInclusion]
    exact hX
  | zero => rw [map_zero]; exact R.kAlgebra.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact R.kAlgebra.add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact R.kAlgebra.smul_mem a hx

theorem liftsCompactRoots {B : LieSubalgebra ℝ Q.zeroLevi.lieAlgebra}
    {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (J : B →ₗ[ℝ] t)
    (hJ : ∀ X, ((J X : R.lieAlgebra) : A) = ((X : Q.zeroLevi.lieAlgebra) : A)) :
    Q.LiftsCompactRoots J := by
  intro γ hγ
  obtain ⟨y,hy,hne⟩ := (Submodule.ne_bot_iff _).mp hγ.1.2
  apply RealReductiveGroup.exists_compactRoot_of_compactEigenvector ht hΔ J hγ.1.1
    (Q.zeroLeviComplexInclusion_mem_kAlgebra (hγ.2 hy))
    ((map_ne_zero_iff _ (Q.zeroLeviComplexInclusion_injective RealReductive.zeroLeviLieAlgebra)).mpr hne)
  intro X
  have he : (J X : R.lieAlgebra) = Q.zeroLeviLieHomInclusion RealReductive.zeroLeviLieAlgebra X :=
    Subtype.ext ((hJ X).trans (Q.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra X).symm)
  rw [he, ← Q.zeroLeviComplexInclusion_tmul, ← Q.zeroLeviComplexInclusion_lie,
    (Q.zeroLevi.mem_rootSpace B).mp hy, map_smul]
end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {Δ : Set (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => C.wallLeviForm hh Q hQ
local notation "J" => C.wallLeviTangent hh hα ht Q hQ
local notation "D" => Q.zeroLevi.identityComponent
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ

include hα ht in
theorem isRegularOnCompactRoots_wallLeviForm (hΔ : R.IsPositiveSystem T Δ)
    (hl : lam N = 0) (hr : R.IsRegularOnCompactRoots lam) : Q.zeroLevi.IsRegularOnCompactRoots (L lam) := by
  intro γ hγ
  obtain ⟨η,hη,rfl⟩ := Q.liftsCompactRoots ht hΔ J (C.wallLeviTangent_val hh hα ht Q hQ) γ hγ
  rw [Q.zeroLevi.rootPairing_eq_im_apply_corootVector B (And.left hB), LinearMap.comp_apply,
    ← C.corootVector_wallLeviForm hh hα ht Q hQ hl,
    ← R.rootPairing_eq_im_apply_corootVector T ht.1]
  exact hr _ hη

variable [ConnectedSpace G]
open private zero_normal_of_pairing from Langlands.Representation.RealReductive.CayleyWallCoefficientTranslation
include hα ht in
theorem isRegularOnCompactRoots_wallLeviConnectedParameter (hΔ : R.IsPositiveSystem T Δ)
    (hz : R.rootPairing T lam β = 0) (hi : R.IsAnalyticallyIntegral T (lam - rho Δ))
    (hr : R.IsRegularOnCompactRoots lam) :
    (D).IsRegularOnCompactRoots (C.wallLeviConnectedParameter hh Q hQ lam) := by
  have hl := zero_normal_of_pairing C hh ht (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi) hz
  have hreg := C.isRegularOnCompactRoots_wallLeviForm hh hα ht Q hQ hΔ hl hr
  intro γ hγ
  obtain ⟨η,rfl⟩ := (Q.zeroLevi.identityComponentCartanFormEquiv B).surjective γ
  unfold wallLeviConnectedParameter
  rw [Q.zeroLevi.rootPairing_identityComponentCartanFormEquiv B (And.left hB)]
  exact hreg _ ((Q.zeroLevi.isCompactRoot_identityComponentCartanFormEquiv_iff B η).mp hγ)

attribute [local instance] connectedComponentNormal wallLeviExtension_normal
attribute [local irreducible] ParabolicPair.normalizedInduction
variable [MeasurableSpace G] [BorelSpace G]
  [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
local notation "Δ₀" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))

include hα in
/-- Compact regularity of the ambient parameter suffices to realize both
adjacent limits by induction from a unitary wall coefficient. -/
theorem exists_adjacentSum_of_regularOnCompactRoots
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ₀) (hs : IsSimpleRoot Δ₀ β)
    (hβ : β ∉ S) (hd : R.IsDominant T Δ₀ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ₀)) (hr : R.IsRegularOnCompactRoots lam) :
    ∃ τ : HilbertRepresentation.{v,max u v w} Q.zeroLeviSubgroup, C.IsWallLeviLimit hh ht Q hQ S lam τ ∧
      τ.IsUnitary ∧ IsAdmissibleLC τ.action Q.zeroLevi.maximalCompact ∧
      ∃ δ₁ δ₂ : HilbertRepresentation.{v,max u v w} G, IsAdjacentLimitSum (Q.normalizedInduction τ 0) δ₁ δ₂ ∧
        R.IsLimitOfDiscreteSeries T lam Δ₀ δ₁ ∧ R.IsLimitOfDiscreteSeries T lam (reversePositiveRoot Δ₀ β) δ₂ ∧
        (R.IsFineLimit δ₁ ∧ δ₁.IsUnitary) ∧ (R.IsFineLimit δ₂ ∧ δ₂.IsUnitary) := by
  have hr' := C.isRegularOnCompactRoots_wallLeviConnectedParameter hh hα ht Q hQ hΔ hz hi hr
  exact C.exists_adjacentSum_wallLeviLimit hh ht Q hQ hα hR hΔ hs hβ hd hz hi hr (hr'.nondegenerate _)

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
