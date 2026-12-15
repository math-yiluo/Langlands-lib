import Langlands.Representation.RealReductive.CayleyLeviPositive
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup

/-! # Restriction of Harish-Chandra parameters to the compact Levi Cartan -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct Classical
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra}

open private trace_compactDirection_cartan from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "Z" => rankOneRootKernel α
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => P.wallLeviForm hh Q hQ
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ

local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ

/-- The embedding of the Levi Cartan into the compact inverse Cayley Cartan. -/
def wallLeviTangent : B →ₗ[ℝ] k := (T).comp (A).toLinearMap

local notation "J" => P.wallLeviTangent hh hα ht Q hQ

theorem wallLeviTangent_val (X : B) :
    (((J X : k) : R.lieAlgebra) : 𝔸) = ((X : Q.zeroLevi.lieAlgebra) : 𝔸) :=
  Q.coe_zeroLeviLieInclusion zeroLeviLieAlgebra X

theorem exp_wallLeviTangent (X : B) :
    R.exp (J X : R.lieAlgebra) = (Q.zeroLevi.exp (X : Q.zeroLevi.lieAlgebra) : G) := by
  apply R.toUnits_injective
  rw [← Q.zeroLevi_toUnits_apply, R.toUnits_exp, Q.zeroLevi.toUnits_exp,
    P.wallLeviTangent_val]

/-- The compact Cartan subgroup of the Levi maps into the compact inverse Cayley Cartan. -/
def wallLeviTorus : Q.zeroLevi.compactCartanSubgroup B →* R.compactCartanSubgroup k where
  toFun x := ⟨((x : Q.zeroLeviSubgroup) : G), by
    obtain ⟨X,hX⟩ := compactCartanExponential Q.zeroLevi B hB x
    rw [← hX, ← P.exp_wallLeviTangent hh hα ht Q hQ]
    exact R.cartanSlice_mem_compactCartanSubgroup k ht.1 (J X)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

include hα ht in
theorem isAnalyticallyIntegral_wallLeviForm {lam₀ : k →ₗ[ℝ] ℂ}
    (hi : R.IsAnalyticallyIntegral k lam₀) : Q.zeroLevi.IsAnalyticallyIntegral B (L lam₀) := by
  obtain ⟨χ,hχ,hd⟩ := hi
  let j := P.wallLeviTorus hh hα ht Q hQ
  have hc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨χ.comp j, hχ.comp hc, fun X x hx => ?_⟩
  rw [P.wallLeviForm_apply hh hα ht]
  apply hd (J X) (j x)
  change ((x : Q.zeroLeviSubgroup) : G) = R.exp (J X : R.lieAlgebra)
  rw [P.exp_wallLeviTangent, hx]

set_option maxHeartbeats 1300000 in
theorem corootVector_wallLeviForm {γ : k →ₗ[ℝ] ℂ} (hz : γ N = 0) :
    R.corootVector k γ = J (Q.zeroLevi.corootVector B (L γ)) := by
  let H := Q.zeroLevi.corootVector B (L γ)
  have hv : Q.zeroLevi.IsCorootVector B (L γ) H :=
    Q.zeroLevi.isCorootVector_corootVector _ (Q.zeroLevi.exists_isCorootVector (hB).2 _)
  have hT (z : Z) : R.negTraceFormDual k (J H) (T z) = (γ (T z)).im := by
    obtain ⟨X,rfl⟩ := (A).surjective z
    change R.negTraceFormDual k (J H) (J X) = _
    rw [R.negTraceFormDual_apply, P.wallLeviTangent_val, P.wallLeviTangent_val, hv,
      P.wallLeviForm_apply hh hα ht]
  have hn : R.negTraceFormDual k (J H) N = 0 := by
    rw [R.negTraceFormDual_apply, traceForm_comm]
    have he := trace_compactDirection_cartan P hh.1 (A H).val
    rw [R.lieAlgebraTraceForm_apply] at he
    exact (congrArg Neg.neg he).trans neg_zero
  apply R.corootVector_eq ht.2
  intro X
  change R.negTraceFormDual k (J H) X = _
  obtain ⟨⟨z,r⟩,rfl⟩ := (P.compactWallChart hh).surjective X
  change R.negTraceFormDual k (J H) (T z + r • N) = (γ (T z + r • N)).im
  rw [map_add, map_add, map_smul, map_smul, hz, hn, smul_zero, smul_zero, add_zero,
    add_zero, hT]

include ht hα in
theorem rootPairing_wallLeviForm (lam : k →ₗ[ℝ] ℂ) {γ : k →ₗ[ℝ] ℂ} (hz : γ N = 0) :
    Q.zeroLevi.rootPairing B (L lam) (L γ) = R.rootPairing k lam γ := by
  rw [rootPairing, rootPairing, P.corootVector_wallLeviForm hh hα ht Q hQ hz,
    P.wallLeviForm_apply hh hα ht]
  rfl
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "U" => wallOrthogonalRoots S β
local notation "Δ" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

include ht hα ha hg in
theorem isDominant_wallLeviForm (hd : R.IsDominant k Δ lam) :
    Q.zeroLevi.IsDominant B (V : Set (B →ₗ[ℝ] ℂ)) (L lam) := by
  intro δ hδ
  obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hδ
  obtain ⟨hm,hz⟩ := (P.mem_wallOrthogonalRoots_iff hh ht ha hg γ).mp hγ
  rw [P.rootPairing_wallLeviForm hh hα ht Q hQ lam hz]
  exact hd _ hm

include ht hα in
theorem isRegularParameter_wallLeviForm_iff :
    Q.zeroLevi.IsRegularParameter B (L lam) ↔
      ∀ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ → γ N = 0 → R.rootPairing k lam γ ≠ 0 := by
  have hb := P.wallLeviForm_bijOn hh hα ht Q hQ
  constructor
  · intro hreg γ hr hz
    rw [← P.rootPairing_wallLeviForm hh hα ht Q hQ lam hz]
    exact hreg _ (hb.mapsTo ⟨hr,hz⟩)
  · intro hreg δ hδ
    obtain ⟨γ,⟨hr,hz⟩,rfl⟩ := hb.surjOn hδ
    rw [P.rootPairing_wallLeviForm hh hα ht Q hQ lam hz]
    exact hreg _ hr hz

variable (hI : R.IsInnerType) (hs : β ∉ S) (hn : -β ∉ S)
  (ha' : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))

include hα ht ha hg hI hs hn ha' in
set_option maxHeartbeats 1300000 in
theorem wallLeviForm_residualWeight (lam : k →ₗ[ℝ] ℂ) :
    L (wallResidualWeight S β lam) = L lam - rho (V : Set (B →ₗ[ℝ] ℂ)) := by
  rw [← P.wallLeviForm_rho hh hα ht Q hQ ha hg, ← map_sub]
  ext X
  rw [P.wallLeviForm_apply hh hα ht, P.wallLeviForm_apply hh hα ht]
  apply wallResidualWeight_apply_of_zero hI ht hs hn ha ha'
  have he := P.eq_inverseCayleyRoot_of_generator hh ht
    (IsPositiveSystem.isRoot R _ ha (show β ∈ Δ from Finset.mem_insert_self _ _)) hg
  rw [he, P.inverseCayleyRoot_apply hh.1 (T (A X)) (A X).val 0 (by rw [zero_smul,add_zero]; rfl)]
  simp

include hα ht ha hg hI hs hn ha' in
set_option maxHeartbeats 1300000 in
/-- The adjacent systems give a Harish-Chandra parameter for the norm-one Levi. -/
theorem isHarishChandraParameter_wallLeviForm
    (hl : R.IsHarishChandraParameter k lam) (hd : R.IsDominant k Δ lam) :
    Q.zeroLevi.IsHarishChandraParameter B (L lam) := by
  refine ⟨_, P.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ ha hg,
    P.isDominant_wallLeviForm hh hα ht Q hQ ha hg hd, ?_⟩
  rw [← P.wallLeviForm_residualWeight hh hα ht Q hQ ha hg hI hs hn ha']
  exact P.isAnalyticallyIntegral_wallLeviForm hh hα ht Q hQ
    (isAnalyticallyIntegral_wallResidualWeight ht ha hl)

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
