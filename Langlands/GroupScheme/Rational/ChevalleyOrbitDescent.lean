import Langlands.GroupScheme.Rational.ChevalleyOrbitLifts

/-! # Height descent by Galois-invariant orbit lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry RootPairing
open scoped BigOperators CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

open LinearAlgebra.RootDatumPairedPaths SplitExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G)

local notation "D" => P.pinning.rootDatum
local notation "b" => P.pinning.base
local notation "J" => P.pinning.rootIndex
local notation "X" => characterLattice P.pinning.torus
local notation "Γ" => (K ≃ₐ[k] K)
local notation "partnerOf" => partner P.action

private local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono

private def rootTrace (α : J) : (D).rootSpan ℤ :=
  ∑ σ : Γ, (D).rootSpanMem ℤ (P.rootIndexAction σ α)

private theorem rootSpanHeight_rootTrace (α : J) :
    rootSpanHeight b (P.rootTrace α) = (Fintype.card Γ : ℤ) * (b).height α := by
  simp [rootTrace, map_sum, rootSpanHeight_root, P.height_rootIndexAction]

private theorem exists_coroot'_rootTrace_pos {α : J} (hα : (b).IsPos α) :
    ∃ a : (b).support, 0 < (D).coroot' a (P.rootTrace α : X) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  choose c hc hnonneg using fun σ : Γ =>
    let ⟨c, hc, _, hp⟩ := root_eq_sum_simple_coeff b (P.rootIndexAction σ α)
    Exists.intro c (And.intro hc (hp ((P.isPos_rootIndexAction_iff σ α).mpr hα)))
  have hv : (P.rootTrace α : X) = ∑ a : (b).support, (∑ σ : Γ, c σ a) • (D).root a := by
    simp only [rootTrace, AddSubmonoidClass.coe_finsetSum]
    simp_rw [hc, Finset.sum_smul]
    exact Finset.sum_comm
  have hp : 0 < rootSpanHeight b (P.rootTrace α) := by
    rw [P.rootSpanHeight_rootTrace]
    exact mul_pos (Int.natCast_pos.mpr Fintype.card_pos) hα
  have hv₀ : (P.rootTrace α : X) ≠ 0 := by
    intro h
    have hz : P.rootTrace α = 0 := Subtype.ext h
    rw [hz, map_zero] at hp
    exact (lt_irrefl _ hp)
  exact exists_positive_pairing_of_sum b _ _ (fun a =>
    Finset.sum_nonneg fun σ _ => hnonneg σ a) hv hv₀

private theorem coroot'_rootTrace_galois (τ : Γ) (α β : J) :
    (D).coroot' (P.rootIndexAction τ β) (P.rootTrace α : X) =
      (D).coroot' β (P.rootTrace α : X) := by
  simp only [rootTrace, AddSubmonoidClass.coe_finsetSum, map_sum, root_coroot'_eq_pairing]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => (D).pairing (P.rootIndexAction σ α)
    (P.rootIndexAction τ β))]
  change ∑ σ : Γ, (D).pairing (P.rootIndexAction (τ * σ) α) (P.rootIndexAction τ β) = _
  simp only [map_mul, Equiv.Perm.mul_apply, P.rootIndexAction_pairing]

private theorem coroot'_rootTrace_simple_orbit {α : J} {a c : (b).support}
    (hc : ∃ σ, P.action σ a = c) :
    (D).coroot' c (P.rootTrace α : X) = (D).coroot' a (P.rootTrace α : X) := by
  obtain ⟨σ, rfl⟩ := hc
  rw [← P.rootIndexAction_simple, P.coroot'_rootTrace_galois]

private theorem coroot'_simpleBlockRoot_rootTrace_pos {α : J} {a : (b).support}
    (ha : 0 < (D).coroot' a (P.rootTrace α : X)) (B : P.orbitBlocks a) :
    0 < (D).coroot' (P.simpleBlockRoot (P.orbitBlockRep B)) (P.rootTrace α : X) := by
  let c := P.orbitBlockRep B
  have hc : 0 < (D).coroot' c (P.rootTrace α : X) := by
    rw [P.coroot'_rootTrace_simple_orbit (P.orbitBlockRep_in_orbit B)]
    exact ha
  by_cases hp : partnerOf c = c
  · rw [P.simpleBlockRoot_of_eq hp]
    exact hc
  · change 0 < (D).toLinearMap (P.rootTrace α : X) ((D).coroot (P.simpleBlockRoot c))
    rw [P.coroot_simpleBlockRoot_of_ne hp, map_add]
    exact add_pos hc (by
      rw [← LinearMap.flip_apply, P.coroot'_rootTrace_simple_orbit (P.exists_action_eq_partnerOf c)]
      exact hc)

omit [FiniteDimensional k K] in
private theorem height_simpleBlockRoot_pos (a : (b).support) :
    0 < (b).height (P.simpleBlockRoot a) := by
  have h (c : (b).support) : (b).height c = 1 := (b).height_one_of_mem_support c.property
  by_cases ha : partnerOf a = a
  · rw [P.simpleBlockRoot_of_eq ha, h]
    exact Int.one_pos
  · rw [(b).height_add (P.root_simpleBlockRoot_of_ne ha), h, h]
    norm_num

private theorem rootTrace_normalizerRootPerm (n : normalizerPoints P.pinning.inclusion)
    (hn : ∀ σ : Γ, P.pinningNormalizerGaloisAut σ n = n) (α : J) :
    (P.rootTrace (P.pinning.normalizerRootPerm n α) : X) =
      weylAction P.pinning.inclusion n (P.rootTrace α : X) := by
  let w := (weylAction P.pinning.inclusion n).toLinearMap
  simp only [rootTrace, AddSubmonoidClass.coe_finsetSum]
  change _ = w (∑ σ : Γ, (D).root (P.rootIndexAction σ α))
  rw [map_sum w]
  apply Finset.sum_congr rfl
  intro σ _
  change _ = weylAction P.pinning.inclusion n ((D).root (P.rootIndexAction σ α))
  rw [← P.pinning.root_normalizerRootPerm, ← P.normalizerRootPerm_galois, hn]

private theorem height_orbitLift_lt {α : J} {a : (b).support}
    (ha : 0 < (D).coroot' a (P.rootTrace α : X)) :
    (b).height (P.pinning.normalizerRootPerm (P.orbitLift a) α) < (b).height α := by
  classical
  let β := P.pinning.normalizerRootPerm (P.orbitLift a) α
  let r (B : P.orbitBlocks a) := P.simpleBlockRoot (P.orbitBlockRep B)
  have hv : P.rootTrace β = P.rootTrace α - ∑ B : P.orbitBlocks a,
      (D).coroot' (r B) (P.rootTrace α : X) • (D).rootSpanMem ℤ (r B) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
    exact (P.rootTrace_normalizerRootPerm (P.orbitLift a) (fun σ => P.orbitLift_galois σ a) α).trans
      (P.weylAction_orbitLift_apply a _)
  have hp : ∑ B : P.orbitBlocks a, (D).coroot' (r B) (P.rootTrace α : X) * (b).height (r B) > 0 := by
    apply Finset.sum_pos
    · exact fun B _ => mul_pos (P.coroot'_simpleBlockRoot_rootTrace_pos ha B)
        (P.height_simpleBlockRoot_pos _)
    · obtain ⟨B, hB⟩ := P.orbitBlocks_nonempty a
      exact ⟨⟨B, hB⟩, Finset.mem_univ _⟩
  have hh := congrArg (rootSpanHeight b) hv
  simp only [map_sub, map_sum, map_zsmul, rootSpanHeight_root, P.rootSpanHeight_rootTrace,
    zsmul_eq_mul] at hh
  have hlt : (Fintype.card Γ : ℤ) * (b).height β < (Fintype.card Γ : ℤ) * (b).height α := by
    rw [hh]
    exact sub_lt_self _ hp
  exact lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)

/-- Every positive root can be carried to a simple root or an adjacent-pair sum by a
Galois-fixed element of the pinned Tits subgroup. -/
theorem exists_fixed_titsNormalizer_simpleBlockRoot (α : J) (hα : (b).IsPos α) :
    ∃ n : normalizerPoints P.pinning.inclusion, n ∈ P.pinning.titsNormalizer ∧
      (∀ σ : Γ, P.pinningNormalizerGaloisAut σ n = n) ∧
      ∃ a : (b).support, P.pinning.normalizerRootPerm n α = a ∨
        P.pinning.normalizerRootPerm n α = P.simpleBlockRoot a := by
  induction hm : ((b).height α).toNat using Nat.strong_induction_on generalizing α with
  | h m ih =>
      obtain ⟨a, ha⟩ := P.exists_coroot'_rootTrace_pos hα
      let β := P.pinning.normalizerRootPerm (P.orbitLift a) α
      by_cases hβ : (b).IsPos β
      · have hh := P.height_orbitLift_lt ha
        have hβlt : ((b).height β).toNat < m := by
          change (b).height β < (b).height α at hh
          have hα₀ : 0 < (b).height α := hα
          have hβ₀ : 0 < (b).height β := hβ
          omega
        obtain ⟨n, hn, hfixed, c, hc⟩ := ih _ hβlt β hβ rfl
        refine ⟨n * P.orbitLift a, P.pinning.titsNormalizer.mul_mem hn
          (P.orbitLift_mem_titsNormalizer a), fun σ => ?_, c, ?_⟩
        · rw [map_mul, hfixed, P.orbitLift_galois]
        · simpa only [map_mul, Equiv.Perm.mul_apply] using hc
      · obtain ⟨c, hc⟩ := P.signChange_orbitLift a hα hβ
        exact ⟨1, P.pinning.titsNormalizer.one_mem, fun σ => map_one _, c, by simpa using hc⟩

end Langlands.GroupScheme.GaloisCompatiblePinningData
