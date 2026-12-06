import Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergProof
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.QuasiSplitSimplyConnectedRootGenerationProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # The `SL₂` of a root of a simply connected group of rank one is the whole group

This module proves `SplitK2Cover.RankOneRootSL2HomBijectiveStatement`: if `π ≫ d` is an
isomorphism and the pinning of the cover has exactly two roots, then `rootSL2Hom q M α` is
bijective for every root `α`.

* The coroots span the cocharacter lattice, so a character pairs to `1` with the coroot
  of the positive root. `PinnedRankOne.rootRankOne_injective` then gives injectivity
  for that root. For its opposite, `rootRankOne_opposite_of_isPos` gives injectivity
  by precomposing with the involution `sl2Swap`.
* Surjectivity: the rational points of the root subgroups generate the group of rational
  points of a quasi-split simply connected group, and in rank one those root subgroups are the
  images of the two unitriangular subgroups of `SL₂`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.RankOneRootSL2

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

section Chevalley

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k)

/-- If some character pairs to `1` with the coroot of `α`, the rank-one homomorphism of `α` is
injective. -/
theorem rootRankOne_injective (α : J) {ξ : X} (hξ : P.toLinearMap ξ (P.coroot α) = 1) :
    Function.Injective (M.rootRankOne α) := by
  classical
  by_cases hpos : b.IsPos α
  · exact PinnedRankOne.rootRankOne_injective D.toChevalleyData M hpos hξ
  have hopp : b.IsPos (negIndex P α) := (RootPairing.Base.IsPos.neg_iff_not b α).mpr hpos
  have hcoroot : P.coroot (negIndex P α) = -P.coroot α :=
    (RootPairing.coroot_eq_neg_iff P).mpr rfl
  have hξopp : P.toLinearMap (-ξ) (P.coroot (negIndex P α)) = 1 := by
    simpa only [hcoroot, map_neg, LinearMap.neg_apply, neg_neg] using hξ
  have hswap : Function.Involutive (sl2Swap (R := k)) := by
    intro g
    apply Subtype.ext
    rw [coe_sl2Swap, coe_sl2Swap]
    calc
      _ = (swapMat * swapMat) * (g : Matrix (Fin 2) (Fin 2) k) * (swapMat * swapMat) := by
        simp only [mul_assoc]
      _ = _ := by rw [swapMat_mul_self, one_mul, mul_one]
  rw [← negIndex_negIndex P α, M.rootRankOne_opposite_of_isPos hopp]
  exact (PinnedRankOne.rootRankOne_injective D.toChevalleyData M hopp hξopp).comp hswap.injective

end Chevalley

section RootDatum

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum J X Y)

/-- With exactly two roots and coroots spanning the cocharacter lattice, some character pairs
to `1` with the coroot of a given root. -/
theorem exists_pairing_coroot_eq_one (hspan : P.corootSpan ℤ = ⊤) (hJ : Nat.card J = 2) (α : J) :
    ∃ ξ : X, P.toLinearMap ξ (P.coroot α) = 1 := by
  obtain ⟨β, -, huniq⟩ := (Nat.card_eq_two_iff' α).mp hJ
  have hne : negIndex P α ≠ α := fun h => (P.ne_neg (i := α)) h.symm
  have hcases (j : J) : j = α ∨ j = negIndex P α := by
    by_cases hj : j = α
    · exact Or.inl hj
    · exact Or.inr ((huniq j hj).trans (huniq _ hne).symm)
  have hneg : P.coroot (negIndex P α) = -P.coroot α :=
    (RootPairing.coroot_eq_neg_iff P).mpr rfl
  let f : ℤ →ₗ[ℤ] Y := LinearMap.toSpanSingleton ℤ Y (P.coroot α)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    have h2 := congrArg (P.toLinearMap (P.root α)) hn
    rw [LinearMap.toSpanSingleton_apply, map_zsmul, map_zero, P.root_coroot_two, smul_eq_mul] at h2
    omega
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, eq_top_iff, ← hspan,
      RootPairing.corootSpan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain hj | hj := hcases j
    · rw [hj]
      exact Submodule.mem_span_singleton_self _
    · rw [hj, hneg]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  let e : ℤ ≃ₗ[ℤ] Y := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  obtain ⟨ξ, hξ⟩ := P.toPerfPair.surjective (e.symm : Y →ₗ[ℤ] ℤ)
  refine ⟨ξ, ?_⟩
  rw [show P.toLinearMap ξ (P.coroot α) = (e.symm : Y →ₗ[ℤ] ℤ) (P.coroot α) from
    LinearMap.congr_fun hξ _]
  apply e.injective
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  change P.coroot α = f 1
  rw [LinearMap.toSpanSingleton_apply, one_smul]

end RootDatum

section Pinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2

private local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

private local instance : p.rootDatum.IsReduced := p.isReduced

variable {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)

private local instance : IsAffineHom M.H.X.hom := M.affine
private local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
private local instance : Smooth M.H.X.hom := M.smooth

/-- **The rank-one homomorphism of a root of a pinned simply connected group with two roots is
bijective onto the rational points.** -/
theorem pinned_rootRankOne_bijective (hsc : IsSimplyConnected G)
    (hcard : Nat.card p.rootIndex = 2) (α : p.rootIndex) :
    Function.Bijective
      ((rationalPoints.map (p.chevalleyIso M).groupIso.hom).comp (M.rootRankOne α)) := by
  classical
  have hspan : p.rootDatum.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  obtain ⟨ξ, hξ⟩ := exists_pairing_coroot_eq_one p.rootDatum hspan hcard α
  have hne : negIndex p.rootDatum α ≠ α := fun h => (p.rootDatum.ne_neg (i := α)) h.symm
  obtain ⟨β, -, huniq⟩ := (Nat.card_eq_two_iff' α).mp hcard
  have hcases (j : p.rootIndex) : j = α ∨ j = negIndex p.rootDatum α := by
    by_cases hj : j = α
    · exact Or.inl hj
    · exact Or.inr ((huniq j hj).trans (huniq _ hne).symm)
  refine ⟨(rationalPoints.mapEquiv (p.chevalleyIso M).groupIso).injective.comp
    (rootRankOne_injective D M α hξ), ?_⟩
  let F := (rationalPoints.map (p.chevalleyIso M).groupIso.hom).comp (M.rootRankOne α)
  have hgen : relativeRootGeneratedSubgroup p.inclusion = ⊤ :=
    quasiSplitSimplyConnectedRootGenerationStatement_proof k G hsc p.isQuasiSplit p.torus
      p.inclusion (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
  have hle : relativeRootGeneratedSubgroup p.inclusion ≤ F.range := by
    apply (relativeRootGeneratedSubgroup_le_iff p.inclusion F.range).mpr
    intro r hr y hy
    rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hr
    obtain ⟨j, rfl⟩ := hr
    obtain ⟨s, hs⟩ := (p.chevalleyRootCoordEquiv M j).surjective ⟨y, hy⟩
    have hy' : y = rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.rootPt j s.toAdd) := by
      rw [← p.chevalleyRootCoordEquiv_apply, ofAdd_toAdd, hs]
    let ε : k := ((D.toChevalleyData.steinbergSign j : ℤ) : k)
    have hε : ε * ε = 1 := by
      have := ChevalleyData.signUnit_mul_self (k := k) (D.toChevalleyData.steinbergSign j)
      simpa [ε] using congrArg Units.val this
    have hx : M.steinbergX j (ε * s.toAdd) = M.rootPt j s.toAdd := by
      rw [ChevalleyData.ChevGroup.steinbergX, ← mul_assoc, hε, one_mul]
    rcases hcases j with rfl | rfl
    · refine ⟨sl2Upper (ε * s.toAdd), ?_⟩
      change rationalPoints.map _ (M.rootRankOne j (sl2Upper _)) = y
      rw [M.rootRankOne_upper, hx, hy']
    · refine ⟨sl2Lower (ε * s.toAdd), ?_⟩
      change rationalPoints.map _ (M.rootRankOne α (sl2Lower _)) = y
      rw [M.rootRankOne_lower, hx, hy']
  rw [hgen] at hle
  exact fun y => hle (Subgroup.mem_top y)

end Pinning

end Langlands.Covering.BrylinskiDeligne.RankOneRootSL2

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

/-- **The `SL₂` of a root of a simply connected group of rank one is the whole group**
(Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Corollary 6 and the exercise after it). -/
theorem rankOneRootSL2HomBijective : RankOneRootSL2HomBijectiveStatement.{u} := by
  intro k _ G D C _ _ p d π h q CD M hiso hcard α
  have hsc : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  have hC := RankOneRootSL2.pinned_rootRankOne_bijective q.pinning M hsc hcard α
  have hd : Function.Bijective (derivedMap (p.derivedCoverChoice d π h)) :=
    (rationalPoints.mapEquiv (asIso (π ≫ d))).bijective
  exact hd.comp hC

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
