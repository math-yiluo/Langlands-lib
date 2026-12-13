import Langlands.BaseChange.Unitary.PrincipalSeriesLevelCuts
import Langlands.BaseChange.Unitary.PrincipalSeriesImageCriterion
import Langlands.Representation.Jacquet.PositiveOrbit

/-! # Detection of quotients by a section that contracts into level cuts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Jacquet.Localization

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {B : BorelData G}
  (χ : B.UnramifiedCharacter) (hB : B.IsIwasawa)

/-- A section supported in the identity double coset, positive at the identity
and with nonnegative real part on the subgroup. -/
def PositiveCut (J : OpenSubgroup G) (f : B.principalSeries χ) : Prop :=
  0 < (B.eval χ f 1).re ∧ (∀ k ∈ J, 0 ≤ (B.eval χ f k).re) ∧
    ∀ x, B.eval χ f x ≠ 0 → ∃ p ∈ B.borel.P, ∃ k ∈ J, x = p * k

variable {χ} {J : OpenSubgroup G} {f : B.principalSeries χ}

theorem PositiveCut.average_ne_zero (hf : PositiveCut χ J f) (hJ : IsCompact (J : Set G)) :
    Compact.averageMap _ (B.principalSeries χ).isSmooth J hJ f ≠ 0 := by
  have hlim : IsLimitOfCompactSubgroups J.toSubgroup := by
    have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp hJ
    exact fun _ _ => ⟨⊤, isCompact_univ, Set.subset_univ _⟩
  have hn := Jacquet.mk_ne_zero_of_re_nonneg_on_orbit _ (B.principalSeries χ).isSmooth
    J.toSubgroup hlim f (evalAt χ 1) hf.1 (fun k => by
      change 0 ≤ (B.eval χ f (1 * k.val)).re
      rw [one_mul]
      exact hf.2.1 _ k.property)
  exact fun h => hn ((Representation.Coinvariants.mk_eq_zero _).mpr
    ((Compact.averageMap_eq_zero_iff _ _ J hJ f).mp h))

theorem PositiveCut.average_eq (hf : PositiveCut χ J f) (hJ : J ≤ B.level.openSubgroup)
    (hc : IsCompact (J : Set G)) : ∃ c : ℂ, c ≠ 0 ∧
    Compact.averageMap _ (B.principalSeries χ).isSmooth J hc f = c • levelCut χ hB J hJ := by
  classical
  let V := B.principalSeries χ
  let a := Compact.averageMap _ V.isSmooth J hc f
  have ha : a = B.eval χ a 1 • levelCut χ hB J hJ := by
    apply eval_eq_of_level _ hB
    intro x hx
    change B.eval χ a x = B.eval χ a 1 * B.eval χ (levelCut χ hB J hJ) x
    rw [eval_levelCut _ _ _ _ _ hx]
    split_ifs with he
    · rw [mul_one]
      apply eval_level_doubleCoset χ hB J hJ a _ 1 ⟨x,hx⟩ he
      intro k hk y
      exact congrArg (fun z => B.eval χ z y)
        (Compact.averageMap_mem_fixedVectors _ V.isSmooth J hc f ⟨k,hk⟩)
    · rw [mul_zero]
      let π := V.representation.comp J.toSubgroup.subtype
      let := Compact.finite_orbit_of_smooth _ V.isSmooth J hc f
      let := Fintype.ofFinite (Compact.orbit π f)
      change evalAt χ x (Compact.orbitMean π f) = 0
      rw [Compact.orbitMean_eq_finiteMean, Compact.finiteMean, map_smul, map_sum]
      suffices (∑ z : Compact.orbit π f, evalAt χ x z.val) = 0 by rw [this, smul_zero]
      apply Finset.sum_eq_zero
      intro z _
      obtain ⟨k,hk⟩ := z.property
      rw [← hk]
      change B.eval χ f (x * k.val) = 0
      by_contra hn
      obtain ⟨p,hp,j,hj,hxj⟩ := hf.2.2 _ hn
      apply he
      apply DoubleCoset.eq.mpr
      exact ⟨p,hp,j*k.val⁻¹,J.mul_mem hj (J.inv_mem k.property),by
        rw [mul_one, ← mul_assoc, ← hxj, mul_inv_cancel_right]⟩
  refine ⟨_, fun hz => hf.average_ne_zero hc ?_, ha⟩
  change a = 0
  conv => lhs; rw [ha]
  rw [hz, zero_smul]

/-- A section admitting translates and rescalings into arbitrarily small positive
cuts while conjugating a prescribed compact subgroup of the radical into the level. -/
def ContractsToCuts (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) : Prop :=
  ∀ (J : OpenSubgroup G), J ≤ B.level.openSubgroup →
    ∀ H : Subgroup B.borel.U, IsCompact (H : Set B.borel.U) →
      ∃ (g : G) (c : ℂ), (∀ u : H, g * u.val.val * g⁻¹ ∈ J) ∧
        PositiveCut χ J (c • (B.principalSeries χ).representation g f)

omit [LocallyCompactSpace G] in
theorem average_zero_of_conjugate {W : SmoothRep.{0,u,u} ℂ G}
    {H : Subgroup B.borel.U} (hJ : IsCompact (J : Set G)) (g : G)
    (hg : ∀ u : H, g * u.val.val * g⁻¹ ∈ J) (v : W)
    (hv : v ∈ relations (W.representation.comp B.borel.U.subtype) H 1) :
    Compact.averageMap _ W.isSmooth J hJ (W.representation g v) = 0 := by
  suffices relations (W.representation.comp B.borel.U.subtype) H 1 ≤
      LinearMap.ker ((Compact.averageMap _ W.isSmooth J hJ).comp (W.representation g)) from this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,z⟩,rfl⟩
  change Compact.averageMap _ W.isSmooth J hJ
    (W.representation g (W.representation u.val.val z - ((1 : ℂˣ) : ℂ) • z)) = 0
  rw [Units.val_one, one_smul, map_sub, ← Module.End.mul_apply, ← map_mul]
  apply (Compact.averageMap_eq_zero_iff _ _ J hJ _).mpr
  have he := Representation.Coinvariants.sub_mem_ker
    (ρ := W.representation.comp J.toSubgroup.subtype) ⟨_,hg u⟩ (W.representation g z)
  change W.representation (g * u.val.val * g⁻¹) (W.representation g z) - _ ∈ _ at he
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at he

include hB in
theorem ContractsToCuts.detectsQuotients (hf : ContractsToCuts χ f)
    (hU : IsLimitOfCompactSubgroups B.borel.U) (η : B.borel.M →* ℂ)
    (hw :
      let x : B.jacquet (B.principalSeries χ) := Jacquet.Localization.mk (B.principalSeries χ).representation
        B.borel.U B.trivialRadical.theta f
      ∀ t, (B.jacquet (B.principalSeries χ)).ρ t x = η t • x) :
    B.DetectsQuotients (B.principalSeries χ) η := by
  refine ⟨Jacquet.Localization.mk _ _ _ f, hw, ?_⟩
  intro W q hq
  change Jacquet.Localization.mk W.representation B.borel.U 1 (q f) = 0 at hq
  obtain ⟨H,hH,hv⟩ := (mem_relations_iff_compact _ hU _ _ _).mp ((mk_eq_zero _ _ _ _).mp hq)
  rw [MonoidHom.one_comp] at hv
  apply zero_of_levelCuts χ hB q
  intro J hJ
  have hc : IsCompact (J : Set G) := B.level.isCompact.of_isClosed_subset J.isClosed hJ
  obtain ⟨g,c,hg,hp⟩ := hf J hJ H hH
  obtain ⟨b,hb,he⟩ := hp.average_eq hB hJ hc
  have ht := LinearMap.congr_fun (Compact.averageMap_commute _ _ (B.principalSeries χ).isSmooth
    W.isSmooth J hc q) (c • (B.principalSeries χ).representation g f)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, map_smul, map_smul, q.isIntertwining,
    map_smul, average_zero_of_conjugate hc g hg (q f) hv, smul_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left hb

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
