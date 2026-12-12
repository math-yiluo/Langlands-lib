import Langlands.Representation.RealReductive.ChamberGrowthNecessity
import Langlands.Representation.RealReductive.MinimalParabolicPairRestrictedRegularProof
import Langlands.Representation.RealReductive.MinimalParabolicSimpleCoordinates
import Langlands.Representation.RealReductive.OpenChamberDetection
import Langlands.Representation.RealReductive.SphericalXiChamberMonotonicity
import Langlands.Representation.RealReductive.SphericalXiReflection
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-! # Minimal chambers and weights on the zero group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup Metric
open private mem_of_centralizes_maximalAbelian from
  Langlands.Representation.RealReductive.IwasawaLieAlgebra
open private cartanLength_splitPartExp_smul from
  Langlands.Representation.RealReductive.ChamberGrowthNecessity

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem iwasawa_ext {d e : R.IwasawaCoordinates} (h : d.split = e.split)
    (h' : (d.direction : R.lieAlgebra) = (e.direction : R.lieAlgebra)) : d = e := by
  cases d with | mk a ha X hX f hf =>
  cases e with | mk b hb Y hY g hg =>
  change a = b at h
  subst b
  have hxy : X = Y := Subtype.ext h'
  subst Y
  have hfg : f = g := Homeomorph.ext (congrFun (hf.trans hg.symm))
  subst g
  rfl

/-- A minimal pair can be chosen to realize prescribed Iwasawa coordinates. -/
theorem RealReductiveGroup.IwasawaCoordinates.exists_minimalPair (d : R.IwasawaCoordinates) :
    ∃ (P : ParabolicPair R) (hP : P.IsMinimal), d = P.minimalIwasawaCoordinates hP := by
  let a := d.split
  have ha := d.isMaximalAbelian
  let H := d.direction
  have hH := d.isRegular
  let S := a.toSubmodule.map R.lieAlgebra.toSubmodule.subtype
  have hS : S ≤ R.lieAlgebra.toSubmodule := by
    rintro X ⟨Y, _, rfl⟩
    exact Y.2
  have hfixed : ∀ X ∈ S, R.dagger X = X := by
    rintro X ⟨Y, hY, rfl⟩
    exact R.mem_pSpace.mp (ha.1.1 hY)
  have hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X := by
    rintro X ⟨X', hX', rfl⟩ Y ⟨Y', hY', rfl⟩
    have he := congrArg Subtype.val (congrArg Subtype.val (ha.1.2.trivial ⟨X', hX'⟩ ⟨Y', hY'⟩))
    exact sub_eq_zero.mp he
  have hmin (X : R.lieAlgebra) (hX : R.dagger (X : 𝔸) = X)
      (hcent : ∀ Y ∈ S, (X : 𝔸) * Y = Y * (X : 𝔸)) : (X : 𝔸) ∈ S := by
    refine ⟨X, mem_of_centralizes_maximalAbelian R ha (R.mem_pSpace.mpr hX) (fun Y => ?_), rfl⟩
    apply Subtype.ext
    exact sub_eq_zero.mpr (hcent _ ⟨Y, Y.2, rfl⟩).symm
  let P : ParabolicPair R :=
    { splitPart := S
      splitPart_le := hS
      dagger_eq := hfixed
      commute := hcomm
      mem_splitPart := fun X hX hdag hc =>
        hmin ⟨X, hX⟩ hdag fun Y hY => hc Y (hS hY) (fun Z hZ => hcomm Z hZ Y hY)
      regular := (H : R.lieAlgebra)
      regular_mem := ⟨H, H.2, rfl⟩
      regular_spec := by
        rintro Y hY hHY X ⟨X', hX', rfl⟩
        have he : ⁅(H : R.lieAlgebra), (⟨Y, hY⟩ : R.lieAlgebra)⁆ = 0 :=
          Subtype.ext (sub_eq_zero.mpr hHY)
        exact sub_eq_zero.mp (congrArg Subtype.val ((hH ⟨Y, hY⟩).mp he ⟨X', hX'⟩)) }
  have hP : P.IsMinimal := fun X hX hdag hc =>
    hmin ⟨X, hX⟩ hdag (fun Y hY => (hc Y hY).symm)
  refine ⟨P, hP, iwasawa_ext ?_ rfl⟩
  ext X
  change X ∈ a ↔ (X : 𝔸) ∈ S
  exact ⟨fun hX => ⟨X, hX, rfl⟩, by
    rintro ⟨Y, hY, he⟩
    rwa [← show Y = X from Subtype.ext he]⟩

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The normalized spherical function is bounded below by its value at the origin. -/
theorem exp_neg_rho_le_sphericalXi (hP : P.IsMinimal) {H : P.splitPart}
    (hH : H ∈ P.closedPositiveChamber) :
    Real.exp (-P.rho H) ≤ sphericalXi (P.minimalIwasawaCoordinates hP) (P.splitPartExp H : G) := by
  let d := P.minimalIwasawaCoordinates hP
  let X := P.minimalIwasawaSplitEquiv hP H
  obtain ⟨n, b, α, hp, he, -⟩ := d.positiveRootBasis
  have hX (i : Fin n) : 0 ≤ α i X := by
    have hne : (b i : R.lieAlgebra) ≠ 0 := fun h => b.ne_zero i (Subtype.ext h)
    exact hH _ (P.minimalIwasawa_root_of_eigenvector hP (hp i) hne (he i))
  have h := d.normalizedSphericalXi_le_add b α hp he 0 X hX
  rw [zero_add, IwasawaCoordinates.normalizedSphericalXi, map_zero, Real.exp_zero,
    show ((0 : d.split) : R.lieAlgebra) = 0 from rfl, neg_zero, R.exp_zero, sphericalXi_one, one_mul,
    IwasawaCoordinates.normalizedSphericalXi, R.exp_neg, sphericalXi_inv] at h
  rw [← P.minimalIwasawa_rho hP, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h

/-- Closed chamber directions whose exponentials are in the zero group. -/
def zeroChamber : Set P.splitPart :=
  {H | H ∈ P.closedPositiveChamber ∧ P.splitLieInclusion H ∈ R.lieZeroGroup}

theorem isClosed_zeroChamber : IsClosed P.zeroChamber := by
  have hc : IsClosed P.closedPositiveChamber := by
    change IsClosed {H | ∀ α ∈ P.positiveRoots, 0 ≤ α H}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun α => isClosed_iInter fun _ =>
      isClosed_le continuous_const α.continuous_of_finiteDimensional
  exact hc.inter ((R.lieZeroGroup.closed_of_finiteDimensional).preimage
    P.splitLieInclusion.continuous_of_finiteDimensional)

theorem smul_mem_zeroChamber (t : ℝ) (ht : 0 ≤ t) (H : P.splitPart)
    (hH : H ∈ P.zeroChamber) : t • H ∈ P.zeroChamber := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht (hH.1 α hα)
  · rw [map_smul]
    exact R.lieZeroGroup.smul_mem t hH.2

theorem exists_zeroChamber_decomposition (g : R.zeroGroup) (hP : P.IsMinimal) :
    ∃ H ∈ P.zeroChamber, ∃ k₁ k₂ : R.maximalCompact,
      (g : G) = (k₁ : G) * (P.splitPartExp H : G) * (k₂ : G) := by
  obtain ⟨H, hH, k₁, k₂, he⟩ := P.exists_mul_exp_mul_closedChamber hP g
  refine ⟨H, ⟨hH, (R.mem_lieZeroGroup_iff_exp _).mpr ?_⟩, k₁, k₂, he⟩
  change (P.splitPartExp H : G) ∈ R.zeroGroup
  rw [show (P.splitPartExp H : G) = (k₁ : G)⁻¹ * (g : G) * (k₂ : G)⁻¹ by rw [he]; group]
  exact R.zeroGroup.mul_mem (R.zeroGroup.mul_mem
    (R.zeroGroup.inv_mem (R.maximalCompact_le_zeroGroup k₁.property)) g.property)
    (R.zeroGroup.inv_mem (R.maximalCompact_le_zeroGroup k₂.property))

/-- A nonzero zero-group direction in the closed chamber is positive on some simple root. -/
theorem exists_simple_pos_of_mem_zeroChamber (hR : R.IsInnerType) {H : P.splitPart}
    (hH : H ∈ P.zeroChamber) (hne : H ≠ 0) :
    ∃ i : P.simpleRestrictedRoots, 0 < (i : Module.Dual ℝ P.splitPart) H := by
  by_contra! h
  have hc := P.mem_centralSplitRange_iff_simpleRestrictedRoots.mpr
    (fun i => le_antisymm (h i) (hH.1 _ i.property.1))
  obtain ⟨Z, rfl⟩ := hc
  have hz : (Z : R.lieAlgebra) = 0 :=
    R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hR Z.property hH.2
  have hz0 : Z = 0 := Subtype.ext hz
  exact hne (by rw [hz0, map_zero])

/-- The sum of the simple restricted roots, without multiplicities. -/
def simpleRootSum : Module.Dual ℝ P.splitPart :=
  ∑ i : P.simpleRestrictedRoots, (i : Module.Dual ℝ P.splitPart)

/-- On the closed chamber of the zero group, the sum of the simple roots controls length. -/
theorem exists_mul_cartanLength_le_simpleRootSum (hR : R.IsInnerType) :
    ∃ δ > 0, ∀ H ∈ P.zeroChamber,
      δ * R.cartanLength (P.splitPartExp H : G) ≤ P.simpleRootSum H := by
  let L (H : P.splitPart) := R.cartanLength (P.splitPartExp H : G)
  have hL : Continuous L := R.continuous_cartanLength_of_traceForm.comp
    (R.continuous_exp.comp P.splitLieInclusion.continuous_of_finiteDimensional)
  have hpos (H : P.splitPart) : 0 < 1 + L H :=
    add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg _)
  let : ProperSpace P.splitPart := FiniteDimensional.proper ℝ _
  let S := P.zeroChamber ∩ sphere 0 1
  have hc : IsCompact S := (isCompact_sphere _ _).inter_left P.isClosed_zeroChamber
  have hbound : ∃ δ > 0, ∀ H ∈ S, δ * L H ≤ P.simpleRootSum H := by
    by_cases hn : S.Nonempty
    · let F (H : P.splitPart) := P.simpleRootSum H / (1 + L H)
      have hF : Continuous F := P.simpleRootSum.continuous_of_finiteDimensional.div
        (continuous_const.add hL) (fun H => (hpos H).ne')
      obtain ⟨X, hX, hmin⟩ := hc.exists_isMinOn hn hF.continuousOn
      have hx : X ≠ 0 := by
        have hs := hX.2
        rintro rfl
        simp at hs
      obtain ⟨i, hi⟩ := P.exists_simple_pos_of_mem_zeroChamber hR hX.1 hx
      have hp : 0 < P.simpleRootSum X := by
        rw [simpleRootSum, LinearMap.sum_apply]
        exact Finset.sum_pos' (fun j _ => hX.1.1 _ j.property.1) ⟨i, Finset.mem_univ _, hi⟩
      have hfx : 0 < F X := div_pos hp (hpos X)
      refine ⟨F X, hfx, fun H hH => ?_⟩
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hfx.le).trans
        ((le_div_iff₀ (hpos H)).mp (hmin hH))
    · exact ⟨1, zero_lt_one, fun H hH => (hn ⟨H, hH⟩).elim⟩
  obtain ⟨δ, hδ, hbound⟩ := hbound
  refine ⟨δ, hδ, fun H hH => ?_⟩
  by_cases hz : H = 0
  · subst H
    have hl := cartanLength_splitPartExp_smul (P := P) 0 (le_refl (0 : ℝ))
    rw [zero_smul, zero_mul] at hl
    rw [hl, mul_zero, map_zero]
  have hn := norm_pos_iff.mpr hz
  have hi := inv_pos.mpr hn
  have hs : ‖H‖⁻¹ • H ∈ S := by
    refine ⟨P.smul_mem_zeroChamber _ hi.le _ hH, ?_⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hi.le, inv_mul_cancel₀ hn.ne']
  have h := hbound _ hs
  unfold L at h
  rw [cartanLength_splitPartExp_smul H hi.le, map_smul, smul_eq_mul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hi

end ParabolicPair
end Langlands.RealReductive
