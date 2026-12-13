import Langlands.LinearAlgebra.CliffordInvolutionSign
import Langlands.Representation.RealReductive.AdjointSpinRhoStatement
import Langlands.Representation.RealReductive.CartanAdjointMovingSpace
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Mathlib.Topology.Algebra.Group.OpenMapping

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open CliffordAlgebra RealReductiveGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private lieAlgebraTraceForm_nondegenerate from Langlands.Representation.RealReductive.CartanWeylDenominator

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private theorem isAnalyticallyIntegral_of_periods {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCompactCartan 𝔱) (ν : 𝔱 →ₗ[ℝ] ℂ)
    (hν : ∀ X : 𝔱, R.exp (X : R.lieAlgebra) = 1 → Complex.exp (ν X) = 1) :
    R.IsAnalyticallyIntegral 𝔱 ν := by
  let E : Multiplicative 𝔱 →* R.compactCartanSubgroup 𝔱 :=
    { toFun := fun X => ⟨_, (compactCartanCharacterData R 𝔱 ht).1 X.toAdd⟩
      map_one' := Subtype.ext (R.exp_zero)
      map_mul' := fun X Y => Subtype.ext (R.exp_add_of_commute
        (R.commute_of_mem_cartan ht.1 X.toAdd.property Y.toAdd.property)) }
  have he : Function.Surjective E := by
    intro b
    obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 ht b
    exact ⟨Multiplicative.ofAdd X, Subtype.ext hX⟩
  have hc : Continuous E := (R.continuous_exp.comp
    (show Continuous fun X : Multiplicative 𝔱 => (X.toAdd : R.lieAlgebra) from
      continuous_subtype_val)).subtype_mk _
  have : T2Space G := R.t2Space
  have : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have := R.identityComponent.compactSpace_compactCartanSubgroup
    (R.isCompactCartan_identityComponentCartan 𝔱 ht)
  have : CompactSpace (R.compactCartanSubgroup 𝔱) :=
    (R.compactCartanEquivFromIdentityComponent 𝔱).surjective.compactSpace
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let : SigmaCompactSpace (Multiplicative 𝔱) := inferInstanceAs (SigmaCompactSpace 𝔱)
  let : LocallyCompactSpace (Multiplicative 𝔱) := inferInstanceAs (LocallyCompactSpace 𝔱)
  have hop := E.isOpenMap_of_sigmaCompact he hc
  choose L hL using (show Function.Surjective E from he)
  let f (b : R.compactCartanSubgroup 𝔱) := Units.mk0 _ (Complex.exp_ne_zero (ν (L b).toAdd))
  have hf (X : Multiplicative 𝔱) : (f (E X) : ℂ) = Complex.exp (ν X.toAdd) := by
    have hz : E (L (E X) / X) = 1 := by rw [map_div, hL, div_self']
    have heq := hν ((L (E X)).toAdd - X.toAdd) (congrArg Subtype.val hz)
    rw [map_sub, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at heq
    exact heq
  let ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ :=
    { toFun := f
      map_one' := Units.ext (by rw [← map_one E, hf, toAdd_one, map_zero,
        Complex.exp_zero, Units.val_one])
      map_mul' := by
        intro b c
        obtain ⟨X, rfl⟩ := he b
        obtain ⟨Y, rfl⟩ := he c
        exact Units.ext (by rw [← map_mul E, Units.val_mul, hf, hf, hf,
          toAdd_mul, map_add, Complex.exp_add]) }
  refine ⟨ξ, ?_, fun X b hb => ?_⟩
  · apply Units.isEmbedding_val₀.continuous_iff.mpr
    apply (hop.isQuotientMap hc he).continuous_iff.mpr
    change Continuous fun X => (f (E X) : ℂ)
    simp_rw [hf]
    exact Complex.continuous_exp.comp ν.continuous_of_finiteDimensional
  · have hb' : b = E (Multiplicative.ofAdd X) := Subtype.ext hb
    subst b
    exact hf _

private theorem polar_trace_nondegenerate :
    R.lieAlgebraTraceForm.toQuadraticMap.polarBilin.Nondegenerate := by
  have hn := lieAlgebraTraceForm_nondegenerate R
  rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
  constructor
  · intro X hX
    apply hn.1 X
    intro Y
    have h : R.lieAlgebraTraceForm X Y + R.lieAlgebraTraceForm Y X = 0 := hX Y
    rw [R.lieAlgebraTraceForm_symmetric Y X] at h
    linarith
  · intro X hX
    apply hn.2 X
    intro Y
    have h : R.lieAlgebraTraceForm Y X + R.lieAlgebraTraceForm X Y = 0 := hX Y
    rw [R.lieAlgebraTraceForm_symmetric X Y] at h
    linarith

/-- On every compact Cartan, a normalized even lift of the adjoint action makes
the pulled back half sum integral. -/
theorem adjointSpinRho {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup B H) : AdjointSpinRhoStatement R S := by
  intro 𝔱 𝔰 p e j ht hs hp hj Δ hd
  apply isAnalyticallyIntegral_of_periods S hs
  intro X hX
  let Y : 𝔰 := (2⁻¹ : ℝ) • X
  let h := S.exp (Y : S.lieAlgebra)
  have hY : Y + Y = X := by
    unfold Y
    rw [← add_smul, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul]
  have hh : h * h = 1 := by
    rw [← hY] at hX
    exact (S.exp_add_of_commute (Commute.refl ((Y : S.lieAlgebra) : B))).symm.trans hX
  have hg : R.exp ((e Y + e Y : 𝔱) : R.lieAlgebra) = 1 := by
    rw [← map_add, hY, ← hp.2.2, hX, map_one]
  obtain ⟨n, hn, hsign⟩ := RealReductiveGroup.exists_halfPeriod_rank ht hd (e Y) hg
  change Complex.exp (rho Δ (e X)) = 1
  rw [← hY, map_add, hsign]
  rw [← hp.2.2] at hn
  have h2 (v : R.lieAlgebra) : R.adjoint (p h) (R.adjoint (p h) v) = v := by
    change (R.adjoint (p h) * R.adjoint (p h)) v = v
    rw [← map_mul, ← map_mul, hh, map_one, map_one]
    rfl
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  have hj2 : j h * j h = 1 := by rw [← map_mul, hh, map_one]
  let a : (CliffordAlgebra Q)ˣ := ⟨j h, j h, hj2, hj2⟩
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨ha, hr, hc⟩ := hj h
  have hrev : reverse (j h) = ((-1 : ℝ) ^ n) • j h :=
    Langlands.QuadraticForm.reverse_of_even_involution Q (polar_trace_nondegenerate R)
      (R.adjoint (p h)).toLinearMap (fun v => R.lieAlgebraTraceForm_adjoint (p h) v v)
      h2 a ha hc n hn
  rw [hrev, smul_mul_assoc, hj2, ← Algebra.algebraMap_eq_smul_one] at hr
  have he : (-1 : ℝ) ^ n = 1 :=
    (algebraMap ℝ (CliffordAlgebra Q)).injective (hr.trans (map_one _).symm)
  exact_mod_cast he

end Langlands.RealReductive
