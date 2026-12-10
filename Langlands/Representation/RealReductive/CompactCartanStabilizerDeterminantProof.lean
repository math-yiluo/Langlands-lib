import Langlands.Representation.RealReductive.CartanRootRegularity
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CommutingDeterminant
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCartanStabilizerDeterminantStatement

/-! # The determinant on a compact Cartan at a regular stabilizer -/

noncomputable section

set_option autoImplicit false

open Module

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

namespace RealReductiveGroup

open private involutionTraceForm_lie_self from
  Langlands.Representation.RealReductive.CompactCartanRootNegationProof

private theorem adjoint_det_pos_of_mem_connectedComponentOne {g : G}
    (hg : g ∈ Subgroup.connectedComponentOfOne G) :
    0 < LinearMap.det (R.adjoint g).toLinearMap := by
  let d (g : G) := LinearMap.det (R.adjoint g).toLinearMap
  let B := Module.finBasis ℝ R.lieAlgebra
  have hd : Continuous d := by
    simp only [d, ← LinearMap.det_toMatrix B]
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    exact Complex.continuous_re.comp
      (R.continuous_apply_adjoint (Complex.ofRealAm.toLinearMap.comp (B.coord i)) (B j))
  have hne (h : G) : d h ≠ 0 := (R.adjoint h).isUnit_det'.ne_zero
  have hd1 : d 1 = 1 := by simp [d]
  by_contra! h
  have hneg : d g < 0 := lt_of_le_of_ne h (hne g)
  have hm : g ∈ connectedComponent (1 : G) := hg
  obtain ⟨x, _, hx⟩ := isPreconnected_connectedComponent.intermediate_value
    hm mem_connectedComponent hd.continuousOn ⟨hneg.le, hd1.symm ▸ zero_le_one⟩
  exact hne x hx

theorem compactCartanStabilizerDeterminant : CompactCartanStabilizerDeterminantStatement R := by
  intro 𝔱 h𝔱 X hX g hgc hg hfix
  let J := LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)
  let U := (R.adjoint g).toLinearMap
  let W := LinearMap.range J
  have hker : LinearMap.ker J = 𝔱.toSubmodule := R.ker_ad_eq_of_isRegularElement h𝔱.1 hX
  have hcompl : IsCompl 𝔱.toSubmodule W := R.isCompl_cartan_range_ad_of_isRegularElement h𝔱.1 hX
  have hcomm (Y : R.lieAlgebra) : U (J Y) = J (U Y) := by
    change R.adjoint g ⁅(X : R.lieAlgebra), Y⁆ = ⁅(X : R.lieAlgebra), R.adjoint g Y⁆
    rw [R.adjoint_lie, hfix]
  have hUW : ∀ Y ∈ W, U Y ∈ W := by
    rintro _ ⟨Y, rfl⟩
    exact ⟨U Y, (hcomm Y).symm⟩
  let Ut := U.restrict hg
  let Uw := U.restrict hUW
  let Jw := J.restrict (p := W) (fun Y _ => LinearMap.mem_range_self J Y)
  have hUw : LinearMap.det Uw ≠ 0 := by
    intro he
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
      (LinearMap.ker_eq_bot.mpr (fun x y h =>
        Subtype.ext ((R.adjoint g).injective (congrArg Subtype.val h))))
  have hcommw : Commute Uw Jw :=
    LinearMap.ext fun Y => Subtype.ext (hcomm Y)
  have hJw (s : ℝ) (Y : W) (he : Jw Y = s • Y) : Y = 0 := by
    have he' : ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = s • (Y : R.lieAlgebra) :=
      congrArg Subtype.val he
    by_contra hn
    have hy : ((Y : R.lieAlgebra) : A) ≠ 0 := fun hy => hn (Subtype.ext (Subtype.ext hy))
    have hz := involutionTraceForm_lie_self R (X : R.lieAlgebra) (Y : R.lieAlgebra) (h𝔱.2 X.property)
    rw [he'] at hz
    change involutionTraceForm R.dagger (s • ((Y : R.lieAlgebra) : A)) _ = 0 at hz
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hz
    have hs : s = 0 :=
      (mul_eq_zero.mp hz).resolve_right (involutionTraceForm_self_pos R.dagger_isPositive hy).ne'
    have hyker : (Y : R.lieAlgebra) ∈ 𝔱.toSubmodule := by
      rw [← hker]
      apply LinearMap.mem_ker.mpr
      change ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0
      simpa [hs] using he'
    exact hn (Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint _ hyker Y.property))
  have hwpos : 0 < LinearMap.det Uw := det_pos_of_commute_no_real_eigenvalue Uw Jw hUw hcommw hJw
  let e := Submodule.prodEquivOfIsCompl _ _ hcompl
  have he : U = (e : (𝔱.toSubmodule × W) →ₗ[ℝ] R.lieAlgebra) ∘ₗ
      LinearMap.prodMap Ut Uw ∘ₗ (e.symm : R.lieAlgebra →ₗ[ℝ] 𝔱.toSubmodule × W) := by
    ext Y
    rcases e.surjective Y with ⟨⟨Yt, Yw⟩, rfl⟩
    simp [e, Ut, Uw]
  have hd : LinearMap.det U = LinearMap.det Ut * LinearMap.det Uw := by
    rw [he, LinearMap.det_conj, LinearMap.det_prodMap]
  have hp := R.adjoint_det_pos_of_mem_connectedComponentOne hgc
  change 0 < LinearMap.det U at hp
  rw [hd] at hp
  exact pos_of_mul_pos_left hp hwpos.le

end RealReductiveGroup

end Langlands.RealReductive
