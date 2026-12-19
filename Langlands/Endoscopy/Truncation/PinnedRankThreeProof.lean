import Langlands.Endoscopy.Truncation.PinnedRankThree
import Langlands.Endoscopy.Truncation.PinnedEquivariance
import Langlands.Endoscopy.Truncation.PinnedConeProof
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Langlands.Endoscopy.Truncation.PinnedHeightProof
import Langlands.Endoscopy.Truncation.PinnedEquivarianceProof

/-! # The convergent GL₃ comparison on the constant function -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear Global AdelicGroupPoints ArthurTruncation
  RationalPullback Aubert.General.RationalPointFamily.GL

universe u

/-- The rank-three comparison from the height and equivariance comparisons. -/
theorem pinnedRankThree_of (hh : PinnedHeightStatement.{u})
    (hq : PinnedEquivarianceStatement.{u}) : PinnedRankThreeStatement.{u} := by
  intro F _ _
  obtain ⟨e, he, hr⟩ := pinnedBlocks (CommRingCat.of F) 3
  refine ⟨e, he, fun D r => ?_⟩
  obtain ⟨x, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    pinned_three_cutoffs F D pinnedCone hh e he r
  have := (isConnectedReductive_generalLinear F (Fin 3)).smooth
  obtain ⟨hb, hE⟩ := hq F 3 e he hr D
  obtain ⟨c1, c2, heq, -⟩ := hE 1 (fun _ _ => rfl) continuous_const (fun _ _ _ _ => rfl) 1 1
    ⟨fun _ => 1, fun _ _ => rfl⟩
    ⟨measurable_const, fun _ _ => ⟨1, fun _ _ => by simp⟩, fun _ _ _ => rfl⟩ T x
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.one_apply, Circle.coe_one,
    one_mul, mul_one] at c1 c2 heq
  exact ⟨x, T, h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, heq⟩

/-- Over every number field there is a pinned automorphism of `GL₃` such that, for every
relative root datum and every real `r`, some parameter `T` not fixed by the reversal and
some adelic point `x` realise the prescribed weights and maximal-parabolic cutoff values,
and the truncations of the constant function at `T, x` and at `σ T, θ x` converge and
agree. -/
theorem pinnedRankThree : PinnedRankThreeStatement.{u} :=
  pinnedRankThree_of pinnedHeight pinnedTransport.2

end Langlands.Endoscopy.Truncation
