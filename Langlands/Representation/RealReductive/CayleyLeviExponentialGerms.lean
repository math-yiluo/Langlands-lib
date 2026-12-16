import Langlands.Representation.RealReductive.ComponentExponentialGerms

/-! # Exponential germs on the full Cayley Levi -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

section
variable (R) {t : LieSubalgebra ℝ R.lieAlgebra}

/-- The Cartan parameter on the identity component gives the original parameter
on pulling its infinitesimal character back to the group. -/
theorem componentCharacterPullback_cartanSlice (ht : R.IsCartanSubalgebra t) (l : t →ₗ[ℝ] ℂ) :
    R.componentCharacterPullback (R.identityComponent.cartanSliceParameterCharacter
      (R.isCartanSubalgebra_identityComponentCartanSubalgebra ht)
      (R.identityComponent.cartanSliceForm _ (R.identityComponentCartanFormEquiv t l))) =
    R.cartanSliceParameterCharacter ht (R.cartanSliceForm t l) := by
  have he : (R.identityComponentCartanFormEquiv t l).comp
      (R.identityComponentCartanEquiv t).toLinearEquiv.toLinearMap = l := by
    ext1 x
    change l ((R.identityComponentCartanEquiv t).symm (R.identityComponentCartanEquiv t x)) = l x
    rw [LieEquiv.symm_apply_apply]
  have hp := R.representsCartanCharacter_identityComponent ht
    (l := R.identityComponentCartanFormEquiv t l) (η := R.identityComponent.cartanSliceParameterCharacter
      (R.isCartanSubalgebra_identityComponentCartanSubalgebra ht)
      (R.identityComponent.cartanSliceForm _ (R.identityComponentCartanFormEquiv t l))) rfl
  rw [he] at hp
  exact Eq.symm hp

end

namespace RealCartanRootTriple
attribute [local instance] wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra}
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => P.wallLeviExtension hh ht Q hQ
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent

/-- The infinitesimal character on the full zero Levi of the inverse Cayley wall. -/
def wallLeviParameterCharacter (lam : k →ₗ[ℝ] ℂ) : Q.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ :=
  Q.zeroLevi.cartanSliceParameterCharacter (And.left hB)
    (Q.zeroLevi.cartanSliceForm B (P.wallLeviForm hh Q hQ lam))

variable [MeasurableSpace G] [BorelSpace G]
  {μ : Measure Q.zeroLevi.zeroGroup} [μ.IsHaarMeasure]
  {χ : Q.zeroLevi.splitComponent →* ℂˣ} {Θ : Q.zeroLevi.zeroGroup → ℂ}

set_option maxHeartbeats 1200000 in
/-- The normalized character of the full wall series has exponential germs on
all theta-stable Cartans, with the infinitesimal character of the wall form. -/
theorem hasCartanExponentialGerms_of_wallLeviSeries [ConnectedSpace G] [Fintype (M ⧸ U)]
    {S : Finset (k →ₗ[ℝ] ℂ)} {β lam : k →ₗ[ℝ] ℂ} {δ : HilbertRepresentation.{v,w} M}
    (hw : P.IsWallLeviSeries hh ht Q hQ μ S β lam δ)
    (hΘ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χ μ Θ) :
    Q.zeroLevi.HasCartanExponentialGerms (Q.normalizedZeroLeviCharacter Θ)
      (P.wallLeviParameterCharacter hh Q hQ lam) := by
  unfold wallLeviParameterCharacter
  let := R.t2Space
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨σ,hσ,η,θ,hθ,hf,hs⟩ := P.exists_centralComponentSum_of_wallLeviSeries hh ht Q hQ hw hΘ
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  have h₀ := Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
  have hg := (D).hasCartanExponentialGerms_of_discreteSeries h₀ hσ hθ hf
  have hsum := hs.hasCartanExponentialGerms hI hg
  rw [← Q.zeroLevi.componentCharacterPullback_cartanSlice (And.left hB)]
  have hΔ := (compactCartanCharacterData (D) _ hσ.1).2.2.2.1 _ hσ.2.2.1
  rw [← (D).cartanSliceParameterCharacter_form hσ.1 hΔ] at hsum
  exact hsum

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
