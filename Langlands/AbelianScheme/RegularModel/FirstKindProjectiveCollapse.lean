import Langlands.AbelianScheme.RegularModel.ContractionPolarization
import Langlands.AbelianScheme.RegularModel.ProjectiveCartierCollapse
import Langlands.AbelianScheme.RegularModel.VeryAmplePowers

/-! # The initial collapse of a curve of the first kind -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- The pullback of a very ample module to a closed subscheme is ample. -/
theorem moduleIsAmple_pullback_of_isVeryAmple {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) (j : Y ⟶ X) [IsClosedImmersion j] (A : X.Modules) [A.IsInvertible]
    (hA : IsVeryAmple x A) : Scheme.Modules.IsAmple Y ((pullback j).obj A) := by
  have h := isAmple_tensorPullback_of_isAffineHom j A (moduleIsAmple_of_isVeryAmple x A hA)
  have : ((tensorPullback j).obj A).IsInvertible := ((invertible_pullback_tensor j).1 A).2
  obtain ⟨adj⟩ := nonempty_tensorPullbackAdjunction j
  exact (isAmple_iff_of_iso ((adj.leftAdjointUniq (pullbackPushforwardAdjunction j)).app A)).mp h

set_option maxHeartbeats 400000 in
/-- The projective collapse for an integral Cartier curve over the constants
with genus zero and normal bundle of degree minus one. -/
theorem nonempty_curveCollapse_of_normal_degree_neg_one
    {R k : Type u} [CommRing R] [IsNoetherianRing R] [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) [IsProper x] [IsReduced X]
    (J : X.IdealSheafData) (hJ : J.IsInvertible) [IsIntegral J.subscheme]
    [J.subscheme.Over (Spec (.of k))] [IsProper (J.subscheme ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k J.subscheme]
    (hdim : topologicalKrullDim J.subscheme ≤ 1) (hg : J.subscheme.arithmeticGenus k = 0)
    (hN : ((pullback J.subschemeι).obj J.toModulesᵛ).degree k = -1)
    (z : Spec (.of R)) (hz : IsClosed ({z} : Set (Spec (.of R))))
    (hvert : ∀ a : J.subscheme, x (J.subschemeι a) = z)
    (A₀ : X.Modules) (hA₀ : IsVeryAmple x A₀) : Nonempty (CurveCollapse x J.subschemeι) := by
  obtain ⟨A, hA, hvan⟩ := exists_isVeryAmple_subsingleton_H_one x A₀ hA₀
  have := hA.isInvertible
  have := hvan
  have := hJ.isInvertible_dual_toModules
  have hB : Scheme.Modules.IsAmple J.subscheme ((pullback J.subschemeι).obj A) :=
    moduleIsAmple_pullback_of_isVeryAmple x J.subschemeι A hA
  have hp : AlgebraicGeometry.IsAmple (J.subscheme ↘ Spec (.of k)) ((pullback J.subschemeι).obj A) :=
    ⟨inferInstance, exists_isVeryAmple_tensorPow_of_moduleIsAmple (J.subscheme ↘ Spec (.of k))
      ((pullback J.subschemeι).obj A) hB⟩
  have hdpos : 0 < ((pullback J.subschemeι).obj A).degree k :=
    (Scheme.isAmple_iff_degree_pos ((pullback J.subschemeι).obj A)).mp hp
  obtain ⟨d, hdeg⟩ : ∃ d : ℕ, (d : ℤ) = ((pullback J.subschemeι).obj A).degree k :=
    ⟨_, Int.toNat_of_nonneg hdpos.le⟩
  have hd : 0 < d := by omega
  obtain ⟨⟨e⟩, hH⟩ := twist_for_contraction J hJ hdim hg hN A d hd hdeg.symm
  have : Subsingleton ((J.toModules ⊗ (J.toModulesᵛ.tensorPow d ⊗ A)).H 1) := hH
  let t₀ := e.inv.app ⊤ (unitSectionsEquiv ⊤ 1)
  have ht₀ : IsFreeGenerator t₀ := (isFreeGenerator_one ⊤).app_hom e.symm
  obtain ⟨t, ht⟩ := exists_section_generating_on_cartier_of_surjective J
    (J.toModulesᵛ.tensorPow d ⊗ A)
    (surjective_sections_cartierTwistQuotient J (J.toModulesᵛ.tensorPow d ⊗ A)) t₀ ht₀
  exact nonempty_curveCollapse_of_cartierTwist x J hJ z hz hvert A hA d hd t ht

end Langlands.AbelianScheme
