import Langlands.Correspondence.Laumon.LocalFourierStalkComparison
import Langlands.Correspondence.Laumon.LocalFourierSpecialFibre
import Langlands.Correspondence.Laumon.PointStalkDetection
import Langlands.Correspondence.Laumon.VanishingCyclesActionUniqueness
import Langlands.Correspondence.Laumon.PointStalkActionTransport
import Langlands.Correspondence.Laumon.LocalFourierKernelSpecialStalk
import Langlands.Correspondence.Laumon.NearbyStalkInertia

/-!
# Concentration of a local Fourier transform from the global stalk

An invertible equivariant comparison `Θ : Lg^* Φ_glob ≅ P⟦2⟧` of the global vanishing cycles of a
phase with the shifted local vanishing cycles `P` transfers the support, degree and continuity
properties of the global vanishing cycles at the image of the closed pair to the conditions of
`IsLocalFourierConcentrated`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

/-- A complex whose shift by `n` is zero is zero. -/
theorem isZero_of_isZero_shift {D : Type*} [Category D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] {X : D} (n : ℤ)
    (h : IsZero ((shiftFunctor D n).obj X)) : IsZero X :=
  ((shiftFunctor D (-n)).map_isZero h).of_iso
    ((shiftFunctorCompIsoId D n (-n) (by omega)).app X).symm

set_option maxHeartbeats 400000 in
/-- **Concentration from the global stalk.** Let `Θ : Lg^* Φ_glob ≅ P⟦2⟧` be an invertible
comparison, equivariant for a system `Sg` on the global chart and a system `T` on the local
chart. Suppose that the global vanishing cycles vanish on the image of the punctured special
fibre, that their stalk at the image of the closed pair is bounded constructible with stalk
cohomology concentrated in degree `−1`, and that the degree `−1` stalk with the action of `Sg` is
a continuous representation with a finite model. Then the local transform is supported at the
closed pair, concentrated in degree one, and its stalk with the action of any local system `S₀`
is a continuous representation with a finite model. -/
theorem isLocalFourierConcentrated_of_globalStalk
    (S₀ : LocalFourierSystem k)
    (Sg : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (T : LocalFourierSystem k)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (shiftFunctor _ (2 : ℤ)).obj (vanishingCycles (Profinite.padicAlgClRingObj ℓ)
        (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)))) (hΘ : IsIso Θ)
    (heq : IsLocalFourierChartEquivariant ℓ ψ φ Sg T K
      ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ)
    (hW : IsZero (L((localFourierPuncturedSpecial k ≫ localFourierGlobalSpecialMap k φ)^*⟦
      Profinite.padicAlgClRingObj ℓ⟧).obj (localFourierGlobalVanishingCycles ℓ ψ φ K)))
    (hbc : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of (strictResidueRing k))))
      (L((localFourierGlobalStrictPoint k φ)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K)))
    (hdeg : ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (φ.globalChart k) (localFourierGlobalVanishingCycles ℓ ψ φ K)
      (localFourierGlobalStrictPoint k φ) n))
    (hcont : IsContinuousFiniteModelStalk ℓ
      (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (φ.globalChart k)
        (localFourierGlobalVanishingCycles ℓ ψ φ K) (localFourierGlobalStrictPoint k φ) (-1))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ (-1)).map (localFourierGlobalStalkAction ℓ ψ φ Sg K σ))) :
    IsLocalFourierConcentrated ℓ ψ φ S₀ V := by
  have := hΘ
  have hsupp : IsZero (L((localFourierPuncturedSpecial k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (localFourierVanishingCycles ℓ ψ φ (localFourierInput ℓ V))) := by
    have h₁ := hW.of_iso ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ)
      (localFourierPuncturedSpecial k) (localFourierGlobalSpecialMap k φ)).app
        (localFourierGlobalVanishingCycles ℓ ψ φ K)).symm
    have h₂ := h₁.of_iso (L((localFourierPuncturedSpecial k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
      (asIso Θ)).symm
    exact isZero_of_isZero_shift (2 : ℤ) (h₂.of_iso
      ((L((localFourierPuncturedSpecial k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).commShiftIso
        (2 : ℤ)).app _).symm)
  refine ⟨hsupp, fun n hn => ?_, ?_⟩
  · refine isZero_homology_of_localFourierSpecial k (Profinite.padicAlgClRingObj ℓ) _ n
      ((DerivedCategory.homologyFunctor _ n).map_isZero hsupp) ?_
    have hm := isZero_homology_leftDerivedUpperStar_of_isZero_pointStalkCohomology ℓ
      (isField_strictResidueRing (k := k)) (isSepClosed_strictResidueRing (k := k)) (φ.globalChart k)
      (localFourierGlobalVanishingCycles ℓ ψ φ K) (localFourierGlobalStrictPoint k φ) hbc (n - 2)
      (hdeg (n - 2) (by omega))
    exact hm.of_iso ((DerivedCategory.homologyFunctor _ (n - 2)).mapIso
        (asIso (stalkComparisonMap (Profinite.padicAlgClRingObj ℓ) _ _ _ 2 Θ
          (localFourierStrictPoint k) (localFourierGlobalStrictPoint k φ)
          (localFourierStrictPoint_comp k φ))) ≪≫
      ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (n - 2) n (by omega)).app _).symm
  · have key : ∀ σ : Gal(endGenericClosure k/endField k),
        (DerivedCategory.homologyFunctor _ (-1)).map (localFourierGlobalStalkAction ℓ ψ φ Sg K σ) ≫
            (localFourierStalkComparisonIso ℓ ψ φ K
              ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ).hom =
          (localFourierStalkComparisonIso ℓ ψ φ K
              ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ).hom ≫
            (DerivedCategory.homologyFunctor _ 1).map
              (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
                (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
                  (localFourierChart k) ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)))
                (S₀.1.act (Profinite.padicAlgClRingObj ℓ)
                  ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)))
                (localFourierClosedPoint k) (localFourierClosedPoint_chart k) σ) := by
      intro σ
      have hact := rationalPointStalkAction_eq_of_isVanishingCyclesAction
        (Profinite.padicAlgClRingObj ℓ) ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))
        (T.2.2.1.1 (Profinite.padicAlgClRingObj ℓ) _) (S₀.2.2.1.1 (Profinite.padicAlgClRingObj ℓ) _)
        (localFourierClosedPoint k) (localFourierClosedPoint_chart k)
        (isZero_localFourierKernel_specialStalk ℓ ψ φ (localFourierInput ℓ V)) σ
      have h := localFourierStalkComparisonIso_comm ℓ ψ φ Sg T K
        ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ heq σ
      rw [hact] at h
      exact h
    have hfin := IsContinuousFiniteModelStalk.of_iso ℓ (localFourierStalkComparisonIso ℓ ψ φ K
      ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ) key hcont
    congr_memo hfin

end Langlands.Henniart.Laumon
