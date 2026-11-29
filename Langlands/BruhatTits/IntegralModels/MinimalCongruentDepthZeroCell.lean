import Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCellTheorem
import Langlands.BruhatTits.IntegralModels.UnramifiedParahoricModelConstruction
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelProof
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusConnectedBoundProof
import Langlands.Geometry.Building.UnramifiedCompatibleZeroDatum
import Langlands.Geometry.Building.KPZeroDatumExistence
import Langlands.Geometry.Building.UnramifiedMoyPrasadZeroFixerComparison
import Langlands.Geometry.Building.UnramifiedZeroFixerSharpComparisonProof
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGroups

/-! # The depth-zero model of a point with its ordered open cell

For building data `B` over `K = F^ur` whose centralizer `Z = Z_H(S)` is a torus and a point
`x` of the apartment, there are a zero datum whose torus represents `Z`, a smooth model
`𝒢_{x,0}` with integral points `G(K)_{x,0}` (for either torus filtration, which agree at
depth zero), and a torus/root model family on it whose negative-root/torus/positive-root
multiplication is an open immersion for every generic cocharacter and all enumerations of
the indivisible roots negative and positive on it
(KP Theorems 8.3.2, 8.3.13 and Proposition 8.3.14(3) at the point `x`).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- The depth of the root fixer of a single point at that point is zero. -/
theorem rootFixerDepth_singleton_self (B : MaximalUnramified.BuildingData F H)
    (a : relativeRoots B.i) (x : B.Apartment) :
    B.apartment.rootFixerDepth a x {x} = 0 := by
  rw [KPApartmentData.rootFixerDepth, Set.image_singleton, csSup_singleton,
    KPApartmentData.affineFunctional_apply, vsub_self, map_zero, add_zero, neg_zero]

set_option maxHeartbeats 1600000 in
/-- **The depth-zero model with its ordered open cell.** -/
theorem exists_minimalCongruentDepthZeroCell (B : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) :
    ∃ (E : UnramifiedZeroDatum F H), (torusCentralizer B.i).IsRepresentedBy E.i ∧
      ∃ N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H,
        N.IsSmooth ∧ N.integralPoints = B.minimalCongruentMoyPrasad hT x 0 ∧
        ∃ A : TorusRootModelFamilyData B E x {x} N,
          ∀ (ν : cocharacterLattice B.S), IsGenericCocharacter B.i ν →
          ∀ (nneg npos : ℕ) (aneg : Fin nneg → relativeRoots B.i)
            (apos : Fin npos → relativeRoots B.i),
            Function.Injective aneg →
            Set.range (fun j => (aneg j : characterLattice B.S)) =
              RelativeRoot.indivisiblePositiveRoots B.i (-ν) →
            Function.Injective apos →
            Set.range (fun j => (apos j : characterLattice B.S)) =
              RelativeRoot.indivisiblePositiveRoots B.i ν →
            IsOpenImmersion (A.orderedIntegralMultiplication aneg apos).left := by
  let E₀ := UnramifiedZeroDatum.ofConnectedReductive H B.isConnectedReductive
  let E := UnramifiedZeroDatum.withApartmentTorus B E₀
  have hrep : (torusCentralizer B.i).IsRepresentedBy E.i :=
    UnramifiedZeroDatum.withApartmentTorus_isRepresentedBy B E₀
  have hne : ({x} : Set B.Apartment).Nonempty := Set.singleton_nonempty x
  have hb : ∀ f : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (f '' {x}) := by
    intro f
    simpa only [Set.image_singleton] using (bddAbove_singleton : BddAbove {f x})
  obtain ⟨D, -, hD⟩ := exists_unramifiedParahoricModel_of_torusInputs
    unramifiedTorusIwahoriModel unramifiedTorusConnectedBound B E 1 {x} hne hb
  have hfix : E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' {x}) =
      B.minimalCongruentMoyPrasad hT x 0 := by
    rw [B.minimalCongruentMoyPrasad_zero hT x,
      ← E.zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison B
        unramifiedZeroFixerSharpComparison hT x]
    change E.zeroPoints ⊓ B.apartment.pointwiseFixer (B.apartment.apartmentMap '' {x}) = _
    rw [Set.image_singleton, B.apartment.pointwiseFixer_singleton]
  have hpts : D.neutral.integralPoints =
      E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' {x}) := by
    rw [hD]
    simp only [one_smul]
  obtain ⟨A, hA⟩ := unramifiedOrderedIntegralOpenCell F H B E hrep x {x} hne hb D.neutral
    D.neutral_smooth hpts
  exact ⟨E, hrep, D.neutral, D.neutral_smooth, hpts.trans hfix, A, hA⟩

end Langlands.BruhatTits.IntegralModels
