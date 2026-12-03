import Langlands.Representation.Jacquet.DynamicCasselmanConstantTerm
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.DiscreteSeriesCentralCoefficientSpace

/-! # The constant term in the actual normalized Jacquet coefficient space -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.Aubert.General
open Langlands.HarishChandraSchwartz

namespace Langlands.Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

attribute [local instance] dynamicCasselmanIsAffine dynamicCasselmanTopology
  dynamicCasselmanT2Field dynamicCasselmanTopologicalGroup dynamicCasselmanLocallyCompact
  dynamicCasselmanNonarchimedean

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The normalized Jacquet functor for the actual dynamic parabolic. -/
abbrev dynamicNormalizedJacquet :=
  normalizedJacquetFunctor (unipotentPoints χ) (dynamicLeviPoints χ)
    (isClosed_unipotentPoints χ) (dynamicLeviPoints_le_normalizer_radical χ)

variable (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
  (π : SmoothRep.{0, u, uV} ℂ (RationalPoint F G.X)) (hπ : π.IsAdmissible)
include t ht hπ

/-- Admissibility of the dynamic normalized Jacquet module follows from the
cofinal Iwahori contractions along the presenting cocharacter. -/
theorem isAdmissible_dynamicNormalizedJacquet :
    ((dynamicNormalizedJacquet χ).obj π).IsAdmissible :=
  isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
    (unipotentPoints χ) (dynamicLeviPoints χ) (unipotentPoints (Dynamic.inverseCocharacter χ))
    (isClosed_unipotentPoints χ) (dynamicLeviPoints_le_normalizer_radical χ)
    (hasOppositeIwahoriContractionBasis_cocharPoint χ t ht).hasIwahoriContractionBasis π hπ

/-- The constant term of a coefficient is a coefficient of the actual
normalized Jacquet module, using the stable pairing and the identification
between the ordinary and localized normalized actions. -/
theorem dynamicConstantTerm_mem_coefficientFunctionSpace_normalizedJacquet
    {f : RationalPoint F G.X → ℂ} (hf : f ∈ coefficientFunctionSpace π) :
    dynamicConstantTerm χ t f ∈ coefficientFunctionSpace ((dynamicNormalizedJacquet χ).obj π) := by
  let D := dynamicCasselmanPairingData χ t ht
  have hA : D.Admits π.representation hπ.1 :=
    dynamicCasselmanPairingData_admits χ t ht π.representation hπ
  obtain ⟨b, hb⟩ := D.exists_isStablePairing hA
  have hδ := isOpen_ker_dynamicParabolicModulus χ
  let B : SmoothRep.{0, u, uV} ℂ (dynamicLeviPoints χ) :=
    SmoothRep.of (normalizedActionOfModulus π.representation D.Nbar D.M D.hMNbar
      (dynamicParabolicModulus χ))
      (isSmooth_normalizedActionOfModulus π.representation D.Nbar D.M D.hMNbar _ hδ hπ.1)
  let e : ((dynamicNormalizedJacquet χ).obj π).representation.Equiv B.representation :=
    normalizedJacquetOrdinaryEquiv (unipotentPoints χ) (dynamicLeviPoints χ)
      (isClosed_unipotentPoints χ) (dynamicLeviPoints_le_normalizer_radical χ) π
  have hB : B.IsAdmissible :=
    (isAdmissible_iff_of_equiv e).mp (isAdmissible_dynamicNormalizedJacquet χ t ht π hπ)
  let W : Submodule ℂ (RationalPoint F G.X → ℂ) :=
    { carrier := {g | ∃ gP ∈ coefficientFunctionSpace B, IsDynamicConstantTerm χ t g gP}
      zero_mem' := ⟨0, Submodule.zero_mem _, isDynamicConstantTerm_zero χ t⟩
      add_mem' := fun ⟨gP, hg, h₁⟩ ⟨hP, hh, h₂⟩ =>
        ⟨gP + hP, Submodule.add_mem _ hg hh, h₁.add χ t h₂⟩
      smul_mem' := fun c _ ⟨gP, hg, h₁⟩ =>
        ⟨c • gP, Submodule.smul_mem _ c hg, h₁.smul χ t c⟩ }
  have hle : coefficientFunctionSpace π ≤ W := by
    refine iSup_le fun ℓ => ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨D.coefficientConstantTerm π.representation b (dynamicParabolicModulus χ) ℓ v,
      hb.coefficientConstantTerm_mem_coefficientFunctionSpace hA _ hδ ℓ v,
      isDynamicConstantTerm_coefficientConstantTerm χ t ht π.representation hπ hb ℓ v⟩
  obtain ⟨fP, hfP, hterm⟩ := hle hf
  have hright := isRightFinite_of_mem_coefficientFunctionSpace hB _
    (dynamicCocharSubgroup_central χ t) hfP
  rw [coefficientFunctionSpace_eq_of_equiv e, dynamicConstantTerm_eq χ t hright hterm]
  exact hfP

/-- The same coefficient statement when the Levi and radical are given by
equal subgroups of rational points. -/
theorem dynamicConstantTerm_comp_subgroupCongr_mem_coefficientFunctionSpace
    {U M : Subgroup (RationalPoint F G.X)} (hU : IsClosed (U : Set (RationalPoint F G.X)))
    (hMU : M ≤ Subgroup.normalizer U) (eU : unipotentPoints χ = U)
    (eM : M = dynamicLeviPoints χ) {f : RationalPoint F G.X → ℂ}
    (hf : f ∈ coefficientFunctionSpace π) :
    (dynamicConstantTerm χ t f ∘ MulEquiv.subgroupCongr eM) ∈
      coefficientFunctionSpace ((normalizedJacquetFunctor U M hU hMU).obj π) := by
  subst U M
  exact dynamicConstantTerm_mem_coefficientFunctionSpace_normalizedJacquet χ t ht π hπ hf

end Langlands.Jacquet
