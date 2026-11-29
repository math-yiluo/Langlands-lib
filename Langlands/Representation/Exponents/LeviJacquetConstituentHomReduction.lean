import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelCentralFiniteIndex
import Langlands.Representation.Exponents.RepresentedCompactRestrictionSupercuspidal
import Langlands.Representation.Exponents.RepresentedSupercuspidalSubquotientRealizationReduction
import Langlands.Representation.Exponents.LeviFrobeniusReciprocityProof
import Langlands.Representation.Exponents.LeviCarrierTransport
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Filtration.ExactConstituentExtraction

/-! # From represented Jacquet constituents to intertwiners -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance constituentHomAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M U : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G)
  (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
  (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
  (hmul : IsIso (subgroupMultiplication l r))

include hG

/-- A nonzero quotient of the actual normalized Jacquet module, equivalent
to the inducing representation, gives a nonzero actual intertwiner by
represented Frobenius reciprocity. Carrier universes may differ. -/
theorem exists_nonzeroIntertwiner_to_leviInduction_of_quotient_equiv
    (π : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    letI := leviPointTopology l hl
    ∀ (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
      (D : SmoothRep.{0, u, w} ℂ (rationalPoints M)),
      σ.IsIrreducible →
      D.representation.Equiv σ.representation →
      SmoothRep.IsQuotient D ((leviJacquetFunctor p l r hp hr hl hmul).obj π) →
      ∃ (f : π.representation.IntertwiningMap
          ((leviInductionFunctor p l r hp hr hl hmul).obj σ).representation)
        (x : π), f x ≠ 0 := by
  let := leviPointTopology l hl
  intro σ D hσ eD hq
  let : σ.representation.IsIrreducible := hσ
  let : Nontrivial σ :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints M)) σ.representation.asModule
  obtain ⟨q, hq⟩ := hq
  let φ := eD.toIntertwiningMap.comp (SmoothRep.hom q)
  have hφ : φ ≠ 0 := by
    intro hz
    obtain ⟨s, hs⟩ := exists_ne (0 : σ)
    obtain ⟨x, hx⟩ := hq (eD.symm s)
    have he := congrArg (fun t => t x) hz
    change eD (SmoothRep.hom q x) = 0 at he
    rw [hx, eD.apply_symm_apply] at he
    exact hs he
  obtain ⟨E, _⟩ := leviFrobeniusReciprocity k G hG P M U p l r hp hl hr hmul π σ
  let f := E.symm φ
  have hf : f ≠ 0 := by
    intro hz
    apply hφ
    have he := congrArg E hz
    simpa only [f, E.apply_symm_apply, map_zero] using he
  have hex : ∃ x : π, f x ≠ 0 := by
    by_contra hz
    push Not at hz
    apply hf
    ext x
    exact hz x
  obtain ⟨x, hx⟩ := hex
  exact ⟨f, x, hx⟩

/-- An irreducible supercuspidal subquotient of an admissible actual Jacquet
module supplies an intertwiner into induction of any equivalent carrier.
Compact norm-kernel coefficients give the needed quotient of the Jacquet module. -/
theorem exists_nonzeroIntertwiner_to_leviInduction_of_subquotient_equiv
    (π : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
      (D : SmoothRep.{0, u, w} ℂ (rationalPoints M)),
      σ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj σ)) →
      D.representation.Equiv σ.representation →
      ((leviJacquetFunctor p l r hp hr hl hmul).obj π).IsAdmissible →
      SmoothRep.IsSubquotient D ((leviJacquetFunctor p l r hp hr hl hmul).obj π) →
      ∃ (f : π.representation.IntertwiningMap
          ((leviInductionFunctor p l r hp hr hl hmul).obj σ).representation)
        (x : π), f x ≠ 0 := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro σ D hσ hσsc eD hA hsub
  have hD : D.IsIrreducible := (isIrreducible_iff_of_equiv eD).mpr hσ
  have hDsc (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
      (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
      (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
      (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
      (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)) (hproper : ¬ IsIso p₁) :
      Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj D) :=
    (jacquet_subsingleton_iff_of_equiv p₁ l₁ r₁ hp₁ hl₁ hr₁ hmul₁ eD).mpr
      (hσsc P₁ M₁ U₁ p₁ l₁ r₁ hp₁ hl₁ hr₁ hmul₁ hproper)
  have hcompact := compactRestriction_of_isSupercuspidal parabolicDynamic standardCocharacter
    relativeRootSystem BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
    hl.isConnectedReductive D hDsc
  have hindex := CuspidalSupport.rationalCommonNormKernel_sup_center_finiteIndex
    k M hl.isConnectedReductive
  have hq := (representedSupercuspidalSubquotientRealizationReduction k M hl.isConnectedReductive
    ((leviJacquetFunctor p l r hp hr hl hmul).obj π) D hindex hA hD hcompact hsub).2
  exact exists_nonzeroIntertwiner_to_leviInduction_of_quotient_equiv
    hG p l r hp hl hr hmul π σ D hσ eD hq

/-- A specified graded factor equivalent to a supercuspidal inducing
representation supplies a nonzero intertwiner from an admissible Jacquet module. -/
theorem exists_nonzeroIntertwiner_to_leviInduction_of_graded_equiv
    (π : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M)),
      σ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj σ)) →
      ((leviJacquetFunctor p l r hp hr hl hmul).obj π).IsAdmissible →
      ∀ (n : ℕ)
        (s : ObjectRepFiltration
          ((leviJacquetFunctor p l r hp hr hl hmul).obj π).obj n) (j : Fin n),
        (s.gradedRepresentation j).ρ.Equiv σ.representation →
        ∃ (f : π.representation.IntertwiningMap
            ((leviInductionFunctor p l r hp hr hl hmul).obj σ).representation)
          (x : π), f x ≠ 0 := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro σ hσ hσsc hA n s j e
  exact exists_nonzeroIntertwiner_to_leviInduction_of_subquotient_equiv
    hG p l r hp hl hr hmul π σ (s.smoothGradedObject j) hσ hσsc e hA
    (s.smoothGradedObject_isSubquotient j)

end Langlands.Aubert.General.RepresentedParabolic
