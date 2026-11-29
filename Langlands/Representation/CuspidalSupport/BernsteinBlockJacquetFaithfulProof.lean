import Langlands.Representation.CuspidalSupport.AdmissibleOppositeJacquetHom
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorReduction
import Langlands.Representation.CuspidalSupport.InducedProgeneratorIndependenceProof
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.Exponents.LeviParabolicFunctorsExactProof
import Langlands.Representation.Filtration.ExactSmoothSubquotients

/-! # Renard VI.10.3, Proposition: Jacquet detection on a Bernstein block -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

open RepresentedParabolic

universe uF uV uH

private theorem exists_nonzero_projective_lift {H : Type uH} [Group H] [TopologicalSpace H]
    {B S Q : SmoothRep.{0, uH, uV} ℂ H} [Projective B] (s : B ⟶ Q) (hs : s ≠ 0)
    (q : S ⟶ Q) [Epi q] : ∃ f : B ⟶ S, f ≠ 0 := by
  let f := Projective.factorThru s q
  have hcomp : f ≫ q = s := Projective.factorThru_comp s q
  refine ⟨f, fun h => hs ?_⟩
  rw [← hcomp, h, zero_comp]

section Transport

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [T2Space F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

private local instance : TopologicalSpace (rationalPoints G) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

set_option maxHeartbeats 800000 in
private theorem exists_nonzero_leviJacquet_of_related
    (hG : IsConnectedReductive G)
    {P M N Q L U : GroupScheme (Spec (CommRingCat.of F))}
    (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
    (q : Q ⟶ G) (lQ : L ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ))
    (g : rationalPoints G) (φ : M ≅ L)
    (hφ : φ.hom ≫ lQ ≫ q = l ≫ p ≫ (G.innerIso g).hom) :
    haveI := hl.isConnectedReductive.isAffineHom
    haveI : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
    haveI := hl.isConnectedReductive.smooth
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    letI := leviPointTopology lQ hlQ
    ∀ (e : rationalPoints L ≃ₜ* rationalPoints M),
      (∀ x, e x = rationalPoints.map φ.inv x) →
    ∀ (π : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints M)), π.IsIrreducible → IsSupercuspidal π →
    ∀ (ρ₀ : SmoothRep.{0, uF, max uF uV} ℂ (Plancherel.rationalCommonNormKernel M)),
      ρ₀.IsIrreducible →
    ∀ (j : ρ₀ ⟶ SmoothRep.restrictSubgroup (Plancherel.rationalCommonNormKernel M) π),
      Function.Injective (SmoothRep.hom j) →
    Projective (rationalNormKernelSummandInduction M ρ₀) →
    ∀ (A : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)), A.IsAdmissible →
    ∀ (σ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints L))
      (t : (leviJacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj A ⟶ σ),
      Function.Surjective (SmoothRep.hom t) →
    ∀ (s : SmoothRep.pullback e (rationalNormKernelSummandInduction M ρ₀) ⟶ σ),
      (∃ x, SmoothRep.hom s x ≠ 0) →
    ∃ f' : rationalNormKernelSummandInduction M ρ₀ ⟶
        (leviJacquetFunctor p l r hp hr hl hmul).obj A, f' ≠ 0 := by
  have := hl.isConnectedReductive.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have := hl.isConnectedReductive.smooth
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  let : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
  intro e he π hπ hsc ρ₀ hρ₀ j hj hProj A hAdm σ t ht s hs
  let B := rationalNormKernelSummandInduction M ρ₀
  have : Projective (SmoothRep.pullback e B) :=
    ((SmoothRep.pullbackEquivalence e).map_projective_iff B).mpr hProj
  have : Epi t := (SmoothRep.epi_iff_surjective t).mpr ht
  obtain ⟨f, hf⟩ := exists_nonzero_projective_lift s
    ((smoothRep_ne_zero_iff_exists_apply_ne_zero s).mpr hs) t
  let pOpp := oppositeLeviParabolic hG p l hp hl
  let qOpp := oppositeLeviParabolic hG q lQ hq hlQ
  have hOpp : φ.hom ≫ qOpp.levi ≫ qOpp.inclusion =
      pOpp.levi ≫ pOpp.inclusion ≫ (G.innerIso g).hom := by
    rw [qOpp.levi_comp, ← Category.assoc pOpp.levi pOpp.inclusion, pOpp.levi_comp]
    exact hφ
  obtain ⟨comparison⟩ := inducedProgeneratorIndependence.{uF, max uF uV}
    F G hG pOpp.parabolic M pOpp.radical qOpp.parabolic L qOpp.radical
    pOpp.inclusion pOpp.levi pOpp.unipotent pOpp.isParabolic pOpp.isLevi pOpp.isRadical
    pOpp.multiplication qOpp.inclusion qOpp.levi qOpp.unipotent qOpp.isParabolic qOpp.isLevi
    qOpp.isRadical qOpp.multiplication g φ hOpp e he π hπ hsc ρ₀ hρ₀ j hj
  let adjQ := oppositeLeviInductionHomEquivJacquetOfAdmissible.{uF, uV} hG
    q lQ rQ hq hlQ hrQ hmulQ qOpp A hAdm (SmoothRep.pullback e B)
  let fQ := adjQ.symm f
  have hfQ : fQ ≠ 0 := fun hz => hf (adjQ.symm.injective (hz.trans (map_zero _).symm))
  let adjP := oppositeLeviInductionHomEquivJacquetOfAdmissible.{uF, uV} hG
    p l r hp hl hr hmul pOpp A hAdm B
  refine ⟨adjP (comparison.hom ≫ fQ), fun hz => hfQ ?_⟩
  have hcomp := adjP.injective (hz.trans (map_zero adjP).symm)
  rwa [Preadditive.IsIso.comp_left_eq_zero] at hcomp

end Transport

section Standard

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

private local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
private local instance : T2Space F := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
private local instance : TopologicalSpace (rationalPoints G) := pointTopology
private local instance (I : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
private local instance (I : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν I).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left
private local instance (I : Finset (SimpleRoot i ν)) :
    LocallyOfFiniteType (bernsteinLeviScheme i ν I).X.hom := by
  rw [← (Standard.leviHom i ν (rootSet i ν I)).hom.hom.w]
  infer_instance
private local instance (I : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν I)) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

set_option maxHeartbeats 800000 in
private theorem exists_nonzero_representedJacquet_of_inertialSupport
    (a : BernsteinCuspidalDatum.{uF, max uF uV} i ν family)
    (ρ₀ : SmoothRep.{0, uF, max uF uV} ℂ
      (Plancherel.rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)))
    (hρ₀ : ρ₀.IsIrreducible)
    (j : ρ₀ ⟶ SmoothRep.restrictSubgroup
      (Plancherel.rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)) a.representation)
    (hj : Function.Injective (SmoothRep.hom j))
    (A : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)) (hA : A.IsIrreducible)
    (hSupport : IsBernsteinInertialSupport i ν family (bernsteinInertialClass i ν family a) A)
    (hProj : Projective (rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀)) :
    ∃ f : rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀ ⟶
        (bernsteinStandardFaithfulRepresentedJacquetFunctor.{uF, uV} i ν family a.roots).obj A,
      f ≠ 0 := by
  obtain ⟨c, ⟨cc, hrel⟩, hcq⟩ :=
    exists_related_jacquet_quotient_of_inertialSupport.{uF, uV} i ν family
      leviInductionNoSupercuspidalSubquotient.{uF, max uF uV} a A hSupport
  obtain ⟨t, ht⟩ := exists_surjective_bernsteinStandardRepresentedJacquet_of_isQuotient.{uF, uV}
    i ν family c.roots c.representation A hcq
  obtain ⟨s, hs⟩ := exists_ne_zero_pullback_rationalNormKernelSummandInduction.{uF, uV}
    i ν family a c cc.iso hrel ρ₀ hρ₀ j hj
  have hφ : cc.iso.hom ≫ Standard.leviToParabolic i ν (rootSet i ν c.roots) ≫
        Standard.parabolicHom i ν (rootSet i ν c.roots) =
      Standard.leviToParabolic i ν (rootSet i ν a.roots) ≫
        Standard.parabolicHom i ν (rootSet i ν a.roots) ≫ (G.innerIso cc.point).hom := by
    rw [Standard.leviToParabolic_comp, ← Category.assoc, Standard.leviToParabolic_comp]
    exact cc.commutes.symm
  let hP := bernsteinStandardRepresentativesGeometric i ν family a.roots
  let hQ := bernsteinStandardRepresentativesGeometric i ν family c.roots
  have hAdm := rationalPointsIrreducibleAdmissible.{uF, max uF uV} F G family.connectedReductive A hA
  have h := exists_nonzero_leviJacquet_of_related.{uF, uV} family.connectedReductive
    (Standard.parabolicHom i ν (rootSet i ν a.roots))
    (Standard.leviToParabolic i ν (rootSet i ν a.roots))
    (Standard.unipotentToParabolic i ν (rootSet i ν a.roots))
    hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
    (Standard.parabolicHom i ν (rootSet i ν c.roots))
    (Standard.leviToParabolic i ν (rootSet i ν c.roots))
    (Standard.unipotentToParabolic i ν (rootSet i ν c.roots))
    hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2 cc.point cc.iso hφ (rationalPointIso cc.iso).symm
    (fun _ => rfl) a.representation a.irreducible (a.isSupercuspidal i ν family) ρ₀ hρ₀ j hj
    hProj A hAdm c.representation t ht s hs
  let J := leviJacquetFunctor.{uF, max uF uV}
    (Standard.parabolicHom i ν (rootSet i ν a.roots))
    (Standard.leviToParabolic i ν (rootSet i ν a.roots))
    (Standard.unipotentToParabolic i ν (rootSet i ν a.roots))
    hP.1 hP.2.2.1 hP.2.1 hP.2.2.2
  have hJ : bernsteinStandardFaithfulRepresentedJacquetFunctor.{uF, uV} i ν family a.roots = J := rfl
  rw [hJ]
  obtain ⟨f, hf⟩ := h
  refine ⟨?_, ?_⟩
  · with_reducible exact f
  · with_reducible exact hf

omit [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 800000 in
private theorem exists_nonzero_literalJacquet_of_subquotient
    (I : Finset (SimpleRoot i ν))
    (B : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints (bernsteinLeviScheme i ν I)))
    [Projective B] {A X : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)}
    (hAX : SmoothRep.IsSubquotient A X)
    (f : B ⟶ (bernsteinStandardFaithfulRepresentedJacquetFunctor.{uF, uV} i ν family I).obj A)
    (hf : f ≠ 0) :
    ∃ g : bernsteinLiteralLeviRep i ν I B ⟶
        (normalizedJacquetFunctor (unipotent i ν I) (levi i ν I) (family.closedUnipotent I)
          (family.decomposition I).levi_le_normalizer).obj X, g ≠ 0 := by
  let hP := bernsteinStandardRepresentativesGeometric i ν family I
  let J := bernsteinStandardFaithfulRepresentedJacquetFunctor.{uF, uV} i ν family I
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J := by
    intro _ _ _ g h hg hh hgh
    have hex := (leviParabolicFunctorsExact.{uF, max uF uV} F G family.connectedReductive _ _ _
      (Standard.parabolicHom i ν (rootSet i ν I))
      (Standard.leviToParabolic i ν (rootSet i ν I))
      (Standard.unipotentToParabolic i ν (rootSet i ν I))
      hP.1 hP.2.1 hP.2.2.1 hP.2.2.2).2 g h ⟨hg, hh, hgh⟩
    exact ⟨hex.1, hex.2.2, hex.2.1⟩
  obtain ⟨S, m, d, hm, hd⟩ := SmoothRep.isSubquotient_iff_exists.mp
    (ExactSmoothTransport.map_isSubquotient J hJ hAX)
  have : Mono m := (SmoothRep.mono_iff_injective m).mpr hm
  have : Epi d := (SmoothRep.epi_iff_surjective d).mpr hd
  obtain ⟨fS, hfS⟩ := exists_nonzero_projective_lift f hf d
  let e := leviRationalPointHomeomorph i ν I
  let jX := m ≫ (bernsteinStandardFaithfulRepresentedJacquetIso i ν family I X).hom
  have : Mono jX := inferInstanceAs (Mono (m ≫
    (bernsteinStandardFaithfulRepresentedJacquetIso i ν family I X).hom))
  let fX := fS ≫ jX
  have hfX : fX ≠ 0 := by
    intro hz
    apply hfS
    apply (cancel_mono jX).mp
    rwa [zero_comp]
  obtain ⟨b, hb⟩ := (smoothRep_ne_zero_iff_exists_apply_ne_zero fX).mp hfX
  let g := (SmoothRep.pullbackFunctor e.symm).map fX
  have hg : g ≠ 0 := (smoothRep_ne_zero_iff_exists_apply_ne_zero g).mpr ⟨b, hb⟩
  let iso := SmoothRep.pullbackSymmIso e
    ((normalizedJacquetFunctor (unipotent i ν I) (levi i ν I) (family.closedUnipotent I)
          (family.decomposition I).levi_le_normalizer).obj X)
  refine ⟨g ≫ iso.hom, ?_⟩
  intro hz
  exact hg ((@Preadditive.IsIso.comp_right_eq_zero _ _ _ _ _ _ g iso.hom iso.isIso_hom).mp hz)

end Standard

/-- The norm-kernel summand induction of a cuspidal datum has a nonzero map to the
standard Jacquet module of every nonzero object in the datum's Bernstein block. -/
theorem bernsteinBlockJacquetFaithful : BernsteinBlockJacquetFaithfulStatement.{uF, uV} := by
  intro F _ _ _ _ G _ _ T i ν _ _ family a ρ₀ hρ₀ j hj X hX
  obtain ⟨A, hA, hAX⟩ := SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial X.obj
  have hProj := projective_rationalNormKernelSummandInduction_of_datum.{uF, uV}
    i ν family BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence a ρ₀ j hj
  have := hProj
  obtain ⟨f, hf⟩ := exists_nonzero_representedJacquet_of_inertialSupport.{uF, uV}
    i ν family a ρ₀ hρ₀ j hj A hA (X.property A hA hAX) hProj
  exact exists_nonzero_literalJacquet_of_subquotient.{uF, uV}
    i ν family a.roots _ hAX f hf

end Langlands.CuspidalSupport
