import Langlands.Cohomology.ArtinComparison.ElementaryFibrationTopology
import Langlands.Cohomology.PlaneBranchedCoverCohomology
import Langlands.AlgebraicGeometry.PointTopology.AffineBasicOpenPointCriteriaProof
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.AlgebraicGeometry.PointTopology.AffineWeilRestrictionMaps
import Langlands.AlgebraicGeometry.PointTopology.FiniteAffinePointFibers
import Langlands.AlgebraicGeometry.PointTopology.NormedFinitePointProper
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.Field
import WeilConjectures.AlgebraicGeometry.Curve.Compactification
import WeilConjectures.Mathlib.RingTheory.NoetherNormalization

/-! # Finite projections of punctured complex curves -/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology Set
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Cohomology.PlaneBranchedCover
open scoped nonZeroDivisors

set_option autoImplicit false

namespace Langlands.Cohomology.ArtinComparison

private theorem exists_etale_localization {P A : Type} [CommRing P] [IsDomain P] [CharZero P]
    [IsNoetherianRing P]
    [CommRing A] [IsDomain A] [Algebra P A] [FaithfulSMul P A] [Module.Finite P A] :
    ∃ a : A, a ≠ 0 ∧ Algebra.Etale P (Localization.Away a) := by
  let K := FractionRing P
  let L := FractionRing A
  let : Algebra K L := FractionRing.liftAlgebra P L
  have : IsScalarTower P K L := FractionRing.isScalarTower_liftAlgebra P L
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective P K)
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing P A K L
  have : Algebra.IsSeparable K L := inferInstance
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.of_isLocalization P⁰
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FormallyEtale P L := Algebra.FormallyEtale.comp P K L
  have : IsLocalization (⊥ : Ideal A).primeCompl L := by
    rw [Ideal.primeCompl_bot]
    infer_instance
  have : Algebra.IsEtaleAt P (⊥ : Ideal A) := by
    let e := IsLocalization.algEquiv (⊥ : Ideal A).primeCompl (Localization.AtPrime (⊥ : Ideal A)) L
    exact Algebra.FormallyEtale.of_equiv (e.restrictScalars P).symm
  have : Algebra.FinitePresentation P A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨a, ha, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := P) (⊥ : Ideal A)
  exact ⟨a, by simpa using ha, he⟩

private theorem isLocalHomeomorph_precomp_of_etale {P A : Type} [CommRing P] [CommRing A]
    [Algebra ℂ P] [Algebra ℂ A] [Algebra P A] [IsScalarTower ℂ P A] [Algebra.FiniteType ℂ P]
    [Algebra.Etale P A] : IsLocalHomeomorph (AlgPoint.precomp (S := ℂ) (IsScalarTower.toAlgHom ℂ P A)) := by
  let k := IsScalarTower.toAlgHom ℂ P A
  let f := ringTestMap ℂ k
  have : Etale f.left := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap P A)))
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 ((RingHom.etale_algebraMap).2 inferInstance)
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  have hC : IsHenselianValuedField ℂ :=
    CompleteHenselian.isHenselianValuedField_of_rpow (RingHom.id ℂ) zero_lt_one le_rfl (fun z => by simp)
  have hf := henselianEtalePointLocalHomeomorph ℂ hC (ringTest ℂ A) (ringTest ℂ P) f
  change @IsLocalHomeomorph _ _ (schemePointTopology ℂ (ringTest ℂ A) ℂ)
    (schemePointTopology ℂ (ringTest ℂ P) ℂ)
    (fun p : RingPoint ℂ (ringTest ℂ A) ℂ => p ≫ f) at hf
  rw [schemePointTopology_eq_affine ℂ (ringTest ℂ A) ℂ,
    schemePointTopology_eq_affine ℂ (ringTest ℂ P) ℂ] at hf
  let eA := spectrumAlgebraPointHomeomorph ℂ ℂ A
  let eP := spectrumAlgebraPointHomeomorph ℂ ℂ P
  have hn (p : RingPoint ℂ (ringTest ℂ A) ℂ) : eP (p ≫ f) = AlgPoint.precomp k (eA p) :=
    affineRingPointEquiv_postcomp_ringTestMap ℂ k p
  have heq : AlgPoint.precomp (S := ℂ) k = eP ∘ (fun p : RingPoint ℂ (ringTest ℂ A) ℂ => p ≫ f) ∘ eA.symm := by
    funext y
    change AlgPoint.precomp k y = eP (eA.symm y ≫ f)
    rw [hn, eA.apply_symm_apply]
  rw [heq]
  exact eP.isLocalHomeomorph.comp (hf.comp eA.symm.isLocalHomeomorph)

local notation "LineRing" => MvPolynomial Unit ℂ

/-- The complex-point projection given by the image of the affine-line coordinate. -/
def finiteLineProjection (A : Type) [CommRing A] [Algebra ℂ A] [Algebra LineRing A] :
    C(AlgPoint ℂ A ℂ, ℂ) :=
  ⟨fun x => x (algebraMap LineRing A (MvPolynomial.X ())), AlgPoint.continuous_eval _⟩

/-- The complex points of a domain finite over the affine line form a finite branched
cover under the coordinate projection, provided the inclusion of the polynomial ring
is injective. -/
theorem isFiniteBranchedCover_finiteLineProjection (A : Type) [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra LineRing A] [IsScalarTower ℂ LineRing A]
    [FaithfulSMul LineRing A] [Module.Finite LineRing A] :
    IsFiniteBranchedCover (finiteLineProjection A) := by
  let e := lineCoordinateHomeomorph ℂ ℂ
  let k := IsScalarTower.toAlgHom ℂ LineRing A
  let Ψ := finiteLineProjection A
  have hclosed : IsClosedMap Ψ := e.isClosedMap.comp
    (AlgPoint.isProperMap_precomp_of_moduleFinite (R := ℂ) (A := LineRing) (B := A) (L := ℂ)).isClosedMap
  have hfin (z : ℂ) : (⇑Ψ ⁻¹' {z}).Finite := by
    have : Finite {y : AlgPoint ℂ A ℂ // AlgPoint.precomp k y = e.symm z} :=
      AlgPoint.finite_precomp_fiber_of_moduleFinite (A := LineRing) (B := A) (e.symm z)
    have heq : ⇑Ψ ⁻¹' {z} = {y | AlgPoint.precomp k y = e.symm z} := by
      ext y
      change e (AlgPoint.precomp k y) = z ↔ AlgPoint.precomp k y = e.symm z
      exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply z).symm),
        fun h => (congrArg e h).trans (e.apply_symm_apply z)⟩
    rw [heq]
    exact Set.finite_coe_iff.mp this
  refine ⟨hclosed, hfin, ?_⟩
  obtain ⟨a, ha, he⟩ := exists_etale_localization (P := LineRing) (A := A)
  obtain ⟨r, hr, hdiv⟩ := (Algebra.IsIntegral.isIntegral (R := LineRing) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)
  let q := MvPolynomial.uniqueAlgEquiv ℂ Unit r
  let B : Set ℂ := {z | q.IsRoot z}
  have hB : B.Finite := Polynomial.finite_setOfPred_isRoot
    (fun h => hr ((MvPolynomial.uniqueAlgEquiv ℂ Unit).injective (h.trans (map_zero _).symm)))
  have heval (x : AlgPoint ℂ A ℂ) : Polynomial.eval (Ψ x) q = x (k r) := by
    have hx : (fun _ : Unit => Ψ x) = fun i => (AlgPoint.precomp k x) (MvPolynomial.X i) := by
      funext i
      cases i
      rfl
    calc
      Polynomial.eval (Ψ x) q = MvPolynomial.eval (fun _ : Unit => Ψ x) r :=
        MvPolynomial.eval₂_const_uniqueAlgEquiv (φ := RingHom.id ℂ)
      _ = x (k r) := by
        rw [hx]
        exact (DFunLike.congr_fun (MvPolynomial.aeval_unique (AlgPoint.precomp k x).toAlgHom) r).symm
  refine ⟨B, hB, hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => hfin z) ?_⟩
  let L := Localization.Away a
  have : Algebra.Etale LineRing L := he
  have : IsScalarTower ℂ LineRing L := IsScalarTower.to₁₂₄ ℂ LineRing A L
  let loc := AlgPoint.precomp (S := ℂ) (Algebra.algHom ℂ A L)
  have hloc : IsLocalHomeomorph loc :=
    (AlgPoint.isOpenEmbedding_precomp_away (R := ℂ) (L := L) (S := ℂ) a).isLocalHomeomorph
  have hcomp : IsLocalHomeomorph (⇑Ψ ∘ loc) := by
    have hp := e.isLocalHomeomorph.comp (isLocalHomeomorph_precomp_of_etale (P := LineRing) (A := L))
    convert hp using 1
    funext x
    change x (algebraMap A L (algebraMap LineRing A (MvPolynomial.X ()))) =
      x (algebraMap LineRing L (MvPolynomial.X ()))
    rw [IsScalarTower.algebraMap_apply LineRing A L]
  have hcomp' : IsLocalHomeomorphOn (⇑Ψ ∘ loc) Set.univ := hcomp.isLocalHomeomorphOn
  have hloc' : IsLocalHomeomorphOn loc Set.univ := hloc.isLocalHomeomorphOn
  have hlocal := hcomp'.of_comp_right hloc'
  rw [Set.image_univ] at hlocal
  apply hlocal.mono
  intro x hx
  change x ∈ Set.range (basicOpenPointMap ℂ ℂ A a)
  rw [range_basicOpenPointMap]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply hx
  change Polynomial.eval (Ψ x) q = 0
  rw [heval]
  obtain ⟨c, hc⟩ := hdiv
  change x (algebraMap LineRing A r) = 0
  rw [hc, ← AlgPoint.toAlgHom_apply, map_mul, AlgPoint.toAlgHom_apply, hz, zero_mul]

private theorem affine_integral_of_curveCompactification (Y : Over (Spec (.of ℂ)))
    [Nonempty Y.left] (hY : HasRelativeCurveCompactification Y.hom) :
    IsAffine Y.left ∧ IsIntegral Y.left ∧ SmoothOfRelativeDimension 1 Y.hom := by
  obtain ⟨P, D, j, i, p, hj, _, hfp, hcompl, hsm, hpr, hirr, _, _, hsurj⟩ := hY
  have : IrreducibleSpace P := GeometricallyIrreducible.irreducibleSpace_of_subsingleton p
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hdim : topologicalKrullDim P = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension p 1
  have : IsConnectedCurve p := {
    krullDim_le_one := hdim.le
    connectedSpace := inferInstance
    krullDim_eq_one := hdim }
  have hne : j.opensRange ≠ ⊤ := by
    obtain ⟨d, _⟩ := (i ≫ p).surjective (IsLocalRing.closedPoint ℂ)
    intro htop
    have hd : i d ∈ j.opensRange := by rw [htop]; trivial
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, hcompl] at hd
    exact hd ⟨d, rfl⟩
  have : IsAffine j.opensRange := IsConnectedCurve.isAffine_of_ne_top p _ hne
  have : AlgebraicGeometry.IsReduced P := isReduced_of_smooth p
  have : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  refine ⟨IsAffine.of_isIso j.isoOpensRange.hom, isIntegral_of_isOpenImmersion j, ?_⟩
  have h : SmoothOfRelativeDimension (0 + 1) (j ≫ p) :=
    smoothOfRelativeDimension_comp (f := j) 0 1 p
  rw [hfp] at h
  exact h

/-- Complex points of a punctured curve are Hausdorff and admit a finite branched
covering of the complex affine line. -/
theorem exists_finiteBranchedCover_complexPoints (Y : Over (Spec (.of ℂ)))
    [LocallyOfFiniteType Y.hom] (hY : HasRelativeCurveCompactification Y.hom) :
    T2Space (complexPoints Y) ∧ ∃ Ψ : C(complexPoints Y, ℂ), IsFiniteBranchedCover Ψ := by
  cases isEmpty_or_nonempty Y.left with
  | inl h =>
    have : IsEmpty (complexPoints Y) := ⟨fun y => h.false (y.left (IsLocalRing.closedPoint ℂ))⟩
    refine ⟨inferInstance, ContinuousMap.const _ 0, ?_, ?_, ∅, Set.finite_empty, ?_⟩
    · intro s _
      simp [Set.eq_empty_of_isEmpty s]
    · intro z
      exact Set.toFinite _
    · exact IsCoveringMapOn.of_isEmpty _ _
  | inr h =>
    obtain ⟨hAff, hInt, hSm⟩ := affine_integral_of_curveCompactification Y hY
    let A := AffineCoordinateRing ℂ Y
    have : IsDomain A := inferInstanceAs (IsDomain Γ(Y.left, ⊤))
    have hdim : ringKrullDim A = 1 := by
      have h := IsHomeomorph.topologicalKrullDim_eq _
        (Scheme.homeoOfIso Y.left.isoSpec).isHomeomorph
      change topologicalKrullDim Y.left = topologicalKrullDim (PrimeSpectrum A) at h
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← h]
      exact topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.hom 1
    obtain ⟨g, hg, hfin⟩ :=
      exists_finite_inj_algHom_mvPolynomial_of_ringKrullDim_eq ℂ A 1 (by simpa using hdim)
    let e := MvPolynomial.renameEquiv ℂ finOneEquiv.symm
    let k : LineRing →ₐ[ℂ] A := g.comp e.toAlgHom
    let : Algebra LineRing A := k.toRingHom.toAlgebra
    have : IsScalarTower ℂ LineRing A := IsScalarTower.of_algebraMap_eq fun z => (k.commutes z).symm
    have : FaithfulSMul LineRing A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (hg.comp e.injective)
    have : Module.Finite LineRing A := RingHom.finite_algebraMap.mp
      (RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ e.surjective))
    let η : complexPoints Y ≃ₜ AlgPoint ℂ A ℂ := by
      change @Homeomorph _ _ (schemePointTopology ℂ Y ℂ) _
      rw [schemePointTopology_eq_affine]
      exact affineSchemePointHomeomorph ℂ Y ℂ
    let Ψ := finiteLineProjection A
    obtain ⟨hclosed, hfiber, B, hB, hcover⟩ := isFiniteBranchedCover_finiteLineProjection A
    refine ⟨η.isEmbedding.t2Space, Ψ.comp ⟨η, η.continuous⟩, hclosed.comp η.isClosedMap,
      ?_, B, hB, hcover.comp_homeomorph η⟩
    intro z
    change (η ⁻¹' (⇑Ψ ⁻¹' {z})).Finite
    exact (hfiber z).preimage η.injective.injOn

end Langlands.Cohomology.ArtinComparison
