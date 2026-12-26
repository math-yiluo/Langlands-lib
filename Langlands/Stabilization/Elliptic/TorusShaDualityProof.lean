import Langlands.Stabilization.Elliptic.TorusShaAssembly
import Langlands.Stabilization.Elliptic.TorusShaNatural
import Langlands.Stabilization.Elliptic.TorusShaPairingNatural
import Langlands.Stabilization.Elliptic.TorusShaGaloisNatural
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisProof
import Langlands.ClassFieldTheory.Global.RealFundamentalClassProof

/-! # Functorial duality of the localization kernels of tori, from the Galois description of
`ker¹` and the comparison at real places -/

noncomputable section

open scoped CategoryTheory.MonObj TensorProduct CategoryTheory.MonoidalCategory

namespace Langlands.Stabilization.Elliptic.TorusShaDualityProof

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme NumberField
open Langlands.ClassFieldTheory.Global Langlands.Stabilization.Coefficient
open GroupScheme.NumberFieldHasseKernel
open TorusShaAssembly TorusShaBridge TorusShaFinite TorusShaPairing TorusShaPairingNatural
open TorusShaGaloisNatural TorusShaLattice KerOneFiniteLevel GlobalTateNakayama
open TorusHasseConnecting

set_option autoImplicit false

section Cokernel

variable {F : Type} [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
  [FiniteDimensional F K] [IsGalois F K] [NumberField K]

/-- Naturality of the finite-level image computation, with the decomposition subgroups of the
standard places. -/
theorem cokernelHomologyEquiv_natural (hreal : RealFundamentalClassStatement.{0})
    {X Y : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K)}
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} Y]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} Y] (φ : X ⟶ Y)
    (x : Cokernel K X) :
    cokernelHomologyEquiv K hreal Y (TorusShaNatural.cokMap φ x) =
      TorusShaPairingNatural.homologyMap φ (decomp K) (cokernelHomologyEquiv K hreal X x) := by
  let : ∀ i, Fintype ((K ≃ₐ[F] K) ⧸ IdeleTensorSupport.blockSubgroup (TorusShaPlaces.wf K)
      (TorusShaPlaces.wi K) i) := fun _ => Fintype.ofFinite _
  let : ∀ i, Fintype (IdeleTensorSupport.blockSubgroup (TorusShaPlaces.wf K)
      (TorusShaPlaces.wi K) i) := fun _ => Fintype.ofFinite _
  have h := TorusShaNatural.cokernelEquiv_natural (φ := φ) (wf := TorusShaPlaces.wf K)
    (wi := TorusShaPlaces.wi K) (hwi := TorusShaPlaces.comap_wi K)
    (hinf := TorusShaPlaces.exists_lift_inr K hreal) x
  have key : ∀ r, QuotientAddGroup.quotientAddEquivOfEq (TorusShaPlaces.iSup_range_cores_eq K Y)
      (TorusShaNatural.homologyMap φ (IdeleTensorSupport.blockSubgroup (TorusShaPlaces.wf K)
        (TorusShaPlaces.wi K)) r) =
      TorusShaPairingNatural.homologyMap φ (decomp K)
        (QuotientAddGroup.quotientAddEquivOfEq (TorusShaPlaces.iSup_range_cores_eq K X) r) := by
    intro r
    induction r using Submodule.Quotient.induction_on with
    | H y => rfl
  exact (congrArg (QuotientAddGroup.quotientAddEquivOfEq
    (TorusShaPlaces.iSup_range_cores_eq K Y)) h).trans (key _)

end Cokernel

section Galois

variable {F : Type} [Field F] [NumberField F] {T D : CommGroupScheme (Spec (CommRingCat.of F))}
  (p : T ⟶ D) (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  (hsT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (hsD : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj D).toGrp)
  [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
  [IsAffine D.toGrp.X.left] [LocallyOfFiniteType D.toGrp.X.hom]

omit [IsAffine D.toGrp.X.left] [LocallyOfFiniteType D.toGrp.X.hom] in
theorem galoisKernelEquiv_mk (hT : IsTorus T.toGrp) (t : (tensorRep F T E).ρ.invariants) :
    (galoisKernelEquiv T E hsT hT (Submodule.Quotient.mk t)).1 =
      connecting T (Additive.toMul (evalFixed T E hsT t)) :=
  rfl

omit [IsAffine D.toGrp.X.left] [LocallyOfFiniteType D.toGrp.X.hom] in
theorem galoisKernelEquiv_zero (hT : IsTorus T.toGrp) :
    (galoisKernelEquiv T E hsT hT 0).1 = 1 := by
  change connecting T (Additive.toMul (evalFixed T E hsT 0)) = 1
  rw [map_zero, toMul_zero, map_one]

omit [IsGalois F E] [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
  [IsAffine D.toGrp.X.left] [LocallyOfFiniteType D.toGrp.X.hom] in
theorem evalFixed_natural [IsGalois F E] (t : (tensorRep F T E).ρ.invariants) :
    evalFixed D E hsD (((Rep.invariantsFunctor _ _).map
        (𝟙 (classRep F E) ⊗ₘ TorusShaLattice.latticeMap T p E)).hom t) =
      Additive.ofMul (fixedMap p (Additive.toMul (evalFixed T E hsT t))) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact congrArg Additive.toMul (evalTensor_natural p E hsT hsD t.1)

/-- **Naturality of the Galois description of the cokernel.** -/
theorem galoisKernelEquiv_natural (hT : IsTorus T.toGrp) (hD : IsTorus D.toGrp)
    (x : (tensorRep F T E).ρ.invariants ⧸ LinearMap.range ((Rep.invariantsFunctor _ _).map
      (ideleQuotientCoefficients F E ⊗ₘ 𝟙 (latRep F T E))).hom) :
    (galoisKernelEquiv D E hsD hD (TorusShaNatural.cokMap (TorusShaLattice.latticeMap T p E) x)).1 =
      h1Map (pointMap (CommGroupScheme.groupHom p) (AlgebraicClosure F))
        (pointMap_smul (CommGroupScheme.groupHom p)) (galoisKernelEquiv T E hsT hT x).1 := by
  induction x using Submodule.Quotient.induction_on with
  | H t =>
    change (galoisKernelEquiv D E hsD hD (Submodule.Quotient.mk (((Rep.invariantsFunctor _ _).map
      (𝟙 (classRep F E) ⊗ₘ TorusShaLattice.latticeMap T p E)).hom t))).1 = _
    rw [galoisKernelEquiv_mk, galoisKernelEquiv_mk, evalFixed_natural, toMul_ofMul,
      connecting_natural]

end Galois

section Char

variable {F : Type} [Field F] [NumberField F] (hS1 : NumberFieldHasseKernelGaloisStatement)
  (hreal : RealFundamentalClassStatement.{0})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
  [IsAffine T.toGrp.X.left] [Smooth T.toGrp.X.hom]
  (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [IsGalois F K]
  [NumberField K]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  [Module.Free (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T)]
  [Module.Finite (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T)]
  {M : Type} [AddCommGroup M] {ρ : Representation ℤ Gal(AlgebraicClosure F/F) M}
  (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
  (e : TorusPointsTensorGalois.latticeRepresentation F K T ≃+ M)
  (he : ∀ σ x, e ((TorusPointsTensorGalois.latticeRepresentation F K T).ρ (res K σ) x) =
    ρ σ (e x))
  (hE : (res (F := F) K).ker ≤ ρ.ker)

omit [IsAffine T.toGrp.X.left] [Smooth T.toGrp.X.hom] in
theorem cokernelCharEquiv_apply (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X] {e' : X ≃+ M}
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (he' : ∀ σ x, e' (X.ρ (res K σ) x) = ρ σ (e' x)) (hE : (res (F := F) K).ker ≤ ρ.ker)
    (x : Cokernel K X) (c : kerOne ρ hρ) :
    cokernelCharEquiv K hreal X hρ he' hE x c =
      shaCharEquiv X (decomp K) ((kerOneEquiv hρ he' hE).symm c) (cokernelHomologyEquiv K hreal X x) := by
  let : Finite (groupHomology.H1 X) := finite_H1 X
  let : Finite (groupHomology.H1 X ⧸ CharacterDuality.coresRange X (decomp K)) :=
    Finite.of_surjective _ (QuotientAddGroup.mk_surjective)
  exact homologyPairing_apply X (decomp K) (cokernelHomologyEquiv K hreal X x)
    ((kerOneEquiv hρ he' hE).symm c)

/-- The duality for one torus split by `K`, in equivariant coordinates `e` on the cocharacters
over `K`. -/
def charEquiv : NumberFieldHasseKernel F T.toGrp ≃ AddChar (kerOne ρ hρ) ℂ :=
  (hasseGaloisEquiv hS1 T.toGrp).trans ((galoisKernelEquiv T K hs hT).symm.trans
    (cokernelCharEquiv K hreal (TorusPointsTensorGalois.latticeRepresentation F K T) hρ he hE))

theorem charEquiv_eq (a : NumberFieldHasseKernel F T.toGrp) :
    charEquiv hS1 hreal T hT K hs hρ e he hE a =
      cokernelCharEquiv K hreal (TorusPointsTensorGalois.latticeRepresentation F K T) hρ he hE
        ((galoisKernelEquiv T K hs hT).symm (hasseGaloisEquiv hS1 T.toGrp a)) := by
  unfold charEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]

omit [FiniteDimensional F K]
  [Module.Free (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T)]
  [Module.Finite (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T)] in
include hS1 in
/-- Every torsor class has the Galois class of an invariant idèle-class tensor. -/
theorem exists_galoisKernelEquiv_eq (a : NumberFieldHasseKernel F T.toGrp) :
    ∃ x : Cokernel K (TorusPointsTensorGalois.latticeRepresentation F K T),
      (galoisKernelEquiv T K hs hT x).1 = galoisClass T.toGrp a := by
  refine ⟨(galoisKernelEquiv T K hs hT).symm (hasseGaloisEquiv hS1 T.toGrp a), ?_⟩
  rw [Equiv.apply_symm_apply]
  rfl

/-- The value of the duality at a torsor class, computed from any invariant idèle-class tensor
with the same Galois class. -/
theorem charEquiv_apply (a : NumberFieldHasseKernel F T.toGrp)
    (x : Cokernel K (TorusPointsTensorGalois.latticeRepresentation F K T))
    (hx : (galoisKernelEquiv T K hs hT x).1 = galoisClass T.toGrp a) (c : kerOne ρ hρ) :
    charEquiv hS1 hreal T hT K hs hρ e he hE a c =
      shaCharEquiv (TorusPointsTensorGalois.latticeRepresentation F K T) (decomp K)
        ((kerOneEquiv hρ he hE).symm c)
        (cokernelHomologyEquiv K hreal (TorusPointsTensorGalois.latticeRepresentation F K T) x) := by
  have hx' : (galoisKernelEquiv T K hs hT).symm (hasseGaloisEquiv hS1 T.toGrp a) = x := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  refine (congrArg (fun χ : AddChar (kerOne ρ hρ) ℂ => χ c)
    (charEquiv_eq hS1 hreal T hT K hs hρ e he hE a)).trans ?_
  refine (congrArg (fun y => cokernelCharEquiv K hreal
    (TorusPointsTensorGalois.latticeRepresentation F K T) hρ he hE y c) hx').trans ?_
  exact cokernelCharEquiv_apply hreal K
    (TorusPointsTensorGalois.latticeRepresentation F K T) hρ he hE x c

end Char

section Trivial

variable {F : Type} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- The Galois class of the trivial torsor class is the neutral class. -/
theorem galoisClass_trivial :
    galoisClass G (trivial (G := G)) = Endoscopy.TwistedConjugacy.neutral _ _ := by
  have h : ∀ σ, (Endoscopy.TwistedConjugacy.schemeValues (GroupScheme.Cocycle.coboundary (G := G)
      (U := GaloisCocycle.cover F (AlgebraicClosure F)) 1)).val σ = 1 := fun σ => by
    rw [Endoscopy.TwistedConjugacy.schemeValues_coboundary]
    exact (congrArg (fun y => 1 * y⁻¹) (map_one (GaloisPoint.conjugate F (AlgebraicClosure F) G σ))).trans
      (by rw [inv_one, mul_one])
  exact congrArg (Quotient.mk _) (Subtype.ext (funext h))

end Trivial

section Finite

variable {F : Type} [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
  [FiniteDimensional F K] [IsGalois F K] [NumberField K]

theorem finite_kerOne (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K))
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    {M : Type} [AddCommGroup M] {ρ : Representation ℤ Gal(AlgebraicClosure F/F) M}
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))) {e : X ≃+ M}
    (he : ∀ σ x, e (X.ρ (res K σ) x) = ρ σ (e x)) (hE : (res (F := F) K).ker ≤ ρ.ker) :
    Finite (kerOne ρ hρ) := by
  let : Finite (groupHomology.H1 X) := finite_H1 X
  let : Finite (groupHomology.H1 X ⧸ CharacterDuality.coresRange X (decomp K)) :=
    Finite.of_surjective _ QuotientAddGroup.mk_surjective
  have : Finite (CharacterDuality.sha X (Additive ℂˣ) (decomp K)) :=
    Finite.of_equiv _ (shaCharEquiv X (decomp K)).toEquiv.symm
  exact Finite.of_equiv _ (kerOneEquiv hρ he hE).toEquiv

end Finite

set_option maxHeartbeats 1000000 in
/-- **Functorial duality for the localization kernels of two tori**, from the Galois
description of `ker¹` and the comparison at real places. -/
theorem torusShaDuality (hS1 : NumberFieldHasseKernelGaloisStatement)
    (hreal : RealFundamentalClassStatement.{0}) : TorusShaDualityStatement := by
  intro F _ _ T D p hT hD M _ ρ e he τ hρ hτ f hf
  obtain ⟨E1, -, hs1⟩ := AdelicLocalization.split_larger F T hT ⊥
  obtain ⟨E2, hle, hs2⟩ := AdelicLocalization.split_larger F D hD E1
  let K : IntermediateField F (AlgebraicClosure F) := E2.toIntermediateField
  have : NumberField K := NumberField.of_module_finite F K
  have hsT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le hle hs1
  have hsD : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj D).toGrp := hs2
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : IsAffine D.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hD
  have : Smooth D.toGrp.X.hom := hD.smooth
  have : Module.Free (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T) :=
    TorusPointsTensorGalois.latticeRepresentation_free F K T hsT
  have : Module.Finite (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K T) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K T hsT
  have : Module.Free (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K D) :=
    TorusPointsTensorGalois.latticeRepresentation_free F K D hsD
  have : Module.Finite (ULift.{0} ℤ) (TorusPointsTensorGalois.latticeRepresentation F K D) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F K D hsD
  let eX := latticeEquiv K T hsT
  let eY := (latticeEquiv K D hsD).trans e.symm.toAddEquiv
  have heX := latticeEquiv_galois K T hsT
  have hEX := res_ker_le K T hsT
  have heY : ∀ σ y, eY ((TorusPointsTensorGalois.latticeRepresentation F K D).ρ (res K σ) y) =
      ρ σ (eY y) := by
    intro σ y
    change e.symm (latticeEquiv K D hsD _) = ρ σ (e.symm (latticeEquiv K D hsD y))
    rw [latticeEquiv_galois, LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  have hEY : (res (F := F) K).ker ≤ ρ.ker := by
    intro σ hσ
    have h := res_ker_le K D hsD hσ
    rw [MonoidHom.mem_ker] at h ⊢
    apply LinearMap.ext
    intro m
    apply e.injective
    rw [he, h]
    rfl
  let φ := TorusShaLattice.latticeMap T p K
  have hf' : ∀ χ m, asLin τ (f.hom χ) m = asLin ρ χ (eY (φ.hom (eX.symm m))) := by
    intro χ m
    change _ = asLin ρ χ (e.symm (latticeEquiv K D hsD (φ.hom ((latticeEquiv K T hsT).symm m))))
    rw [latticeEquiv_latticeMap K T hsT p hsD, AddEquiv.apply_symm_apply]
    exact hf χ m
  let := centreRep_smooth ρ hρ
  let := centreRep_smooth τ hτ
  refine ⟨finite_kerOne K _ hρ heY hEY, finite_kerOne K _ hτ heX hEX,
    charEquiv hS1 hreal T hT K hsT hτ eX heX hEX, charEquiv hS1 hreal D hD K hsD hρ eY heY hEY,
    ?_, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun c => ?_
    have hx0 : (galoisKernelEquiv T K hsT hT 0).1 = galoisClass T.toGrp trivial :=
      (galoisKernelEquiv_zero K hsT hT).trans (galoisClass_trivial T.toGrp).symm
    refine (charEquiv_apply hS1 hreal T hT K hsT hτ eX heX hEX trivial _ hx0 c).trans ?_
    refine (congrArg (shaCharEquiv (TorusPointsTensorGalois.latticeRepresentation F K T) (decomp K)
      ((kerOneEquiv hτ heX hEX).symm c)) (AddEquiv.map_zero (cokernelHomologyEquiv K hreal
        (TorusPointsTensorGalois.latticeRepresentation F K T)))).trans ?_
    exact AddChar.map_zero_eq_one _
  · refine DFunLike.ext _ _ fun c => ?_
    have hx0 : (galoisKernelEquiv D K hsD hD 0).1 = galoisClass D.toGrp trivial :=
      (galoisKernelEquiv_zero K hsD hD).trans (galoisClass_trivial D.toGrp).symm
    refine (charEquiv_apply hS1 hreal D hD K hsD hρ eY heY hEY trivial _ hx0 c).trans ?_
    refine (congrArg (shaCharEquiv (TorusPointsTensorGalois.latticeRepresentation F K D) (decomp K)
      ((kerOneEquiv hρ heY hEY).symm c)) (AddEquiv.map_zero (cokernelHomologyEquiv K hreal
        (TorusPointsTensorGalois.latticeRepresentation F K D)))).trans ?_
    exact AddChar.map_zero_eq_one _
  · intro a b c hbc
    obtain ⟨x, hx⟩ := exists_galoisKernelEquiv_eq hS1 T hT K hsT a
    have hx' : (galoisKernelEquiv D K hsD hD (TorusShaNatural.cokMap φ x)).1 =
        galoisClass D.toGrp (NumberFieldHasseKernel.map (CommGroupScheme.groupHom p) a) :=
      (galoisKernelEquiv_natural p K hsT hsD hT hD x).trans
        ((congrArg (h1Map (pointMap (CommGroupScheme.groupHom p) (AlgebraicClosure F))
          (pointMap_smul (CommGroupScheme.groupHom p))) hx).trans
          (galoisClass_map (CommGroupScheme.groupHom p) a).symm)
    have hpull : pullSha φ (decomp K) ((kerOneEquiv hρ heY hEY).symm b) =
        (kerOneEquiv hτ heX hEX).symm c := by
      rw [AddEquiv.eq_symm_apply]
      apply Subtype.ext
      rw [kerOneEquiv_natural φ hτ hρ heX heY hEX hEY f hf', AddEquiv.apply_symm_apply]
      exact hbc
    refine (charEquiv_apply hS1 hreal D hD K hsD hρ eY heY hEY _ _ hx' b).trans ?_
    refine Eq.trans ?_ (charEquiv_apply hS1 hreal T hT K hsT hτ eX heX hEX a x hx c).symm
    refine (congrArg (shaCharEquiv (TorusPointsTensorGalois.latticeRepresentation F K D) (decomp K)
      ((kerOneEquiv hρ heY hEY).symm b)) (cokernelHomologyEquiv_natural K hreal φ x)).trans ?_
    refine (shaCharEquiv_natural φ (decomp K) _ _).trans ?_
    exact congrArg (fun s => shaCharEquiv (TorusPointsTensorGalois.latticeRepresentation F K T)
      (decomp K) s (cokernelHomologyEquiv K hreal
        (TorusPointsTensorGalois.latticeRepresentation F K T) x)) hpull

end Langlands.Stabilization.Elliptic.TorusShaDualityProof

namespace Langlands.Stabilization.Elliptic

/-- **Functorial duality for the localization kernels of two tori** (Kottwitz 1984,
(3.4.5.1)). -/
theorem torusShaDuality : TorusShaDualityStatement :=
  TorusShaDualityProof.torusShaDuality GroupScheme.numberFieldHasseKernelGalois
    ClassFieldTheory.Global.realFundamentalClassStatement

end Langlands.Stabilization.Elliptic
