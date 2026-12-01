import Langlands.Global.AdelicNestedConstantTermExponentStatement
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.GroupScheme.Rational.StandardLeviCentralDirectionsProof

/-! # Restriction of parameters to nested split components and the projection to `𝔞_{R'}`

Proof of `NestedExponentPairingStatement`. Let `R ⊆ R'` be standard parabolic subgroups with
split components `A_{R'} ⊆ A_R`, and `z` a complex parameter of `R`.

* Restriction of parameters commutes with complex conjugation, and restriction from `R'` to
  `A_{R'}` is injective; this gives the conjugation clause
  (`StandardParabolicFamily.nestedExponentRestrict_parameterConj`).
* The real cocharacters of `A_{R'}` map onto `𝔞_{R'} = {H ∈ 𝔞_0 : α(H) = 0, α ∈ Δ_0^{R'}}`
  (`standardLeviCentralDirections`). For `H = f_* v` with `v` a real cocharacter of `A_{R'}`,
  both `⟨z, H_R⟩` and `⟨z|_{A_{R'}}, H_{R'}⟩` are the pairing of the restriction of `z` to
  `A_{R'}` with `v` (`StandardParabolicFamily.complexParameterPairing_nestedExponentRestrict`).
* For arbitrary `Y ∈ 𝔞_0`, `Y − Y_{R'}` lies in the span of the coroots of `Δ_0^{R'}`, the kernel
  of `𝔞_0 → 𝔞_{R'}` (`parabolicSpacesComparison`), and `Y_{R'} ∈ 𝔞_{R'}`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces PositiveRealTorus

/-- Restriction of complex parameters along `f : H' → H` commutes with complex conjugation. -/
theorem AdelicGroupPoints.parameterRestrict_parameterConj {F : Type} [Field F]
    {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H' ⟶ H)
    (z : ComplexCharacterParameter F H) :
    parameterRestrict f (parameterConj F H z) = parameterConj F H' (parameterRestrict f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

omit [NumberField F] in
/-- Restriction of complex parameters from `P` to its split component `A_P` is injective. -/
theorem parameterRestrict_splitInclusion_injective (p : Idx) :
    Function.Injective (parameterRestrict (F := F) (fam.a p ≫ fam.l p)) := by
  change Function.Injective
    ((characterRestrict (fam.a p ≫ fam.l p)).toIntLinearMap.lTensor ℂ)
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (characterRestrict_splitComponent_injective
      (⟨⟨fam.T, fam.i, fam.ν, p.val, fam.f p⟩, fam.isCompatible p⟩ :
        ParabolicRootPresentation (fam.p p) (fam.l p) (fam.a p)))

omit [NumberField F] in
/-- Restriction of parameters to a nested split component commutes with complex conjugation. -/
theorem nestedExponentRestrict_parameterConj {q p : Idx} (hQP : q ≤ p)
    (z : ComplexCharacterParameter F (fam.P q)) :
    fam.nestedExponentRestrict hQP (parameterConj F (fam.P q) z) =
      parameterConj F (fam.P p) (fam.nestedExponentRestrict hQP z) := by
  apply fam.parameterRestrict_splitInclusion_injective p
  rw [parameterRestrict_nestedExponentRestrict, parameterRestrict_parameterConj,
    parameterRestrict_parameterConj, parameterRestrict_nestedExponentRestrict]

omit [NumberField F] in
/-- **Pairing with a nested restriction.** For `Q ≤ P`, factorizations `t_Q`, `t_P` of the
maximal split torus through `P_Q` and `P_P`, a parameter `z` of `Q` and `H ∈ 𝔞_P` (the
annihilator of the simple roots of `P`), the pairing of `z` with the image `H_Q` of `H` in
`Hom(X(P_Q), ℝ)` equals the pairing of the restriction `z|_{A_P}` with the image `H_P` of `H` in
`Hom(X(P_P), ℝ)`. -/
theorem complexParameterPairing_nestedExponentRestrict {q p : Idx} (hQP : q ≤ p)
    (tq : fam.T.toGrp ⟶ fam.P q) (htq : tq ≫ fam.p q = fam.i)
    (tp : fam.T.toGrp ⟶ fam.P p) (htp : tp ≫ fam.p p = fam.i)
    (z : ComplexCharacterParameter F (fam.P q)) {H : V fam.T}
    (hH : H ∈ rootAnnihilator fam.T p.1) :
    complexParameterPairing F (fam.P q) z
        (realCharacterDualMap F fam.T.toGrp (fam.P q) tq (cocharacterFunctional H)) =
      complexParameterPairing F (fam.P p) (fam.nestedExponentRestrict hQP z)
        (realCharacterDualMap F fam.T.toGrp (fam.P p) tp (cocharacterFunctional H)) := by
  have hc := fam.isCompatible p
  have : IsAffineHom (fam.M p).X.hom := hc.levi.isConnectedReductive.isAffineHom
  have hjc : IsClosedSubgroup (fam.l p ≫ fam.p p) :=
    hc.levi.isClosedSubgroup.comp hc.parabolic.isClosedSubgroup
  let : IsClosedImmersion (fam.l p ≫ fam.p p).hom.hom.left := hjc
  have hrep : (standardLevi fam.i fam.ν p.1).IsRepresentedBy (fam.l p ≫ fam.p p) :=
    ⟨Over.mono_of_mono_left _, hc.levi_eq⟩
  obtain ⟨_, f, hf, _, _, hrange, _⟩ :=
    (standardLeviCentralDirections.2 F G fam.connectedReductive fam.T fam.i fam.maximalSplit
      fam.ν fam.generic p.1 p.2 (fam.M p) (fam.l p ≫ fam.p p) hjc hrep).2 (fam.A p) (fam.a p)
      hc.splitComponent
  rw [← hrange] at hH
  obtain ⟨v, rfl⟩ := hH
  let := (fam.isCompatible q).parabolic.isClosedSubgroup.mono
  let : Mono (fam.p q).hom.hom := Over.mono_of_mono_left _
  let := hc.parabolic.isClosedSubgroup.mono
  let : Mono (fam.p p).hom.hom := Over.mono_of_mono_left _
  have hfq : CommGroupScheme.groupHom f ≫ tq =
      CommGroupScheme.groupHom (fam.nestedSplitComponentHom hQP) ≫ (fam.a q ≫ fam.l q) := by
    have heq : (CommGroupScheme.groupHom f ≫ tq) ≫ fam.p q =
        (CommGroupScheme.groupHom (fam.nestedSplitComponentHom hQP) ≫ (fam.a q ≫ fam.l q)) ≫
          fam.p q := by
      simp only [Category.assoc, htq, hf]
      rw [← Category.assoc (fam.a p) (fam.l p) (fam.p p),
        ← fam.nestedSplitComponentHom_parabolic_comp hQP]
      simp only [Category.assoc, nestedParabolicHom_comp]
    apply Grp.hom_ext
    apply (cancel_mono (fam.p q).hom.hom).mp
    exact congrArg (fun j : (fam.A p).toGrp ⟶ G => j.hom.hom) heq
  have hfp : CommGroupScheme.groupHom f ≫ tp = fam.a p ≫ fam.l p := by
    have heq : (CommGroupScheme.groupHom f ≫ tp) ≫ fam.p p = (fam.a p ≫ fam.l p) ≫ fam.p p := by
      simp only [Category.assoc, htp, hf]
    apply Grp.hom_ext
    apply (cancel_mono (fam.p p).hom.hom).mp
    exact congrArg (fun j : (fam.A p).toGrp ⟶ G => j.hom.hom) heq
  rw [cocharacterFunctional_cocharacterMapReal, realCharacterDualMap_comp_apply,
    realCharacterDualMap_comp_apply, hfq, hfp, ← complexParameterPairing_parameterRestrict,
    ← complexParameterPairing_parameterRestrict, parameterRestrict_nestedExponentRestrict]

end StandardParabolicFamily

/-- `𝔞_0 → 𝔞_P` is the covariant map of real character duals along `T → P` applied to the
functional of a real cocharacter. -/
theorem ArthurParabolicSpaces.toCharacterDual_eq_realCharacterDualMap {F : Type} [Field F]
    [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (S : Set (characterLattice T)) (v : V T) :
    toCharacterDual F i ν S v =
      realCharacterDualMap F T.toGrp (Standard.parabolicScheme i ν S) (torusToParabolic F i ν S)
        (cocharacterFunctional v) :=
  AddMonoidHom.ext fun _ => rfl

/-- **Proof of `NestedExponentPairingStatement`.** -/
theorem nestedExponentPairing : NestedExponentPairingStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro 𝓕 D S S' h z
  refine ⟨?_, 𝓕.nestedExponentRestrict_parameterConj h z⟩
  apply LinearMap.ext
  intro Y
  have hker := (parabolicSpacesComparison F G hG T i hi ν hν D S'.1 S'.2).2.2.2.1
  have hsub : toCharacterDual F i ν S'.1 (Y - ArthurRelative.levelProjection hG hi ν D S'.1 Y) =
      0 := by
    rw [← LinearMap.mem_ker, hker]
    exact ArthurRelative.sub_levelProjection_mem_span hG hi (ν := ν) D S'.1 Y
  rw [map_sub, sub_eq_zero] at hsub
  have hH := ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν S'.2 Y
  change complexParameterPairing F (𝓕.P S) z
      (toCharacterDual F i ν S.1 (ArthurRelative.levelProjection hG hi ν D S'.1 Y)) =
    complexParameterPairing F (𝓕.P S') (𝓕.nestedExponentRestrict h z)
      (toCharacterDual F i ν S'.1 Y)
  rw [hsub, toCharacterDual_eq_realCharacterDualMap, toCharacterDual_eq_realCharacterDualMap]
  exact 𝓕.complexParameterPairing_nestedExponentRestrict h (torusToParabolic F i ν S.1)
    (torusToParabolic_comp F i ν S.1) (torusToParabolic F i ν S'.1)
    (torusToParabolic_comp F i ν S'.1) z hH

end Langlands.Global
