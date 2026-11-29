import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuinticReduction
import Langlands.GroupScheme.Rational.ConjugationTwistScalarExtension
import Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence
import Langlands.GroupScheme.Rational.SolvablePrimeClosureSplitLine
import Langlands.GroupScheme.CocycleBaseChangeFactor
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # Quintic cocycles of type `E₈` after the solvable `{2,3}`-compositum: two cases

Let `K` be a totally complex number field, `C` the compositum of its finite solvable Galois
extensions of degree divisible only by `2` and `3`, `G` a quasi-split simply connected group
of type `E₈` over `K` and `ξ` a cocycle of `G` on a Galois cover of degree `5`. The twist of
`G` by `ξ`, extended to `C`, is either anisotropic or contains a closed copy of `𝔾_m`. This
module reduces the vanishing of the scalar extension of `ξ` to `C` to two statements, one for
each case: vanishing for anisotropic quintic twists over `C`, and vanishing for isotropic
twists over totally complex number fields. In the isotropic case the closed copy of `𝔾_m`
is defined over a finite stage of the compositum, which is again a totally complex number
field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open Langlands.FieldTheory

namespace Langlands.GroupScheme

/-- Let `K` be a totally complex number field, `G` a quasi-split simply connected absolutely
almost-simple group of type `E₈` over `K`, `ξ` a cocycle of `G` on a finite Galois field
cover `Spec L → Spec K`, and `H` a twist of `G` by `ξ` acting by conjugation. If `H` contains
a closed copy of `𝔾_m`, then `ξ` is trivial. -/
def NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
    ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
      (ξ : Cocycle G (GaloisCocycle.cover K L))
      (H : GroupScheme (Spec (CommRingCat.of K)))
      (φ : LocalGroupIso G H (GaloisCocycle.cover K L)),
      IsAffineHom H.X.hom → φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
      (∃ μ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H, IsClosedSubgroup μ) → ξ.IsTrivial

/-- Over the field `F`, let `G` be a quasi-split simply connected absolutely almost-simple
group of type `E₈`, `ξ` a cocycle of `G` on a Galois field cover `Spec L → Spec F` of degree
`5`, and `H` a twist of `G` by `ξ` acting by conjugation. If `H` is anisotropic, then `ξ` is
trivial. -/
def TypeE8QuinticAnisotropicTwistVanishing (F : Type u) [Field F] : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
    ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
      Module.finrank F L = 5 →
      ∀ (ξ : Cocycle G (GaloisCocycle.cover F L))
        (H : GroupScheme (Spec (CommRingCat.of F)))
        (φ : LocalGroupIso G H (GaloisCocycle.cover F L)),
        IsAffineHom H.X.hom → φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
        IsAnisotropic H → ξ.IsTrivial

/-- Vanishing for isotropic twists over totally complex number fields, and vanishing for
anisotropic quintic twists over the solvable `{2,3}`-compositum of every totally complex
number field, imply that the scalar extension to the compositum of every quintic cocycle of
a quasi-split simply connected group of type `E₈` over a totally complex number field is
trivial. -/
def TypeE8QuinticTwistCasesReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement.{u} →
    (∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
      TypeE8QuinticAnisotropicTwistVanishing
        (solvableTwoThreeClosure : IntermediateField K (SeparableClosure K))) →
    TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement.{u}

private instance typeE8BaseChangeAffine {K F : Type u} [Field K] [Field F] [Algebra K F]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K F)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom _)
  infer_instance

private instance typeE8BaseChangeFiniteType {K F : Type u} [Field K] [Field F] [Algebra K F]
    {G : GroupScheme (Spec (CommRingCat.of K))} [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap K F)).obj G).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom _)
  infer_instance

private theorem exists_typeE8_baseChange_data {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8)
    (hsc : IsSimplyConnected G) (habs : IsAbsolutelyAlmostSimple G)
    (hCartan : ∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b))
    (hqs : IsQuasiSplit G) (F : IntermediateField K (SeparableClosure K)) :
    let GF := (GroupScheme.baseChange (algebraBaseMap K F)).obj G
    ∃ (dF : TitsIndexData GF) (eF : dF.Vertex ≃ Fin 8),
      IsSimplyConnected GF ∧ IsAbsolutelyAlmostSimple GF ∧
      (∀ a b, dF.cartan a b = CartanMatrix.E 8 (eF a) (eF b)) ∧ IsQuasiSplit GF := by
  have : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  have : IsSepClosure F (SeparableClosure K) := ⟨inferInstance, inferInstance⟩
  let : Algebra F (SeparableClosure F) := (separableClosure F (AlgebraicClosure F)).algebra
  let c : SeparableClosure F ≃ₐ[F] SeparableClosure K :=
    IsSepClosure.equiv F (SeparableClosure F) (SeparableClosure K)
  let X := d.separableScalarExtension F c
  refine ⟨X.index, X.vertices.symm.trans e, (isSimplyConnected_fieldExtension_iff G).mpr hsc,
    habs.baseChange_of_algebraicExtension, ?_, ?_⟩
  · intro a b
    have h := X.cartan_eq (X.vertices.symm a) (X.vertices.symm b)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, hCartan]
    rfl
  · obtain ⟨B, i, hi⟩ := hqs.exists_isGeometricBorelSubgroup
    exact ⟨hqs.isConnectedReductive.baseChange_of_algebraicExtension, _, _,
      hi.baseChange hqs.isConnectedReductive _⟩

private theorem isGalois_adjoin_normal_intermediateField {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] (C L : IntermediateField K Ω) [Normal K L] :
    IsGalois C (IntermediateField.adjoin C (L : Set Ω)) := by
  have : IsGalois C Ω := IsGalois.tower_top_of_isGalois K C Ω
  refine { to_isSeparable := inferInstance, to_normal := ?_ }
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hnorm := (IntermediateField.normal_iff_forall_map_le'.mp (inferInstance : Normal K L))
    (σ.restrictScalars K)
  exact IntermediateField.subset_adjoin C (L : Set Ω) (hnorm ⟨x, hx, rfl⟩)

/-- A group over a field which is not anisotropic contains a closed copy of `𝔾_m`: a
coordinate cocharacter of a closed split torus of positive dimension. -/
private theorem exists_closedGm_of_not_isAnisotropic {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (h : ¬ IsAnisotropic G) :
    ∃ μ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, IsClosedSubgroup μ := by
  rw [isAnisotropic_iff] at h
  push Not at h
  obtain ⟨I, _, i, hi, hI⟩ := h
  obtain ⟨a⟩ := hI
  let : IsClosedImmersion i.hom.hom.left := hi
  have hi' : Mono i.hom.hom := Over.mono_of_mono_left _
  let s : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ splitTorus (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.groupHom (splitTorus.single (Spec (CommRingCat.of k)) I a)
  have hs : Mono s.hom.hom := by
    refine ⟨fun {U} x y hxy => ?_⟩
    have hx : ∀ z : U ⟶ (Gm (Spec (CommRingCat.of k))).X,
        (z ≫ s.hom.hom) ≫ (CommGroupScheme.groupHom
          (splitTorus.proj (Spec (CommRingCat.of k)) I a)).hom.hom = z := by
      intro z
      change (z ≫ (CommGroupScheme.groupHom
        (splitTorus.single (Spec (CommRingCat.of k)) I a)).hom.hom) ≫ _ = z
      rw [← comp_groupHom_comp, splitTorus.single_comp_proj]
      simp only [↓reduceIte]
      exact Category.comp_id z
    rw [← hx x, hxy, hx y]
  have : Mono (s ≫ i).hom.hom := by
    change Mono (s.hom.hom ≫ i.hom.hom)
    exact mono_comp _ _
  have : IsAffineHom (Gm (Spec (CommRingCat.of k))).toGrp.X.hom := isSplitTorus_gm.isAffineHom
  exact ⟨s ≫ i, (isSplitTorus_gm.isTorus).isClosedSubgroup_of_mono (s ≫ i)⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Twist by the cocycle over the number field. If the twist stays anisotropic over the
compositum, the anisotropic case applies there. Otherwise a closed copy of `𝔾_m` in the
extended twist descends to a finite stage of the compositum, the isotropic case applies over
that stage, and triviality passes from the stage to the compositum. -/
theorem typeE8QuinticVanishingAfterSolvableTwoThreeBaseChange_of_twistCases :
    TypeE8QuinticTwistCasesReductionStatement.{u} := by
  intro hiso han K _ _ _
  dsimp only
  intro G _ _ d e hsc habs hCartan hqs L _ _ _ _ hL ξ M _ _ _ _ _ _ _ _ hM
  let Ω := SeparableClosure K
  let C : IntermediateField K Ω := solvableTwoThreeClosure
  obtain ⟨H, φ, hH, hφ⟩ := finiteGaloisTwistExistence K L G G inferInstance
    (AutomorphicAction.conjugation (𝟙 G)) ξ
  let : IsAffineHom H.X.hom := hH
  have hscH : IsSimplyConnected H := (isSimplyConnected_fieldExtension_iff (K := L) H).mp
    ((isSimplyConnectedFieldExtension K L G hsc).of_iso φ.toBaseChangeIso.symm)
  have : Smooth H.X.hom := hscH.isSemisimple.isConnectedReductive.smooth
  by_cases hHC : IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap K C)).obj H)
  · obtain ⟨dC, eC, hscC, habsC, hCartanC, hqsC⟩ :=
      exists_typeE8_baseChange_data d e hsc habs hCartan hqs C
    exact han K _ dC eC hscC habsC hCartanC hqsC M hM (GaloisCocycle.scalarExtension ξ) _
      (GaloisCocycle.scalarExtensionFamily φ) inferInstance
      (GaloisCocycle.scalarExtensionFamily_hasDiscrepancy hφ) hHC
  · obtain ⟨E, hE, ν, hν⟩ := solvablePrimeClosureSplitLine K Ω (fun q => q = 2 ∨ q = 3) H
      (exists_closedGm_of_not_isAnisotropic hHC)
    have hEC : E ≤ C := le_solvablePrimeClosure hE
    have : FiniteDimensional K E := hE.1
    have : NumberField E := NumberField.of_module_finite K E
    have : NumberField.IsTotallyComplex E := NumberField.isTotallyComplex_of_algebra K E
    obtain ⟨dE, eE, hscE, habsE, hCartanE, hqsE⟩ :=
      exists_typeE8_baseChange_data d e hsc habs hCartan hqs E
    let j : L →ₐ[K] Ω := IsSepClosed.lift
    let E₁ := j.fieldRange
    let eL : L ≃ₐ[K] E₁ := j.equivFieldRange
    have : FiniteDimensional K E₁ := eL.toLinearEquiv.finiteDimensional
    have : IsGalois K E₁ := (AlgEquiv.transfer_galois eL).mp inferInstance
    let N := IntermediateField.adjoin E (E₁ : Set Ω)
    have : IsGalois E N := isGalois_adjoin_normal_intermediateField E E₁
    have : FiniteDimensional K N := by
      have h : FiniteDimensional K (N.restrictScalars K) := by
        rw [show N.restrictScalars K = E ⊔ E₁ from
          (IntermediateField.restrictScalars_adjoin_eq_sup K E (E₁ : Set Ω)).trans
            (congrArg (E ⊔ ·) (IntermediateField.adjoin_self K E₁))]
        infer_instance
      exact h
    have : FiniteDimensional E N := Module.Finite.of_restrictScalars_finite K E N
    let jN : L →ₐ[K] N := j.codRestrict (N.restrictScalars K).toSubalgebra
      (fun x => IntermediateField.subset_adjoin E (E₁ : Set Ω) ⟨x, rfl⟩)
    let : Algebra L N := jN.toAlgebra
    have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq fun x => (jN.commutes x).symm
    have hN : (GaloisCocycle.scalarExtension (K := E) (M := N) ξ).IsTrivial :=
      hiso E _ dE eE hscE habsE hCartanE hqsE N (GaloisCocycle.scalarExtension ξ) _
        (GaloisCocycle.scalarExtensionFamily φ) inferInstance
        (GaloisCocycle.scalarExtensionFamily_hasDiscrepancy hφ) ⟨ν, hν⟩
    have hEtriv := GaloisCocycle.isTrivial_baseChange_of_scalarExtension (M := N) ξ hN
    have hCtriv : (ξ.baseChangePullback (algebraBaseMap K C)).IsTrivial := by
      refine Cocycle.isTrivial_baseChangePullback_of_factor (algebraBaseMap K C)
        (algebraBaseMap K E)
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEC).toRingHom)) ?_ ξ hEtriv
      change Spec.map (CommRingCat.ofHom (algebraMap K C)) =
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEC).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K E))
      rw [← Spec.map_comp]
      congr 1
    exact hCtriv.refine _

end Langlands.GroupScheme
