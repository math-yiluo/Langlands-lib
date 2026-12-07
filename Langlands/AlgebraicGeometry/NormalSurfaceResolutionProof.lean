import Langlands.AlgebraicGeometry.NormalSurfaceResolutionStatement
import Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Order.SuccPred.ENat
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanTheorem

/-! # Resolution of a normal surface with analytically normal singularities -/

open AlgebraicGeometry CategoryTheory

universe u

namespace Langlands.AlgebraicGeometry

/-- The identity resolves a locally Noetherian normal integral scheme of dimension at most one. -/
theorem exists_resolution_of_topologicalKrullDim_le_one (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (Y : Scheme.{u}) (r : Y ⟶ X), IsIntegral Y ∧ IsRegular Y ∧ IsProper r ∧ IsBirational r := by
  have hreg : IsRegular X :=
    IsRegular.of_isIntegrallyClosed_stalk
      (fun x => ⟨IsNormal.stalk_isDomain x, IsNormal.stalk_normal x⟩) hdim
  refine ⟨X, 𝟙 X, inferInstance, hreg, inferInstance, ?_⟩
  refine ⟨Set.bijOn_id _, fun x _ => ?_⟩
  rw [Scheme.Hom.stalkMap_id]
  exact IsIso.id (X.presheaf.stalk x)

/-- On a normal scheme the normalization morphism is an isomorphism. -/
theorem isIso_stacksNormalization_of_isNormal (X : Scheme.{u}) [IsNormal X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsIso (X.stacksNormalization hX) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms Scheme) (f := X.stacksNormalization hX) fun x => ?_
  exact ⟨⊤, trivial, X.isIso_normalization_restrict_of_isNormal hX ⊤ inferInstance⟩

/-- A ring isomorphism induces an isomorphism of maximal-ideal completions. -/
private noncomputable def maximalIdealCompletionCongr {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal S) S := by
  let I := IsLocalRing.maximalIdeal R
  let J := IsLocalRing.maximalIdeal S
  have h : I.map e.toRingHom = J := IsLocalRing.map_ringEquiv_maximalIdeal e
  let q (n : ℕ) := Ideal.quotientEquivAlg (I ^ n) (J ^ n) e.toIntAlgEquiv (by
    change J ^ n = (I ^ n).map e.toRingHom
    rw [Ideal.map_pow, h])
  refine (Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion.adicCompletionAlgEquiv
    I J q ?_).toRingEquiv
  intro a b hab x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Finiteness of the singular set and normality of its completed stalks hold on the
normalization of a normal scheme with those properties, and the normalization is finite. -/
theorem normalizationScheme_lipmanCondition_of_isNormal (X : Scheme.{u}) [IsNormal X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (hsing : {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)}.Finite)
    (hnormal : ∀ x : X, ¬IsRegularLocalRing (X.presheaf.stalk x) →
      IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))) :
    IsFinite (X.stacksNormalization hX) ∧
      {y : X.normalizationScheme hX |
        ¬IsRegularLocalRing ((X.normalizationScheme hX).presheaf.stalk y)}.Finite ∧
      ∀ y : X.normalizationScheme hX,
        ¬IsRegularLocalRing ((X.normalizationScheme hX).presheaf.stalk y) →
        IsNormalRing (AdicCompletion
          (IsLocalRing.maximalIdeal ((X.normalizationScheme hX).presheaf.stalk y))
          ((X.normalizationScheme hX).presheaf.stalk y)) := by
  let f := X.stacksNormalization hX
  have : IsIso f := isIso_stacksNormalization_of_isNormal X hX
  let stalkEquiv (y : X.normalizationScheme hX) :
      (X.presheaf.stalk (f y)) ≃+* ((X.normalizationScheme hX).presheaf.stalk y) :=
    (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
  have singularImage (y : X.normalizationScheme hX)
      (hy : ¬IsRegularLocalRing ((X.normalizationScheme hX).presheaf.stalk y)) :
      ¬IsRegularLocalRing (X.presheaf.stalk (f y)) := by
    intro hreg
    exact hy (IsRegularLocalRing.of_ringEquiv (stalkEquiv y))
  refine ⟨(inferInstance : IsFinite f), ?_, fun y hy => ?_⟩
  · exact (hsing.preimage f.isOpenEmbedding.injective.injOn).subset
      fun y hy => singularImage y hy
  · exact (hnormal (f y) (singularImage y hy)).congr (maximalIdealCompletionCongr (stalkEquiv y))

/-- A scheme in which every point has an affine open neighbourhood with regular ring of
sections has regular local rings at all points. -/
theorem isRegular_of_exists_affineOpens_isRegularRing (X : Scheme.{u})
    (hX : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ IsRegularRing Γ(X, U)) :
    IsRegular X := by
  constructor
  intro x
  obtain ⟨U, hxU, hreg⟩ := hX x
  let : IsRegularRing Γ(X, U) := hreg
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let p := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  let : p.IsPrime := (U.2.primeIdealOf ⟨x, hxU⟩).isPrime
  let : IsLocalization.AtPrime (X.presheaf.stalk x) p := U.2.isLocalization_stalk ⟨x, hxU⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (X.presheaf.stalk x)).toRingEquiv

/-- **Lipman's resolution of normal surfaces.** A normal integral Noetherian scheme of
dimension at most two, with finitely many singular points whose completed local rings are
normal, admits a proper birational morphism from an integral regular scheme. -/
theorem normalSurfaceResolution : NormalSurfaceResolutionStatement.{u} := by
  intro X _ _ _ hdim hsing hnormal
  rcases lt_or_eq_of_le hdim with hlt | heq
  · exact exists_resolution_of_topologicalKrullDim_le_one X
      (ENat.WithBot.lt_add_one_iff (m := 1) |>.mp hlt)
  · let hX := finite_irreducibleComponents_of_isCompact X
    obtain ⟨hfin, hsingN, hnormalN⟩ :=
      normalizationScheme_lipmanCondition_of_isNormal X hX hsing hnormal
    obtain ⟨Y, r, ⟨hbir, hproper, hint⟩, hreg⟩ :=
      ((tfae_exists_isAlteration_isRegular X heq).out 4 2).mp
        (by exact ⟨hX, hfin, hsingN, hnormalN⟩)
    exact ⟨Y, r, hint, isRegular_of_exists_affineOpens_isRegularRing Y hreg, hproper, hbir⟩

end Langlands.AlgebraicGeometry
