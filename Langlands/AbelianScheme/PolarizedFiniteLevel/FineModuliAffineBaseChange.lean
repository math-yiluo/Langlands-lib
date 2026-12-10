import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.LocalizationBase
import Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange

/-! # Affine base change of fine ordinary moduli -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (R : Type) [CommRing R] (P : Prerequisites.{0}) (g d m : ℕ)

local notation "Base" => Spec (CommRingCat.of R)
local notation "Loc" => Localization.Away (m : ℤ)
local notation "LocBase" => Spec (CommRingCat.of Loc)

/-- A quasi-projective fine ordinary moduli scheme over the affine base,
with a universal polarized datum classifying all locally Noetherian tests. -/
structure AffineFineModuli where
  scheme : Over Base
  dim : ℕ
  embedding : scheme.left ⟶ ProjectiveSpace R dim
  isImmersion : IsImmersion embedding
  embedding_comp : embedding ≫ projectiveSpaceToSpec R dim = scheme.hom
  quasiCompact : QuasiCompact scheme.hom
  universal : Datum P scheme.left g d m
  classifies (T : Over Base) [IsLocallyNoetherian T.left] :
    Function.Bijective (fun f : T ⟶ scheme => (universal.pullback f.left).classOf)

namespace AffineFineModuli

variable {R P g d m}

instance locallyOfFiniteType (M : AffineFineModuli R P g d m) : LocallyOfFiniteType M.scheme.hom := by
  let : IsImmersion M.embedding := M.isImmersion
  rw [← M.embedding_comp]
  infer_instance

instance isSeparated (M : AffineFineModuli R P g d m) : IsSeparated M.scheme.hom := by
  let : IsImmersion M.embedding := M.isImmersion
  rw [← M.embedding_comp]
  infer_instance

instance isLocallyNoetherian [IsNoetherianRing R] (M : AffineFineModuli R P g d m) :
    IsLocallyNoetherian M.scheme.left :=
  LocallyOfFiniteType.isLocallyNoetherian M.scheme.hom

end AffineFineModuli

local notation "baseMap" q:max => Spec.map (CommRingCat.ofHom (q))

private theorem level_isUnit_of_localization (q : Loc →+* R) (T : Over Base) :
    IsUnit (m : Γ(T.left, ⊤)) := by
  have hm : IsUnit (m : Loc) := by
    simpa only [map_natCast] using (IsLocalization.Away.algebraMap_isUnit (m : ℤ) (S := Loc))
  let c : R →+* Γ(T.left, ⊤) :=
    T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  simpa only [map_natCast] using (hm.map q).map c

private abbrev affineTest (q : Loc →+* R) (T : Over Base) [IsLocallyNoetherian T.left] : LevelBase m :=
  LevelBase.ofScheme T.left (level_isUnit_of_localization R m q T)

variable {P g d m}

private def pullbackHomEquiv (q : Loc →+* R) (X : LevelBase m) (π : X.obj ⟶ LocBase)
    (T : Over Base) [IsLocallyNoetherian T.left] :
    (T ⟶ Over.mk (pullback.snd π (baseMap q))) ≃ (affineTest R m q T ⟶ X) where
  toFun f := LevelBase.homMk (f.left ≫ pullback.fst π (baseMap q))
  invFun f := Over.homMk
    (pullback.lift f.hom T.hom (LevelBase.localization_hom_ext (n := m) _ _))
    (pullback.lift_snd _ _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w f).symm
  right_inv f := by
    apply ObjectProperty.hom_ext
    exact pullback.lift_fst _ _ _

/-- Pull back a fine ordinary moduli scheme and its projective-space
immersion along an affine base map. The universal family is the actual
pullback of a representative of the identity class. -/
def affineFineModuliOfRepresentation {hd : 0 < d} {hm : 3 ≤ m}
    (q : Loc →+* R) (X : LevelBase m) (π : X.obj ⟶ LocBase)
    (hπ : QuasiCompact π) (N : ℕ) (i : X.obj ⟶ ProjectiveSpace Loc N)
    (hi : IsImmersion i) (hcomp : i ≫ projectiveSpaceToSpec Loc N = π)
    (e : uliftYoneda.{1}.obj X ≅ moduliFunctor P g d m hd hm) :
    AffineFineModuli R P g d m := by
  letI : Algebra Loc R := q.toAlgebra
  let b := baseMap q
  let sq := IsPullback.of_hasPullback π b
  let j := ProjectiveSpace.baseChangeLift (R := Loc) (B := R) sq i hcomp
  let a : Datum P X.obj g d m := Quotient.out
    (e.hom.app (op X) (ULift.up (𝟙 X)) : Moduli P X.obj g d m)
  refine ⟨Over.mk (pullback.snd π b), N, j,
    MorphismProperty.of_isPullback (P := @IsImmersion)
      (ProjectiveSpace.baseChangeLift_isPullback sq i hcomp) hi,
    ProjectiveSpace.baseChangeLift_toSpec sq i hcomp,
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq hπ,
    a.pullback (pullback.fst π b), ?_⟩
  intro T hT
  let T₀ := affineTest R m q T
  let φ := pullbackHomEquiv R q X π T
  let C := φ.trans (Equiv.ulift.symm.trans ((e.app (op T₀)).toEquiv))
  have hC (f : T ⟶ Over.mk (pullback.snd π b)) :
      C f = ((a.pullback (pullback.fst π b)).pullback f.left).classOf := by
    have hn := e.hom.naturality_apply (φ f).op
      (show (uliftYoneda.{1}.obj X).obj (op X) from (ULift.up (𝟙 X) : ULift.{1} _))
    change e.hom.app (op T₀) (ULift.up (φ f ≫ 𝟙 X)) =
      Moduli.pullback (φ f).hom (e.hom.app (op X) (ULift.up (𝟙 X))) at hn
    have ha : a.classOf = e.hom.app (op X) (ULift.up (𝟙 X)) := Quotient.out_eq _
    rw [Category.comp_id, ← ha] at hn
    exact hn.trans (Datum.classOf_eq (a.pullbackCompIso (pullback.fst π b) f.left))
  rw [show (fun f : T ⟶ Over.mk (pullback.snd π b) =>
    ((a.pullback (pullback.fst π b)).pullback f.left).classOf) = C from
      funext fun f => (hC f).symm]
  exact C.bijective

/-- Large-level fine representability persists over every affine base on
which the chosen level is invertible. -/
theorem exists_affineFineModuli (H : LargeLevelRepresentabilityStatement)
    {hd : 0 < d} (hg : 0 < g) :
    ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → 3 ≤ m →
      (Localization.Away (m : ℤ) →+* R) → Nonempty (AffineFineModuli R P g d m) := by
  obtain ⟨N, hN⟩ := H P g d hg hd
  refine ⟨N, fun {m} hm hm₃ q => ?_⟩
  obtain ⟨X, π, hπ, ⟨N', i, hi, hcomp⟩, ⟨e⟩⟩ := hN m hm hm₃
  exact ⟨affineFineModuliOfRepresentation R q X π hπ N' i hi hcomp e⟩

#print axioms affineFineModuliOfRepresentation
#print axioms exists_affineFineModuli

end Langlands.AbelianScheme.PolarizedFiniteLevel
