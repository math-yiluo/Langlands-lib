import Langlands.Endoscopy.Global.AdelicTransfer

/-! # Central equivariance of transfer for the prescribed torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

/-- Translation in the argument of a test with fixed central character. -/
def translateByCharacter {X : Type} [AddCommGroup X] [Module ℂ X] (c : ℂˣ) : X →ₗ[ℂ] X :=
  (c⁻¹ : ℂˣ).val • LinearMap.id

theorem translateByCharacter_apply {X : Type} [AddCommGroup X] [Module ℂ X] (c : ℂˣ) (x : X) :
    translateByCharacter c x = (c⁻¹ : ℂˣ).val • x := rfl

theorem translateByCharacter_cancel {X : Type} [AddCommGroup X] [Module ℂ X] {c c' a : ℂˣ}
    (h : c' = a * c) (x : X) : (a : ℂ) • translateByCharacter c' x = translateByCharacter c x := by
  rw [translateByCharacter_apply, smul_smul, ← Units.val_mul, h, mul_inv, mul_inv_cancel_left]
  rfl

theorem LocalTestData.eval_translate {v : Place F} (A : LocalTestData v) (z : A.Z)
    (f : A.Test) (i : A.I) (x : (A.C i).points) :
    A.eval i x (translateByCharacter (A.χ z) f) = A.eval i (A.embed i z * x) f := by
  rw [translateByCharacter_apply, map_smul, A.eval_central, smul_eq_mul]

theorem InfiniteData.eval_translate (A : InfiniteData F) (z : A.Center) (f : A.Test)
    (j : A.Label) (x : A.Points j) :
    ((translateByCharacter (∏ w, (A w).χ (z w)) f) j).val x = (f j).val (A.translate j z x) := by
  rw [(f j).property.2.2.1]
  change (↑((∏ w, (A w).χ (z w))⁻¹ : ℂˣ) : ℂ) * (f j).val x = _
  rw [← Finset.prod_inv_distrib, Units.coe_prod]
  rfl

namespace TransferSetup

variable (T : TransferSetup R ζ)

/-- Projection on the actual adelic central tori. -/
def projectCenter (u : AdelicGroupPoints F T.central.torus.Z.toGrp) :
    AdelicGroupPoints F Z.Z.toGrp :=
  affinePointsTarget T.central.torus.Z.toGrp (CommGroupScheme.groupHom T.central.project)
    (CommAlgCat.of F (Adeles F)) u

/-- The projections agree in the adelic torus at every specified place. -/
def CompatibleAt (V : Finset (Place F)) (z : Z.Points V) (u : T.central.torus.Points V) : Prop :=
  letI : IsAffine T.central.torus.Z.toGrp.X.left := T.central.torus.induced.isAffine
  letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  ∀ v : V, T.projectCenter (AdelicGroupPoints.ofPlaceContinuous F T.central.torus.Z.toGrp v
    (T.central.torus.toPlacePoints v (u v))) =
      AdelicGroupPoints.ofPlaceContinuous F Z.Z.toGrp v (Z.toPlacePoints v (z v))

theorem characterAt {V : Finset (Place F)} {z : Z.Points V} {u : T.central.torus.Points V}
    (h : T.CompatibleAt V z u) : T.targetCharacter.onPlaces V u =
      T.central.extendedCharacter.onPlaces V u * ζ.onPlaces V z := by
  change (∏ v : V, T.targetCharacter.localCharacter v (u v)) =
    (∏ v : V, T.central.extendedCharacter.localCharacter v (u v)) *
      ∏ v : V, ζ.localCharacter v (z v)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [T.character.localCharacter T.central v (u v)]
  exact congrArg (T.central.extendedCharacter.localCharacter v (u v) * ·)
    (congrArg ζ.character (h v))

end TransferSetup

namespace TransferData

variable {T : TransferSetup R ζ} (D : TransferData T) (H : D.Hypotheses)
  {V : Finset (Place F)}

/-- Pull a stable linear functional back along transfer on orbital quotients. -/
def pullback (s : D.stable.family.Q (blocks D.exceptional) →ₗ[ℂ] ℂ) :
    D.ordinary.family.Q (blocks D.exceptional) →ₗ[ℂ] ℂ := s.comp (D.transfer H)

def pullbackAt (V : Finset (Place F)) (s : D.stable.family.AtQ (blocks V) →ₗ[ℂ] ℂ) :
    D.ordinary.family.AtQ (blocks V) →ₗ[ℂ] ℂ := s.comp (D.transferAt H V)

include H

theorem centralAt {z : Z.Points V} {u : T.central.torus.Points V} (h : T.CompatibleAt V z u)
    {f : T.source.At V} {g : T.target.At V} (e : IsTransferAt D V f g) :
    IsTransferAt D V (translateByCharacter (ζ.onPlaces V z) f)
      ((T.central.extendedCharacter.onPlaces V u : ℂ) •
        translateByCharacter (T.targetCharacter.onPlaces V u) g) := by
  rw [translateByCharacter_cancel (T.characterAt h), D.graphAt H e.1,
    translateByCharacter_apply, translateByCharacter_apply]
  erw [map_smul, map_smul, map_smul, (D.graphAt H e.1 f g).mp e]

theorem central (u : AdelicGroupPoints F T.central.torus.Z.toGrp)
    {f : T.source.Test D.exceptional} {g : T.target.Test D.exceptional} (e : IsTransfer D f g) :
    IsTransfer D (translateByCharacter (ζ.character (T.projectCenter u)) f)
      ((T.central.extendedCharacter.character u : ℂ) •
        translateByCharacter (T.targetCharacter.character u) g) := by
  have h : T.targetCharacter.character u =
      T.central.extendedCharacter.character u * ζ.character (T.projectCenter u) := T.character u
  rw [translateByCharacter_cancel h, D.graph H, translateByCharacter_apply,
    translateByCharacter_apply]
  erw [map_smul, map_smul, map_smul, (D.graph H f g).mp e]

theorem central_transpose (s : D.stable.family.Q (blocks D.exceptional) →ₗ[ℂ] ℂ)
    (u : AdelicGroupPoints F T.central.torus.Z.toGrp) (x : D.ordinary.family.Q (blocks D.exceptional)) :
    D.pullback H s (translateByCharacter (ζ.character (T.projectCenter u)) x) =
      (T.central.extendedCharacter.character u : ℂ) *
        s (translateByCharacter (T.targetCharacter.character u) (D.transfer H x)) := by
  have h : T.targetCharacter.character u =
      T.central.extendedCharacter.character u * ζ.character (T.projectCenter u) := T.character u
  rw [← smul_eq_mul, ← map_smul, translateByCharacter_cancel h,
    translateByCharacter_apply, translateByCharacter_apply, map_smul, map_smul]
  rfl

theorem centralAt_transpose (s : D.stable.family.AtQ (blocks V) →ₗ[ℂ] ℂ)
    {z : Z.Points V} {u : T.central.torus.Points V} (h : T.CompatibleAt V z u)
    (x : D.ordinary.family.AtQ (blocks V)) :
    D.pullbackAt H V s (translateByCharacter (ζ.onPlaces V z) x) =
      (T.central.extendedCharacter.onPlaces V u : ℂ) *
        s (translateByCharacter (T.targetCharacter.onPlaces V u) (D.transferAt H V x)) := by
  rw [← smul_eq_mul, ← map_smul, translateByCharacter_cancel (T.characterAt h),
    translateByCharacter_apply, translateByCharacter_apply, map_smul, map_smul]
  rfl

end TransferData
end Langlands.Endoscopy.Global
