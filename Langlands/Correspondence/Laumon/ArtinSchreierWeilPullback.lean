import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.ArtinSchreierRealization
import WeilConjectures.WeilSheaf.ArtinSchreierMul

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Fintype.ofFinite

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => AffineSpace PUnit (Spec (CommRingCat.of k))

attribute [local instance high] WeilSheaf.hasImage_artinSchreierIdempotent

private def weilUpperStarIsoOfComparison {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    {B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    {L : WeilSheaf k ℓ Y}
    (e : (geometricFiberWeilLowerStar Λ (Y ↘ Spec (.of k))).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ Y).obj L.obj) :
    (geometricFiberWeilLowerStar Λ (X ↘ Spec (.of k))).obj ((CondensedRing.upperStar Λ f).obj B) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ X).obj ((WeilSheaf.upperStar f).obj L).obj :=
  (upperStarCompGeometricFiberWeilLowerStarIso
    (upperStarWeilCompatible Λ f (comp_over f _))).app B ≪≫
  (geometricFiberMapWeilUpperStar Λ f (comp_over f _)).mapIso e ≪≫
  (ProEtaleWeilSheaf.upperStarCompToCondensedIso k ℓ f).symm.app L.obj

section Condensed

variable (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]

-- Transport the comparison through equal presentations of the source and target schemes
-- before applying the condensed pullback functor.
private structure CondensedPullbackData where
  X : Scheme.{u}
  Y : Scheme.{u}
  f : X ⟶ Y
  B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj R Y)
  C : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj R X)

private def CondensedPullbackData.IsCompared : CondensedPullbackData R → Prop
  | ⟨_, _, f, B, C⟩ => Nonempty (C ≅ (CondensedRing.upperStar R f).obj B)

private theorem CondensedPullbackData.isCompared_mk {X Y : Scheme.{u}} {f : X ⟶ Y}
    {B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj R Y)}
    {C : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj R X)} :
    (⟨X, Y, f, B, C⟩ : CondensedPullbackData R).IsCompared R ↔
      Nonempty (C ≅ (CondensedRing.upperStar R f).obj B) :=
  Iff.rfl

omit [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] in
private theorem condensedArtinSchreierOfIsoRaw
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (s : Γ(X, ⊤)) (χ : AddChar k (MonObj.Γ R)) (f : X ⟶ A)
    (hf : AffineSpace.homOfVector (X ↘ Spec (.of k)) (fun _ : PUnit.{u + 1} ↦ s) = f) :
    Nonempty (condensedArtinSchreierSheafOf R k X χ s ≅
      (CondensedRing.upperStar R f).obj (condensedArtinSchreierSheaf R k χ)) :=
  ⟨(CondensedRing.upperStarCongr (X := X) (Y := A) R hf).app
    (condensedArtinSchreierSheaf R k χ)⟩

omit [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] in
private theorem condensedArtinSchreierOfIso
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (s : Γ(X, ⊤)) (χ : AddChar k (MonObj.Γ R)) (f : X ⟶ affineLine k)
    (hf : AffineSpace.homOfVector (X ↘ Spec (.of k)) (fun _ : PUnit.{u + 1} ↦ s) = f) :
    Nonempty (condensedArtinSchreierSheafOf R k X χ s ≅
      (CondensedRing.upperStar R f).obj (condensedArtinSchreierSheaf R k χ)) := by
  let B := condensedArtinSchreierSheaf R k χ
  let C := condensedArtinSchreierSheafOf R k X χ s
  let d : CondensedPullbackData R := ⟨X, A, f, B, C⟩
  let d' : CondensedPullbackData R := ⟨X, affineLine k, f, B, C⟩
  have hd : d = d' := rfl
  have h : CondensedPullbackData.IsCompared R d :=
    (CondensedPullbackData.isCompared_mk R (Y := A)).mpr (condensedArtinSchreierOfIsoRaw R s χ f hf)
  exact (CondensedPullbackData.isCompared_mk R (Y := affineLine k)).mp
    ((congrArg (CondensedPullbackData.IsCompared R) hd).mp h)

end Condensed

private theorem artinSchreierOfIsoOfComparison {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (s : Γ(X, ⊤)) (χ : AddChar k (MonObj.Γ Λ))
    (f : X ⟶ affineLine k) [f.IsOver (Spec (.of k))]
    (hf : AffineSpace.homOfVector (X ↘ Spec (.of k)) (fun _ : PUnit.{u + 1} ↦ s) = f)
    {L : WeilSheaf k ℓ (affineLine k)} {M : WeilSheaf k ℓ X}
    (e : Nonempty ((geometricFiberWeilLowerStar Λ (affineLine k ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheaf Λ k χ) ≅ (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj L.obj))
    (eM : Nonempty ((WeilSheaf.upperStar f).obj L ≅ M)) :
    Nonempty ((geometricFiberWeilLowerStar Λ (X ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheafOf Λ k X χ s) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ X).obj M.obj) := by
  obtain ⟨e⟩ := e
  obtain ⟨eM⟩ := eM
  obtain ⟨eS⟩ := condensedArtinSchreierOfIso Λ s χ f hf
  exact ⟨(geometricFiberWeilLowerStar Λ (X ↘ Spec (.of k))).mapIso eS ≪≫
    weilUpperStarIsoOfComparison (X := X) (Y := affineLine k) f
      (B := condensedArtinSchreierSheaf Λ k χ) (L := L) e ≪≫
    ((WeilSheaf.objectProperty k ℓ X).ι ⋙ ProEtaleWeilSheaf.toCondensed k ℓ X).mapIso eM⟩

private theorem projectorComparison (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((geometricFiberWeilLowerStar Λ (A ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj
        ((WeilSheaf.objectProperty k ℓ (affineLine k)).ι.obj
          (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)))) :=
  AlgebraicGeometry.ProEtale.condensedArtinSchreierSheaf_weil_comparison k ℓ ψ

omit [Finite k] in
private theorem homOfVector_linearFunction (a : k) :
    AffineSpace.homOfVector (affineLine k ↘ Spec (.of k))
        (fun _ : PUnit.{u + 1} ↦ linearFunction k a) = affineLine.smul k a := by
  refine AffineSpace.hom_ext ?_ (fun i ↦ ?_)
  · rw [AffineSpace.homOfVector_over, affineLine.smul, AffineSpace.smul_over]
  · cases i
    rw [AffineSpace.homOfVector_appTop_coord, affineLine.smul, AffineSpace.smul_appTop_coord]
    rfl

private theorem artinSchreierSmulIso (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty ((WeilSheaf.upperStar (affineLine.smul k a)).obj
        (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)) ≅
      artinSchreier ψ a) :=
  ⟨eqToIso (artinSchreier_eq_upperStar_image ψ a).symm⟩

private theorem isoOfPullbackId {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (f : X ⟶ X) [f.IsOver (Spec (.of k))] (hf : f = 𝟙 X)
    {L M : WeilSheaf k ℓ X} (e : Nonempty ((WeilSheaf.upperStar f).obj L ≅ M)) :
    Nonempty (L ≅ M) := by
  obtain ⟨e⟩ := e
  exact ⟨(WeilSheaf.upperStarIdIso (k₀ := k) (l := ℓ) X).symm.app L ≪≫
    (WeilSheaf.upperStarCongr (k₀ := k) (l := ℓ) hf.symm).app L ≪≫ e⟩

private theorem artinSchreierOneIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)) ≅
      artinSchreier ψ 1) :=
  isoOfPullbackId (X := affineLine k) (affineLine.smul k 1) (affineLine.smul_one k)
    (artinSchreierSmulIso ψ 1)

local notation "P" => affineSpacePair PUnit k

private theorem pairingPullbackComparison
    (χ : AddChar k (MonObj.Γ Λ)) {L : WeilSheaf k ℓ (affineLine k)} {M : WeilSheaf k ℓ P}
    (e : Nonempty ((geometricFiberWeilLowerStar Λ (affineLine k ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheaf Λ k χ) ≅ (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj L.obj))
    (eM : Nonempty ((WeilSheaf.upperStar (X := P) (Y := affineLine k)
        (affineSpacePair.pairing PUnit.{u + 1} k)).obj L ≅ M)) :
    Nonempty ((geometricFiberWeilLowerStar Λ (P ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheafOf Λ k P χ (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ P).obj M.obj) :=
  artinSchreierOfIsoOfComparison (X := P) (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) χ
    (affineSpacePair.pairing PUnit.{u + 1} k) rfl (L := L) (M := M) e eM

private theorem fourierKernelFromImageIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((WeilSheaf.upperStar (affineSpacePair.pairing PUnit.{u + 1} k)).obj
        (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)) ≅
      fourierKernel ψ) :=
  (artinSchreierOneIso ψ).map ((WeilSheaf.upperStar (affineSpacePair.pairing PUnit.{u + 1} k)).mapIso)

-- Keep the structure morphism and both sheaf objects together when changing presentations
-- of a scheme over the finite field.
private structure WeilComparisonData (k : Type u) [Field k] [Finite k] (ℓ : ℕ)
    [Fact ℓ.Prime] where
  X : Scheme.{u}
  base : X.Over (Spec (.of k))
  B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)
  L : @ProEtaleWeilSheaf k _ _ ℓ _ X base

private def WeilComparisonData.IsCompared : WeilComparisonData k ℓ → Prop
  | ⟨X, s, B, L⟩ =>
    letI : X.Over (Spec (.of k)) := s
    Nonempty ((geometricFiberWeilLowerStar Λ (X ↘ Spec (.of k))).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ X).obj L)

omit [Fact (ringChar k ≠ ℓ)] in
private theorem WeilComparisonData.isCompared_mk {X : Scheme.{u}}
    [s : X.Over (Spec (.of k))]
    {B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    {L : ProEtaleWeilSheaf k ℓ X} :
    (WeilComparisonData.mk X s B L : WeilComparisonData k ℓ).IsCompared ↔
      Nonempty ((geometricFiberWeilLowerStar Λ (X ↘ Spec (.of k))).obj B ≅
        (ProEtaleWeilSheaf.toCondensed k ℓ X).obj L) :=
  Iff.rfl

set_option quotPrecheck false in
local notation:max "projData" ψ:arg => (WeilComparisonData.mk A
    (@CanonicallyOverClass.toOverClass Scheme Scheme.instCategory A (Spec (.of k))
      (AffineSpace.over PUnit (Spec (.of k))))
    (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ))
    (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)).obj :
  WeilComparisonData k ℓ)

set_option quotPrecheck false in
local notation:max "projLineData" ψ:arg => (WeilComparisonData.mk (affineLine k)
    (@CanonicallyOverClass.toOverClass Scheme Scheme.instCategory (affineLine k) (Spec (.of k))
      (AffineSpace.over PUnit (Spec (.of k))))
    (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ))
    (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)).obj :
  WeilComparisonData k ℓ)

private theorem projectorComparisonData_eq (ψ : AddChar k (PadicAlgCl ℓ)) :
    (projData ψ) = (projLineData ψ) := rfl

private theorem projectorComparisonData (ψ : AddChar k (PadicAlgCl ℓ)) :
    (projData ψ).IsCompared :=
  WeilComparisonData.isCompared_mk.mpr (projectorComparison ψ)

private theorem projectorComparisonLine (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((geometricFiberWeilLowerStar Λ (affineLine k ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj
        (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)).obj) :=
  WeilComparisonData.isCompared_mk.mp
    ((congrArg WeilComparisonData.IsCompared (projectorComparisonData_eq ψ)).mp
      (projectorComparisonData ψ))

private theorem arithmeticArtinSchreierWeilComparisonFor (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty ((geometricFiberWeilLowerStar Λ (affineLine k ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheafOf Λ k (affineLine k) (condensedFourierCharacter k ℓ ψ)
          (linearFunction k a)) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj
        ((WeilSheaf.objectProperty k ℓ (affineLine k)).ι.obj (artinSchreier ψ a))) :=
  artinSchreierOfIsoOfComparison (X := affineLine k)
    (linearFunction k a) (condensedFourierCharacter k ℓ ψ)
    (affineLine.smul k a) (homOfVector_linearFunction a)
    (L := (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)))
    (M := artinSchreier ψ a) (projectorComparisonLine ψ) (artinSchreierSmulIso ψ a)

/-- The two character sheaves of the standard pairing agree in the condensed Weil model
on the product line. -/
theorem arithmeticFourierKernelWeilComparisonOnPair (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((geometricFiberWeilLowerStar Λ (P ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheafOf Λ k P (condensedFourierCharacter k ℓ ψ)
          (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ P).obj (fourierKernel ψ).obj) :=
  pairingPullbackComparison (condensedFourierCharacter k ℓ ψ)
    (L := (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k ℓ (affineLine k)))
    (M := fourierKernel ψ) (projectorComparisonLine ψ) (fourierKernelFromImageIso ψ)

private theorem ofFintypeOfFinite {α : Type u} [Finite α] (predicate : Fintype α → Prop)
    (I : Fintype α) (h : predicate (Fintype.ofFinite α)) : predicate I :=
  (congrArg predicate (Subsingleton.elim (Fintype.ofFinite α) I)).mp h

/-- The Artin–Schreier comparison for `a x` follows by pulling back the equivariant
comparison of the character-projector images. -/
theorem arithmeticArtinSchreierWeilComparison :
    ArithmeticArtinSchreierWeilComparisonStatement.{u} := by
  intro k _ I ℓ _ _ ψ a
  exact ofFintypeOfFinite (fun J ↦
    letI : Fintype k := J
    Nonempty ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ)
        (affineLine k ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k (affineLine k)
          (condensedFourierCharacter k ℓ ψ) (linearFunction k a)) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj
        ((WeilSheaf.objectProperty k ℓ (affineLine k)).ι.obj (artinSchreier ψ a))))
    I (arithmeticArtinSchreierWeilComparisonFor ψ a)

end Langlands.Henniart.Laumon
