import Langlands.Correspondence.Laumon.LocalFourierConstantExtensionGeometry
import Langlands.Correspondence.Laumon.DerivedOpenExtensionPullback
import Langlands.Correspondence.Laumon.ArtinSchreierTraceBaseChange
import Langlands.Correspondence.Laumon.ArtinSchreierFunctionBaseChange
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.FourierRanks
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

/-!
# The local Fourier kernel under an extension of the constants

For finite fields `k ⊆ k₁`, the pullback along `localFourierProductExtension k k₁` of the local
Fourier kernel of a complex `C` on the punctured end trait over `k`, for the character `ψ`, is
isomorphic to the local Fourier kernel over `k₁`, for the character `ψ ∘ Tr_{k₁/k}`, of any
complex `C₁` isomorphic to the pullback of `C` along the map of end fields
(`nonempty_localFourierKernel_extension`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Plane

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

/-- The change of constants of the plane pulls the standard pairing back to the standard
pairing. -/
theorem fourierPlaneBaseChange_appTop_stdPairing :
    (fourierPlaneBaseChange k k₁).appTop
        (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) =
      AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁)) := by
  rw [AffineSpace.stdPairing, AffineSpace.stdPairing, Fintype.sum_unique, Fintype.sum_unique]
  let x := AffineSpace.coord (Spec (.of k)) (default : PUnit.{u + 1})
  let x₁ := AffineSpace.coord (Spec (.of k₁)) (default : PUnit.{u + 1})
  change (fourierPlaneBaseChange k k₁).appTop
      ((affinePlane.fst k).appTop x * (affinePlane.snd k).appTop x) =
    (affinePlane.fst k₁).appTop x₁ * (affinePlane.snd k₁).appTop x₁
  have hx : (lineBaseChange k k₁).appTop x = x₁ := AffineSpace.map_appTop_coord _ _
  have hfst := congrArg (fun f : affinePlane k₁ ⟶ affineLine k => f.appTop x)
    (fourierPlaneBaseChange_fst' k k₁)
  have hsnd := congrArg (fun f : affinePlane k₁ ⟶ affineLine k => f.appTop x)
    (fourierPlaneBaseChange_snd' k k₁)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hx] at hfst hsnd
  rw [map_mul, hfst, hsnd]

variable [Fintype k] [Fintype k₁] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar k₁ ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The plane `𝔸¹ ×_K 𝔸¹` as a fibre product over `Spec K`. -/
abbrev planeFibreProduct (K : Type u) [Field K] : Scheme.{u} :=
  pullback (affineLine K ↘ Spec (.of K)) (affineLine K ↘ Spec (.of K))

/-- The plane over `K` as a scheme over `Spec K`, through the first projection. -/
abbrev planeFibreProductOver (K : Type u) [Field K] :
    (planeFibreProduct K).Over (Spec (.of K)) :=
  ⟨pullback.fst _ _ ≫ affineLine K ↘ Spec (.of K)⟩

/-- The plane over `k₁` as a scheme over `Spec k`. -/
abbrev planeFibreProductOverBase : (planeFibreProduct k₁).Over (Spec (.of k)) :=
  ⟨(planeFibreProductOver k₁).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁))⟩

attribute [local irreducible] condensedArtinSchreierSheaf

omit [Fintype k₁] [Fact (ringChar k₁ ≠ ℓ)] in
/-- The pullback of the Fourier kernel over `k` to the plane over `k₁` is the Artin–Schreier
sheaf of `ψ` of the standard pairing over `k₁`, with the plane over `k₁` regarded over `k`. -/
theorem nonempty_fourierKernel_pullback_pairing (ψ : AddChar k (PadicAlgCl ℓ)) :
    letI := planeFibreProductOverBase k k₁
    Nonempty (L((fourierPlaneBaseChange k k₁)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf Λ k (planeFibreProduct k₁)
          (condensedFourierCharacter k ℓ ψ)
          (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁))))) := by
  let := planeFibreProductOver k
  let := planeFibreProductOverBase k k₁
  let f : planeFibreProduct k₁ ⟶ planeFibreProduct k := fourierPlaneBaseChange k k₁
  have : f.IsOver (Spec (.of k)) := by
    constructor
    change fourierPlaneBaseChange k k₁ ≫ affinePlane.fst k ≫ (affineLine k ↘ Spec (.of k)) =
      (affinePlane.fst k₁ ≫ (affineLine k₁ ↘ Spec (.of k₁))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k₁))
    rw [fourierPlaneBaseChange_fst'_assoc, lineBaseChange, AffineSpace.map_over, Category.assoc]
  have e := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback
    Λ k f (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))
  rw [show f.appTop _ = _ from fourierPlaneBaseChange_appTop_stdPairing k k₁] at e
  exact e

/-- **The Fourier kernel under an extension of the constants**: the pullback of `Lψ(xx')` along
the change of constants of the plane is `L_{ψ ∘ Tr}(xx')`. -/
theorem nonempty_fourierKernel_extension (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (L((fourierPlaneBaseChange k k₁)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj ≅
      (arithmeticFourierKernel k₁ ℓ (traceCharacter k ψ k₁)).obj) := by
  obtain ⟨e₀⟩ := nonempty_fourierKernel_pullback_pairing k k₁ ℓ ψ
  obtain ⟨e₁⟩ := nonempty_artinSchreierSheafOfIsoOfLineChange k k₁ Λ
    (X := planeFibreProduct k₁) (p := planeFibreProductOverBase k k₁)
    (p₁ := planeFibreProductOver k₁) (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) rfl
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁)))
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter k₁ ℓ (traceCharacter k ψ k₁))
    (artinSchreierTraceBaseChangeIso k k₁ ℓ ψ)
  exact ⟨e₀ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e₁⟩

end Plane

section Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

variable {X X₁ U U₁ T T₁ N N₁ P P₁ : Scheme.{u}}
  {j : U ⟶ X} {j₁ : U₁ ⟶ X₁} [IsOpenImmersion j] [IsOpenImmersion j₁] [QuasiCompact j₁]
  {G : X₁ ⟶ X} {E : U₁ ⟶ U}
  {jη : N ⟶ T} {jη₁ : N₁ ⟶ T₁} [IsOpenImmersion jη] [IsOpenImmersion jη₁] [QuasiCompact jη₁]
  {r : T₁ ⟶ T} {rη : N₁ ⟶ N} {a : U ⟶ T} {a₁ : U₁ ⟶ T₁}
  {q : U ⟶ P} {q₁ : U₁ ⟶ P₁} {m : P₁ ⟶ P}

/-- The pullback of a kernel `j_!(a^* jη_! C ⊗ q^* W)` along a map `G` whose restriction `E` to
the open `U` is Cartesian, with Cartesian square `(rη, jη₁, jη, r)` of the open immersions
`jη`, `a₁ ≫ r = E ≫ a` and `q₁ ≫ m = E ≫ q`, is the kernel of the pulled-back data. -/
theorem nonempty_openExtensionKernel_pullback (sq : IsPullback E j₁ j G)
    (sqη : IsPullback rη jη₁ jη r) (ha : a₁ ≫ r = E ≫ a) (hq : q₁ ≫ m = E ≫ q)
    {C : DΛ[N]} {C₁ : DΛ[N₁]} (eC : L((rη)^*⟦Λ⟧).obj C ≅ C₁)
    {W : DΛ[P]} {W₁ : DΛ[P₁]} (eW : L((m)^*⟦Λ⟧).obj W ≅ W₁) :
    Nonempty (L((G)^*⟦Λ⟧).obj (D((j)_!open⟦Λ⟧).obj
        (L((a)^*⟦Λ⟧).obj (D((jη)_!open⟦Λ⟧).obj C) ⊗ L((q)^*⟦Λ⟧).obj W)) ≅
      D((j₁)_!open⟦Λ⟧).obj
        (L((a₁)^*⟦Λ⟧).obj (D((jη₁)_!open⟦Λ⟧).obj C₁) ⊗ L((q₁)^*⟦Λ⟧).obj W₁)) :=
  ⟨derivedOpenExtensionPullbackIso Λ sq _ ≪≫ D((j₁)_!open⟦Λ⟧).mapIso
    ((Functor.Monoidal.μIso L((E)^*⟦Λ⟧) _ _).symm ≪≫ tensorIso
      ((leftDerivedUpperStarComp Λ E a).symm.app _ ≪≫
        (leftDerivedUpperStarCompOfEq Λ ha).app _ ≪≫
        L((a₁)^*⟦Λ⟧).mapIso
          (derivedOpenExtensionPullbackIso Λ sqη C ≪≫ D((jη₁)_!open⟦Λ⟧).mapIso eC))
      ((leftDerivedUpperStarComp Λ E q).symm.app _ ≪≫
        (leftDerivedUpperStarCompOfEq Λ hq).app _ ≪≫ L((q₁)^*⟦Λ⟧).mapIso eW))⟩

end Generic

section Kernel

variable (k k₁ : Type u) [Field k] [Field k₁]

instance quasiCompact_localFourierPhaseInclusion (φ : LocalFourierPhase) :
    QuasiCompact (φ.inclusion k) := by
  cases φ
  · exact inferInstanceAs (QuasiCompact
      (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)))
  · exact inferInstanceAs (QuasiCompact
      (pullback.fst (localFourierSource k) (puncturedEndToTrait k .infinity)))
  · exact inferInstanceAs (QuasiCompact
      (pullback.fst (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)))

variable [Fintype k] [Fintype k₁] [Algebra k k₁] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- **The local Fourier kernel under an extension of the constants.** If `C₁` is the pullback
of `C` along the map of end fields, the pullback of the local Fourier kernel of `C` for `ψ` along
the map of products is the local Fourier kernel of `C₁` for `ψ ∘ Tr_{k₁/k}`. -/
theorem nonempty_localFourierKernel_extension (ψ : AddChar k (PadicAlgCl ℓ))
    (φ : LocalFourierPhase) (C : DΛ[puncturedEnd k .zero]) (C₁ : DΛ[puncturedEnd k₁ .zero])
    (eC : L((Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))^*⟦Λ⟧).obj C ≅ C₁) :
    Nonempty (L((localFourierProductExtension k k₁)^*⟦Λ⟧).obj
        ((localFourierKernel ℓ ψ φ).obj C) ≅
      (localFourierKernel ℓ (traceCharacter k ψ k₁) φ).obj C₁) := by
  obtain ⟨eW⟩ := nonempty_fourierKernel_extension k k₁ ℓ ψ
  exact nonempty_openExtensionKernel_pullback Λ (LocalFourierPhase.isPullback_extensionMap k k₁ φ)
    (isPullback_puncturedEndToTrait k k₁ .zero) (LocalFourierPhase.extensionMap_source k k₁ φ)
    (LocalFourierPhase.planeMap_extension k k₁ φ) eC eW

end Kernel

end Langlands.Henniart.Laumon
