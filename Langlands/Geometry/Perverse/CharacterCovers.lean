import Langlands.Geometry.Perverse.ImmersionSupport
import Langlands.Correspondence.Laumon.ArithmeticKummerHomothety
import Langlands.Correspondence.Laumon.LisseLineSepClosedPoint
import Langlands.Correspondence.Laumon.TrivialCharacterFourierKernel
import Langlands.Correspondence.Laumon.ArtinSchreierZero
import Langlands.Correspondence.Laumon.WeilTensorDegreeZero
import WeilConjectures.AlgebraicGeometry.AffineSpace.FiniteFieldArtinSchreierMap

/-! # Finite étale trivializations for the twists in the line argument -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 30000] adicDerived

/-- A bounded constructible complex whose pullback along some finite étale
surjection is isomorphic to the tensor unit of the ambient derived category. -/
def TrivialOnCover {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} (K : Db ℓ X) : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ X), IsFinite p ∧ Etale p ∧ Surjective p ∧
    Nonempty (((pull ℓ p).obj K).obj ≅ 𝟙_ _)

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private def pullCompIso (a : Z ⟶ Y) (b : Y ⟶ X) (K : Db ℓ X) :
    ((pull ℓ (a ≫ b)).obj K).obj ≅ ((pull ℓ a).obj ((pull ℓ b).obj K)).obj :=
  (leftDerivedUpperStarComp Λ a b).app K.obj

/-- Base change of a trivializing cover gives a trivialization of any pullback. -/
lemma TrivialOnCover.pull {K : Db ℓ X} (h : TrivialOnCover K) (f : Y ⟶ X) :
    TrivialOnCover ((pull ℓ f).obj K) := by
  obtain ⟨T, p, _, _, _, ⟨e⟩⟩ := h
  let a := pullback.fst f p
  let b := pullback.snd f p
  refine ⟨pullback f p, a, inferInstance, inferInstance, inferInstance, ?_⟩
  have hc : ((Perverse.pull ℓ (a ≫ f)).obj K).obj = ((Perverse.pull ℓ (b ≫ p)).obj K).obj :=
    congrArg (fun g ↦ ((Perverse.pull ℓ g).obj K).obj) pullback.condition
  exact ⟨(pullCompIso a f K).symm ≪≫ eqToIso hc ≪≫ pullCompIso b p K ≪≫
    (upperStar Λ b).leftDerivedFunctor.mapIso e ≪≫ leftDerivedUpperStarUnitIso Λ b⟩

private def TrivialModule (M : Modules ℓ X) : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ X), IsFinite p ∧ Etale p ∧ Surjective p ∧
    Nonempty ((upperStar Λ p).obj M ≅ 𝟙_ _)

private lemma singleTrivial {N : Modules ℓ X} (h : TrivialModule N) (K : Db ℓ X)
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj N) : TrivialOnCover K := by
  obtain ⟨Y, p, hf, he, hs, ⟨a⟩⟩ := h
  exact ⟨Y, p, hf, he, hs,
    ⟨(upperStar Λ p).leftDerivedFunctor.mapIso e ≪≫ leftDerivedUpperStarSingleIsoTensorUnit Λ p a⟩⟩

private lemma trivialModulePull (f : X ⟶ Z) {N : Modules ℓ Z} (h : TrivialModule N) :
    TrivialModule ((upperStar Λ f).obj N) := by
  obtain ⟨Y, p, _, _, _, ⟨a⟩⟩ := h
  refine ⟨pullback f p, pullback.fst f p, inferInstance, inferInstance, inferInstance, ?_⟩
  exact ⟨(upperStarComp Λ (pullback.fst f p) f).symm.app N ≪≫
    (upperStarCongr Λ (pullback.condition (f := f) (g := p))).app N ≪≫
    upperStarCompObjIsoTensorUnit Λ (pullback.snd f p) p a⟩

private def kummerPullbackIso [ConnectedSpace X] {f ζ : Γ(X, ⊤)} {n : ℕ} [NeZero n]
    (hζ : ζ ^ n = 1) (hn : IsUnit (n : Γ(X, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (hs : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (upperStar Λ (X.kummerCoverπ n f)).obj (condensedKummerLine (f := f) hζ ℓ χ) ≅ 𝟙_ _ :=
  @asIso _ _ _ _ _ (condensedKummerLine_coverAdjoint_isIso hζ hn hf s hs ℓ χ)

private lemma trivialKummerModule [ConnectedSpace X] {f ζ : Γ(X, ⊤)} {n : ℕ} [NeZero n]
    (hζ : ζ ^ n = 1) (hn : IsUnit (n : Γ(X, ⊤))) (hf : IsUnit f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (hs : IsPrimitiveRoot ((Scheme.pointRingHom s).hom ζ) n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    TrivialModule (condensedKummerLine (f := f) hζ ℓ χ) := by
  exact ⟨_, X.kummerCoverπ n f, (Scheme.kummerFiniteEtale hn hf).property,
    (Scheme.kummerFiniteEtale hn hf).obj.prop, (Scheme.EtaleTorsor.kummer _ hζ hn hf s hs).surjective,
    ⟨kummerPullbackIso hζ hn hf s hs χ⟩⟩

end

section
variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- On a separated finite type scheme the trivialization can be used inside the
bounded constructible category, with the cover viewed over the same field. -/
lemma TrivialOnCover.exists_over {K : Db ℓ X.left} (h : TrivialOnCover K) :
    ∃ (Y : Over (Spec (.of k))) (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom)
      (_ : IsSeparated Y.hom) (p : Y ⟶ X), IsFinite p.left ∧ Etale p.left ∧ Surjective p.left ∧
      Nonempty ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p).obj K ≅ 𝟙_ _) := by
  obtain ⟨Z, f, hf, he, hs, ⟨e⟩⟩ := h
  let Y : Over (Spec (.of k)) := Over.mk (f ≫ X.hom)
  let p : Y ⟶ X := Over.homMk f rfl
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (f ≫ X.hom))
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (f ≫ X.hom))
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated (f ≫ X.hom))
  exact ⟨Y, inferInstance, inferInstance, inferInstance, p, hf, he, hs, ⟨ObjectProperty.isoMk _ e⟩⟩

end
variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fact (ringChar k ≠ ℓ)] in
private def artinPullbackIso (χ : AddChar k (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))) :
    (upperStar Λ (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) (Fintype.card k))).obj
      (condensedArtinSchreierSheaf Λ k χ) ≅ 𝟙_ _ :=
  letI := (isUnit_card_padicAlgClRingObj k ℓ).invertible
  condensedArtinSchreierSheafPullbackIso Λ k χ

omit [Fact (ringChar k ≠ ℓ)] in
private lemma trivialASModule (χ : AddChar k (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))) :
    TrivialModule (condensedArtinSchreierSheaf Λ k χ) :=
  ⟨_, AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) (Fintype.card k),
    (AffineSpace.finiteField_artinSchreier_map k).1, (AffineSpace.finiteField_artinSchreier_map k).2.1,
    ⟨(AffineSpace.finiteField_artinSchreier_map k).2.2.1⟩, ⟨artinPullbackIso k ℓ χ⟩⟩

omit [Fact (ringChar k ≠ ℓ)] in
private lemma trivialASOf (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (χ : AddChar k (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))) (b : Γ(X, ⊤)) :
    TrivialModule (condensedArtinSchreierSheafOf Λ k X χ b) :=
  trivialModulePull (AffineSpace.homOfVector (X ↘ Spec (.of k)) (fun _ : PUnit.{u + 1} ↦ b))
    (trivialASModule k ℓ χ)

omit [Fact (ringChar k ≠ ℓ)] in
private lemma trivialFourierSheaf (ψ : AddChar k (PadicAlgCl ℓ)) :
    TrivialModule (arithmeticFourierKernelSheaf ψ) := by
  let : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) := ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  exact trivialASOf k ℓ _ (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))

/-- The pullback of the Artin–Schreier cover by the pairing trivializes the Fourier kernel. -/
lemma fourierKernelTrivialOnCover (ψ : AddChar k (PadicAlgCl ℓ)) :
    TrivialOnCover (arithmeticFourierKernel k ℓ ψ) :=
  singleTrivial (trivialFourierSheaf k ℓ ψ) (arithmeticFourierKernel k ℓ ψ) (Iso.refl _)

omit [Fact (ringChar k ≠ ℓ)] in
/-- The torsor of roots of the punctured coordinate trivializes its Kummer line. -/
lemma kummerTrivialOnCover (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    TrivialOnCover (boundedConstructibleKummerLine k ℓ n hζ₀ χ) := by
  let U := fourierPuncturedLine k
  let f := puncturedCoordinate k
  have hn := kummerExponent_isUnit_section U hζ₀
  have hf : IsUnit f := gmCoordinate_isUnit k
  let a := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let s : Spec (.of (AlgebraicClosure k)) ⟶ U.left := puncturedLineOne k a
  have hζ := puncturedRootOfUnity_pow k n hζ₀
  have hs := kummerConstantRoot_isPrimitiveRoot U s hζ₀
  exact singleTrivial (trivialKummerModule hζ hn hf s hs χ) (boundedConstructibleKummerLine k ℓ n hζ₀ χ)
    ((DerivedCategory.singleFunctor _ 0).mapIso
      (eqToIso (kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ)))

end Langlands.Geometry.Perverse.WeightAmplification
