import Langlands.Geometry.EtaleFirstLegFrobeniusContraction
import Langlands.Geometry.LambdaAdicComparison
import WeilConjectures.TraceFormula.PointDualizable
import WeilConjectures.TraceFormula.PointTrace

/-! # The package correspondence attached to the Frobenius twist -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped BigOperators CategoryTheory.Functor CategoryTheory.Obj

universe u wX wC wR

set_option autoImplicit false

attribute [local instance] boundedConstructibleBraiding

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω))
  {Γ : Type u} [Group Γ] (P : Action X.Etale Γ)

/-- The support of the geometric correspondence as a scheme over the base point. -/
abbrev packageSupport : Over (Spec (.of Ω)) :=
  Over.mk (P.V.hom ≫ s)

/-- The torsor projection over the base point. -/
abbrev packageFirstLeg : packageSupport s P ⟶ Over.mk s :=
  Over.homMk P.V.hom

/-- The second leg, before twisting, over the base point. -/
abbrev packageUntwistedSecondLeg (c₂' : P.V.left ⟶ X)
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) : packageSupport s P ⟶ Over.mk s :=
  Over.homMk c₂' hc₂'

/-- The lift of model Frobenius over the base point. -/
abbrev packageFrobenius (Fj : X ⟶ X) (hFj : Fj ≫ s = s) : Over.mk s ⟶ Over.mk s :=
  Over.homMk Fj hFj

section Correspondence

variable [Fintype Γ] (hP : IsFiniteGeometricTorsor X P) [hFinite : IsFinite P.V.hom] [LocallyOfFiniteType (Over.mk s).hom]
  [QuasiCompact (Over.mk s).hom] [IsSeparated (Over.mk s).hom]

local instance : LocallyOfFiniteType (packageSupport s P).hom :=
  haveI : LocallyOfFiniteType s := ‹LocallyOfFiniteType (Over.mk s).hom›
  inferInstanceAs (LocallyOfFiniteType (P.V.hom ≫ s))

local instance : QuasiCompact (packageSupport s P).hom :=
  haveI : QuasiCompact s := ‹QuasiCompact (Over.mk s).hom›
  inferInstanceAs (QuasiCompact (P.V.hom ≫ s))

local instance : IsSeparated (packageSupport s P).hom :=
  haveI : IsSeparated s := ‹IsSeparated (Over.mk s).hom›
  inferInstanceAs (IsSeparated (P.V.hom ≫ s))

variable {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
  {𝒦 : Dᵇc((Over.mk s).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
  {c₂' : P.V.left ⟶ X} (hc₂' : c₂' ≫ s = P.V.hom ≫ s)
  {Fj : X ⟶ X} (hFj : Fj ≫ s = s)

local notation "pullback[" f "]" =>
  boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f

/-- The twisted correspondence from the pro-étale pullback maps for Frobenius and
the second leg. The mate of the Galois trace maps to the exceptional pullback. -/
def packageCorrespondenceOfPullbackMaps
    (φ : (pullback[packageFrobenius s Fj hFj]).obj 𝒦 ⟶ 𝒦)
    (v : (pullback[packageUntwistedSecondLeg s P c₂' hc₂']).obj 𝒦 ⟶
      (pullback[packageFirstLeg s P]).obj 𝒦) :
    Correspondence ℓ 𝒦 := by
  haveI : Etale (packageFirstLeg s P).left := P.V.prop
  haveI : IsFinite (packageFirstLeg s P).left := hP.2.1
  haveI : Surjective (packageFirstLeg s P).left := ⟨hP.2.2.1⟩
  let d := packageUntwistedSecondLeg s P c₂' hc₂'
  let F := packageFrobenius s Fj hFj
  exact
    { C := packageSupport s P
      c₁ := packageFirstLeg s P
      c₂ := d ≫ F
      u := (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ d F).hom.app 𝒦 ≫
        (pullback[d]).map φ ≫ v ≫
        (torsorUpperStarToUpperShriek ℓ (packageFirstLeg s P) (deck_inv_comp P)
          (deck_inv_comp_deck_inv P) (isGaloisAction_deck_inv P hP)).app 𝒦 }

/-- A fixed rational point in the over category is a Library fixed point, with its
structure triangle given by the rational point's commutativity condition. -/
def packageFixedPointsEquiv
    (φ : (pullback[packageFrobenius s Fj hFj]).obj 𝒦 ⟶ 𝒦)
    (v : (pullback[packageUntwistedSecondLeg s P c₂' hc₂']).obj 𝒦 ⟶
      (pullback[packageFirstLeg s P]).obj 𝒦) :
    (packageCorrespondenceOfPullbackMaps s P hP hc₂' hFj φ v).FixedRationalPoints ≃
      fixedPoints s P.V.hom c₂' Fj where
  toFun y :=
    ⟨y.1.left, Over.w y.1, by
      have h := congrArg Over.Hom.left y.2
      change y.1.left ≫ P.V.hom = y.1.left ≫ (c₂' ≫ Fj) at h
      exact h.trans (Category.assoc _ _ _).symm⟩
  invFun y :=
    ⟨Over.homMk y.1 y.2.1, Over.OverMorphism.ext (by
      change y.1 ≫ P.V.hom = y.1 ≫ (c₂' ≫ Fj)
      exact y.2.2.trans (Category.assoc _ _ _))⟩
  left_inv y := Subtype.ext (Over.OverMorphism.ext rfl)
  right_inv y := Subtype.ext rfl

section Realization

variable {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {A : CoefficientPresentation ℓ 𝒪 K} (D : RealizationData A (Ω := Ω))
  (S : LisseSystems 𝒪 X)

include hFinite

/-- Realize the two maps of lisse systems by the ordinary pullback comparison
and use them as the coefficients of the twisted correspondence. -/
def packageCorrespondence
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪) :
    Correspondence ℓ ((D.realize (SeparatedFiniteType.of (Over.mk s))).obj S) := by
  let XΩ := SeparatedFiniteType.of (Over.mk s)
  let YΩ := SeparatedFiniteType.of (packageSupport s P)
  exact packageCorrespondenceOfPullbackMaps s P hP hc₂' hFj
    (D.pullbackCoefficient (X := XΩ) (Y := XΩ) (S := S) (T := S)
      (packageFrobenius s Fj hFj) (ObjectProperty.homMk φ))
    (D.pullbackMap (X := XΩ) (Y := XΩ) (Z := YΩ) (S := S) (T := S)
      (packageUntwistedSecondLeg s P c₂' hc₂') (packageFirstLeg s P)
      (ObjectProperty.homMk v))

end Realization

end Correspondence

set_option maxHeartbeats 600000 in
/-- For the geometric Frobenius twist, the realized correspondence has the
Library's fixed points. Its global operator agrees degreewise after scalar
extension and its categorical trace is the alternating sum of the extended
λ-adic traces. On a contracting support restriction the categorical stalk
trace agrees with the extended λ-adic trace of the local operator. -/
def FrobeniusCorrespondencePackageStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (X₀ X C₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k)) [Smooth f₀] [IsProper f₀]
    (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω)) (hX : IsPullback pr s f₀ (Spec.algebraMap k Ω))
    (c₁ c₂ : C₀ ⟶ X₀) [IsFinite c₁] [Etale c₁] [IsProper c₂],
    c₁ ≫ f₀ = c₂ ≫ f₀ →
  ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) (prC : P.V.left ⟶ C₀)
    (hC : IsPullback prC P.V.hom c₁ pr) (c₂' : P.V.left ⟶ X)
    (hc₂ : c₂' ≫ pr = prC ≫ c₂) (hc₂' : c₂' ≫ s = P.V.hom ≫ s)
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CharZero 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [Finite (IsLocalRing.ResidueField 𝒪)] (K : Type u) [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] (ℓ : ℕ) [Fact ℓ.Prime],
    ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ∀ (hℓ : ringChar k ≠ ℓ) (A : CoefficientPresentation ℓ 𝒪 K),
    letI : Fact (ringChar Ω).Prime :=
      ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
    letI : Fact (ringChar Ω ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  ∀ (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (v : L ⋙ inverseImage c₂ 𝒪 ⟶ L ⋙ inverseImage c₁ 𝒪)
    (hL : IsLisseReductionSystem L) (j : ℕ), 0 < j →
  ∀ (Fj : X ⟶ X) (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (hFjΩ : Fj ≫ s = s),
    letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
    letI : IsFinite P.V.hom := hP.2.1
    letI : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) hX inferInstance
    letI : IsProper (Over.mk s).hom := ‹IsProper s›
    letI : LocallyOfFiniteType (Over.mk s).hom := inferInstanceAs (LocallyOfFiniteType s)
    letI : QuasiCompact (Over.mk s).hom := inferInstanceAs (QuasiCompact s)
    letI : IsSeparated (Over.mk s).hom := inferInstanceAs (IsSeparated s)
    let XΩ := SeparatedFiniteType.of (Over.mk s)
    letI : IsProper XΩ.base.hom := ‹IsProper (Over.mk s).hom›
    let S := (B.realization.pull pr).obj (⟨L, hL⟩ : LisseSystems 𝒪 X₀)
    let φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj :=
      (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
    let v' : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪 :=
      correspondenceCoefficient (pr := pr) (prC := prC) (L := L) hC.w.symm hc₂ v
    let 𝒦 := (B.realization.realize XΩ).obj S
    let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v'
    let points : c.FixedRationalPoints ≃ fixedPoints s P.V.hom c₂' Fj :=
      packageFixedPointsEquiv s P hP hc₂' hFjΩ _ _
    letI : IsProper c.c₂.left := by
      change IsProper (c₂' ≫ Fj)
      have : IsProper ((c₂' ≫ Fj) ≫ s) := by
        rw [Category.assoc, hFjΩ, hc₂']
        infer_instance
      exact IsProper.of_comp (c₂' ≫ Fj) s
    let R := (boundedConstructibleLowerShriek ℓ (toPoint XΩ.base)).obj 𝒦
    letI : HasRightDual R := (nonempty_hasRightDual_point ℓ Ω R).some
    Nonempty (c.FixedRationalPoints ≃ fixedPoints s P.V.hom c₂' Fj) ∧
      (∀ i : ℕ,
        let e := (B.cohomologyIso XΩ i).hom.app S
        (extendedLambdaModules A).map (globalOperator P hP (S := S.obj) i φ v') ≫ e =
          e ≫ (pointGrade ℓ Ω i).map c.globalOperator) ∧
      (∃ N : ℕ,
        (∀ i : ℕ, N ≤ i → Subsingleton (lambdaSpace K (S.obj ⋙ cohomology X 𝒪 i))) ∧
        categoricalTrace c.globalOperator =
          padicAlgClUnitEndRingHom ℓ (point Ω) (A.embedding
            (∑ i ∈ Finset.range N, (-1 : K) ^ i *
              lambdaTrace K (globalOperator P hP (S := S.obj) i φ v')))) ∧
      (∀ (y : c.FixedRationalPoints) (W : c.C.left.Opens)
        (z : RationalPoint (c.restrictSupport W).C),
        z ≫ c.supportOpenInclusion W = y.1 →
        ∀ (hc : (c.restrictSupport W).IsContractingAt z),
          let x := points y
          let T := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
            (z ≫ (c.restrictSupport W).c₁)).obj 𝒦
          letI : HasRightDual T := (nonempty_hasRightDual_point ℓ Ω T).some
          categoricalTrace (Correspondence.contractingStalkMap hc) =
            padicAlgClUnitEndRingHom ℓ (point Ω)
              (A.embedding (lambdaTrace K (localOperator φ v' x.1 x.2.2))))

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
