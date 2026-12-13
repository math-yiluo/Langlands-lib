import Langlands.Geometry.EtaleFrobeniusOpenNormalization
import Langlands.Geometry.ProEtaleTorsorTracePullback

/-! # Local trace of the packaged Frobenius correspondence -/

noncomputable section

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped BigOperators CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "U[" f "]" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f
variable {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {A : CoefficientPresentation ℓ 𝒪 K}

open MonoidalCategory

set_option maxHeartbeats 850000 in
theorem restrictedTwistTrace [IsAlgClosed Ω] {X Y Z : SeparatedFiniteType Ω}
    (f d : Y.base ⟶ X.base) (F : X.base ⟶ X.base) (j : Z.base ⟶ Y.base)
    [IsOpenImmersion j.left] [IsFinite f.left] [Etale f.left] [Surjective f.left]
    {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y.base.left ⟶ Y.base.left)) [∀ i, IsIso (ρ i)]
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ i j, ρ i ≫ ρ j = ρ (i * j))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω)) (S : LisseSystems 𝒪 X.base.left)
    (φ : (B.realization.pull F.left).obj S ⟶ S)
    (v : (B.realization.pull d.left).obj S ⟶ (B.realization.pull f.left).obj S)
    (z : RationalPoint Z.base) (hz : z ≫ (j ≫ f) = z ≫ (j ≫ (d ≫ F)))
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    (hfree : ∀ i, (z ≫ j).left ≫ ρ i = (z ≫ j).left → i = 1) :
    let D := B.realization
    let M := (D.realize X).obj S
    let τ := (torsorUpperStarToUpperShriek ℓ f hρ hmul hgal).app M
    let c := restrictedTwist (X := X) (Y := Y) (Z := Z) f d F j (D.pullbackCoefficient F φ)
      (D.pullbackMap d f v) τ
    let y := z ≫ j
    let hy := (Category.assoc z j f).trans (hz.trans
      ((Category.assoc y d F).trans (Category.assoc z j (d ≫ F))).symm)
    letI : HasRightDual ((U[z ≫ c.c₁]).obj M) := (nonempty_hasRightDual_point ℓ Ω _).some
    categoricalTrace (Correspondence.restrictedStalkMap (c := c) (y := z) hz sq) =
      padicAlgClUnitEndRingHom ℓ (point Ω)
        (A.embedding (lambdaTrace K (localOperator φ.hom v.hom y.left (congrArg Over.Hom.left hy)))) := by
  intro D M τ c y hy
  let : HasRightDual ((U[y ≫ f]).obj M) := (nonempty_hasRightDual_point ℓ Ω _).some
  let : HasRightDual ((U[z ≫ (j ≫ f)]).obj M) := (nonempty_hasRightDual_point ℓ Ω _).some
  have hε := openTorsorNormalization j f z sq ρ hρ hmul hgal hfree M
  have h := restrictedStalkMap_eq_ordinaryLocalOperator f d F j (D.pullbackCoefficient F φ)
    (D.pullbackMap d f v) τ z hz sq hε
  let e := eqToIso (congrArg (fun q : RationalPoint X.base => (U[q]).obj M) (Category.assoc z j f))
  have ht := ordinaryLocalOperatorTrace f d F B S φ v y hy
  unfold OrdinaryLocalOperatorTraceStatement at ht
  refine Eq.trans ?_ ht
  exact End.ext (trace_eq_of_iso e _ _ h.symm).symm

set_option maxHeartbeats 600000 in
/-- Comparison of the trace at any contracting open lift of a fixed rational point. -/
def PackageLocalComparisonStatement
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {A : CoefficientPresentation ℓ 𝒪 K}
    {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsProper s]
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) [IsFinite P.V.hom]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 X) {c₂' : P.V.left ⟶ X} {Fj : X ⟶ X}
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) (hFjΩ : Fj ≫ s = s)
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪) : Prop :=
    letI : IsProper (Over.mk s).hom := ‹IsProper s›
    let XΩ := SeparatedFiniteType.of (Over.mk s)
    let 𝒦 := (B.realization.realize XΩ).obj S
    let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v
    let points : c.FixedRationalPoints ≃ fixedPoints s P.V.hom c₂' Fj :=
      packageFixedPointsEquiv s P hP hc₂' hFjΩ _ _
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
            (A.embedding (lambdaTrace K (localOperator φ v x.1 x.2.2))))

private theorem trace_at_eq [IsAlgClosed Ω] {X : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {M : Realized ℓ X.left} (r r' : Correspondence ℓ (X := X) M)
    (z : RationalPoint r.C) (z' : RationalPoint r'.C) (hc : r.IsContractingAt z)
    (he : z' ≫ r'.c₁ = z' ≫ r'.c₂) (hs : IsPullback z' (𝟙 (point Ω)) r'.c₁ (z' ≫ r'.c₁))
    (hr : r = r') (hz : HEq z z') :
    letI : HasRightDual ((U[z ≫ r.c₁]).obj M) := (nonempty_hasRightDual_point ℓ Ω _).some
    letI : HasRightDual ((U[z' ≫ r'.c₁]).obj M) := (nonempty_hasRightDual_point ℓ Ω _).some
    categoricalTrace (Correspondence.contractingStalkMap hc) =
      categoricalTrace (Correspondence.restrictedStalkMap (c := r') (y := z') he hs) := by
  subst r'
  obtain rfl := eq_of_heq hz
  rfl

omit [Fact (Nat.Prime (ringChar Ω))] [IsLocalRing 𝒪] in
private theorem local_trace_congr (K : Type u) [Field K] [Algebra 𝒪 K]
    {X C : Scheme.{u}} {F : X ⟶ X} {f d : C ⟶ X} {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (φ : S ⋙ inverseImage F 𝒪 ⟶ S)
    (v : S ⋙ inverseImage d 𝒪 ⟶ S ⋙ inverseImage f 𝒪)
    {x y : Spec (.of Ω) ⟶ C} (hx : x ≫ f = (x ≫ d) ≫ F) (hy : y ≫ f = (y ≫ d) ≫ F)
    (e : x = y) : lambdaTrace K (localOperator φ v x hx) = lambdaTrace K (localOperator φ v y hy) := by
  subst y
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 65000 in
theorem packageLocalComparison
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {A : CoefficientPresentation ℓ 𝒪 K}
    {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsProper s]
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) [IsFinite P.V.hom]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 X) {c₂' : P.V.left ⟶ X} {Fj : X ⟶ X}
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) (hFjΩ : Fj ≫ s = s)
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪) :
    PackageLocalComparisonStatement s P hP B S hc₂' hFjΩ φ v := by
  let : IsProper (Over.mk s).hom := ‹IsProper s›
  let : IsProper (packageSupport s P).hom := inferInstanceAs (IsProper (P.V.hom ≫ s))
  unfold PackageLocalComparisonStatement
  intro XΩ 𝒦 c points y W z hz hc
  let YΩ := SeparatedFiniteType.of (packageSupport s P)
  let ZΩ := SeparatedFiniteType.of (c.restrictSupport W).C
  let i : ZΩ.base ⟶ YΩ.base := c.supportOpenInclusion W
  let f : YΩ.base ⟶ XΩ.base := packageFirstLeg s P
  let d : YΩ.base ⟶ XΩ.base := packageUntwistedSecondLeg s P c₂' hc₂'
  let F : XΩ.base ⟶ XΩ.base := packageFrobenius s Fj hFjΩ
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hf : IsFinite f.left := hP.2.1
  have het : Etale f.left := P.V.prop
  have hsur : Surjective f.left := ⟨hP.2.2.1⟩
  let φ₀ : (B.realization.pull F.left).obj S ⟶ S := ObjectProperty.homMk φ
  let v₀ : (B.realization.pull d.left).obj S ⟶ (B.realization.pull f.left).obj S :=
    ObjectProperty.homMk v
  have he : z ≫ (i ≫ f) = z ≫ (i ≫ (d ≫ F)) := hc.comp_c₁_eq_comp_c₂
  have hs : IsPullback z (𝟙 (point Ω)) (i ≫ f) (z ≫ (i ≫ f)) := hc.isPullback
  have hρ : ∀ a : Γ, IsIso (show YΩ.base.left ⟶ YΩ.base.left from deck P a⁻¹) :=
    fun a => inferInstanceAs (IsIso (deck P a⁻¹))
  have ht := restrictedTwistTrace (X := XΩ) (Y := YΩ) (Z := ZΩ) f d F i
    (fun a : Γ => deck P a⁻¹) (deck_inv_comp P) (deck_inv_comp_deck_inv P)
    (isGaloisAction_deck_inv P hP) B S φ₀ v₀
    z he hs (inverseDeck_free P hP (z ≫ i).left)
  let x := points y
  have hxy : (z ≫ i).left = x.1 := congrArg Over.Hom.left hz
  have hfix : (z ≫ i).left ≫ P.V.hom = ((z ≫ i).left ≫ c₂') ≫ Fj := by
    rw [hxy]
    exact x.2.2
  have hx : lambdaTrace K (localOperator φ v (z ≫ i).left hfix) =
      lambdaTrace K (localOperator φ v x.1 x.2.2) :=
    local_trace_congr K φ v hfix x.2.2 hxy
  refine Eq.trans ?_ (congrArg (fun t => padicAlgClUnitEndRingHom ℓ (point Ω) (A.embedding t)) hx)
  let τ := (torsorUpperStarToUpperShriek ℓ f (deck_inv_comp P) (deck_inv_comp_deck_inv P)
    (isGaloisAction_deck_inv P hP)).app 𝒦
  let r := restrictedTwist (X := XΩ) (Y := YΩ) (Z := ZΩ) f d F i
    (B.realization.pullbackCoefficient F φ₀) (B.realization.pullbackMap d f v₀) τ
  have hr : c.restrictSupport W = r :=
    package_restrictSupport_eq_restrictedTwist (ℓ := ℓ) (M := 𝒦) s P hP hc₂' hFjΩ
      (B.realization.pullbackCoefficient F φ₀) (B.realization.pullbackMap d f v₀) W
  have ht' := trace_at_eq (c.restrictSupport W) r z z hc he hs hr HEq.rfl
  exact ht'.trans ht

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
