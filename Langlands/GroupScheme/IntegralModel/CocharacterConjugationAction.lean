import Langlands.GroupScheme.IntegralModel.SchemeMorphismExtension
import Langlands.GroupScheme.IntegralModel.SmoothIntersection
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof
import Langlands.GroupScheme.Dynamic.BaseChange
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.GroupScheme.Dynamic.ActionAffineRepresentability
import Langlands.GroupScheme.Dynamic.ContractingClosedSubgroupFibres
import Langlands.GroupScheme.ImageGenerationDominant
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.ParabolicQuotientProperReduction
import Langlands.GroupScheme.IntegralModelReduction

/-! # Integral extension of a cocharacter conjugation action

Let `R` be a Henselian discrete valuation ring with separably closed residue field and fraction
field `K`, `M` a smooth integral model of an affine group `G` over `K`, and `χ : 𝔾_{m,K} ⟶ G` a
cocharacter such that conjugation by `χ(t)`, for `t ∈ R^×`, preserves the integral points of
`M`. Then the conjugation action `(t, g) ↦ χ(t) g χ(t)⁻¹` of `𝔾_{m,K}` on `G` extends to an
action of `𝔾_{m,R}` on `M` by group automorphisms, although `χ` itself need not extend to a
cocharacter of `M`.

For a closed subgroup `U` of `G` contracted by `χ`, the schematic closure of `U` in `M` then lies
in the identity-limit subgroup of the extended action. Its fibre at every field point of
`Spec R`, in particular its special fibre, is therefore unipotent. This is the special-fibre
part of the unipotence assertion of Kaletha–Prasad, Theorem 8.5.2, in a form independent of
root data.

The comparison between `T'`-points of `G`, for a scheme `T'` over `K`, and points of `M` over
`T'` regarded as a scheme over `R` is `IntegralModel.genericPointsEquiv`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.IntegralModel.SchematicClosureConstruction

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}

section GenericPoints

variable (M : IntegralModel R K G)

@[reassoc]
theorem genericIso_inv_hom_hom :
    M.genericIso.inv.hom.hom ≫ M.genericIso.hom.hom.hom = 𝟙 _ := by
  rw [← Grp.comp_hom_hom, Iso.inv_hom_id]
  rfl

@[reassoc]
theorem genericIso_hom_inv_hom :
    M.genericIso.hom.hom.hom ≫ M.genericIso.inv.hom.hom = 𝟙 _ := by
  rw [← Grp.comp_hom_hom, Iso.hom_inv_id]
  rfl

/-- **Generic points of an integral model.** For a scheme `T'` over `K`, the `T'`-points of the
generic group `G` correspond to the points of the model `M` over `T'`, regarded as a scheme over
`R`: compose with the identification of `G` with the generic fibre of `M`, then use the
adjunction between restriction and base change of scalars. -/
def genericPointsEquiv (T' : Over (Spec (CommRingCat.of K))) :
    (T' ⟶ G.X) ≃* ((Over.map (Spec.algebraMap R K)).obj T' ⟶ M.group.X) :=
  MulEquiv.trans
    { toFun := fun x => x ≫ M.genericIso.inv.hom.hom
      invFun := fun y => y ≫ M.genericIso.hom.hom.hom
      left_inv := fun x => by
        change (x ≫ M.genericIso.inv.hom.hom) ≫ M.genericIso.hom.hom.hom = x
        rw [Category.assoc, genericIso_inv_hom_hom, Category.comp_id]
      right_inv := fun y => by
        change (y ≫ M.genericIso.hom.hom.hom) ≫ M.genericIso.inv.hom.hom = y
        rw [Category.assoc, genericIso_hom_inv_hom, Category.comp_id]
      map_mul' := fun x y => MonObj.mul_comp x y _ }
    (GroupScheme.baseChangePointsEquiv (Spec.algebraMap R K) M.group T')

theorem genericPointsEquiv_apply {T' : Over (Spec (CommRingCat.of K))} (x : T' ⟶ G.X) :
    M.genericPointsEquiv T' x =
      ((Over.mapPullbackAdj (Spec.algebraMap R K)).homEquiv T' M.group.X).symm
        (x ≫ M.genericIso.inv.hom.hom) :=
  rfl

/-- The comparison of points is natural in the test scheme over `K`. -/
theorem genericPointsEquiv_naturality {T T' : Over (Spec (CommRingCat.of K))} (a : T ⟶ T')
    (x : T' ⟶ G.X) :
    M.genericPointsEquiv T (a ≫ x) =
      (Over.map (Spec.algebraMap R K)).map a ≫ M.genericPointsEquiv T' x := by
  change GroupScheme.baseChangePointsEquiv _ M.group T ((a ≫ x) ≫ _) = _
  rw [Category.assoc]
  exact GroupScheme.baseChangePointsEquiv_naturality _ M.group a _

/-- A morphism of the underlying schemes of two models, extending a morphism `f` of the
generic groups, acts on generic points through `f`. -/
theorem genericPointsEquiv_comp_schemeHom (N : IntegralModel R K H) {f : G.X ⟶ H.X}
    {φ : M.group.X ⟶ N.group.X}
    (hφ : (Over.pullback (Spec.algebraMap R K)).map φ =
      M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom)
    {T' : Over (Spec (CommRingCat.of K))} (x : T' ⟶ G.X) :
    M.genericPointsEquiv T' x ≫ φ = N.genericPointsEquiv T' (x ≫ f) := by
  rw [genericPointsEquiv_apply, genericPointsEquiv_apply,
    ← Adjunction.homEquiv_naturality_right_symm, Category.assoc, hφ,
    genericIso_inv_hom_hom_assoc, Category.assoc]

/-- A morphism of models acts on generic points through its generic homomorphism. -/
theorem genericPointsEquiv_comp_hom {N : IntegralModel R K H} {f : G ⟶ H} (φ : M.Hom N f)
    {T' : Over (Spec (CommRingCat.of K))} (x : T' ⟶ G.X) :
    M.genericPointsEquiv T' x ≫ φ.hom.hom.hom = N.genericPointsEquiv T' (x ≫ f.hom.hom) := by
  apply genericPointsEquiv_comp_schemeHom
  have h := (Iso.eq_comp_inv _).mpr φ.generic_comm
  have h' := congrArg (fun f => f.hom.hom) h
  simp only [Grp.comp_hom_hom, Category.assoc] at h'
  exact h'

/-- Generic points of a product model are pairs of generic points. -/
theorem genericPointsEquiv_product_lift (N : IntegralModel R K H)
    {T' : Over (Spec (CommRingCat.of K))} (x : T' ⟶ G.X) (y : T' ⟶ H.X) :
    (M.product N).genericPointsEquiv T' (lift x y) =
      lift (M.genericPointsEquiv T' x) (N.genericPointsEquiv T' y) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    exact (genericPointsEquiv_comp_hom (M.product N) (M.productFst N) (lift x y)).trans
      (congrArg _ (lift_fst x y))
  · rw [lift_snd]
    exact (genericPointsEquiv_comp_hom (M.product N) (M.productSnd N) (lift x y)).trans
      (congrArg _ (lift_snd x y))

end GenericPoints

omit [IsDomain R] in
/-- Two morphisms from a flat scheme over `R` to a separated one agree as soon as they agree on
all points defined over schemes over `K`. -/
theorem hom_ext_of_genericPoints {Y Z : Over (Spec (CommRingCat.of R))} [Flat Y.hom]
    [IsSeparated Z.hom] {α β : Y ⟶ Z}
    (h : ∀ (T' : Over (Spec (CommRingCat.of K)))
      (x : (Over.map (Spec.algebraMap R K)).obj T' ⟶ Y), x ≫ α = x ≫ β) : α = β := by
  let b := Spec.algebraMap R K
  let ε : (Over.map b).obj ((Over.pullback b).obj Y) ⟶ Y :=
    ((Over.mapPullbackAdj b).homEquiv _ _).symm (𝟙 _)
  have hε : ε.left = pullback.fst Y.hom b := by
    change (𝟙 ((Over.pullback b).obj Y) : _ ⟶ _).left ≫ pullback.fst Y.hom b = _
    rw [Over.id_left, Category.id_comp]
  have : IsSchemeTheoreticallyDominant ε.left := by
    rw [hε]
    infer_instance
  apply Over.OverMorphism.ext
  exact ext_of_isSchemeTheoreticallyDominant Z.hom ((Over.w α).trans (Over.w β).symm) ε.left
    (by rw [← Over.comp_left, ← Over.comp_left, h])

section Action

variable [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)]
  (M : IntegralModel R K G) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)

local instance gmIsAffineHom (S : Scheme.{u}) : IsAffineHom (Gm S).X.hom := isAffineHom_gm S

/-- The conjugation morphism `(t, g) ↦ χ(t) g χ(t)⁻¹` of a cocharacter. -/
private def conjugation : (Gm (Spec (CommRingCat.of K))).X ⊗ G.X ⟶ G.X :=
  (fst _ _ ≫ χ.hom.hom) * snd _ _ * (fst _ _ ≫ χ.hom.hom)⁻¹

private theorem lift_conjugation {T : Over (Spec (CommRingCat.of K))}
    (t : T ⟶ (Gm (Spec (CommRingCat.of K))).X) (g : T ⟶ G.X) :
    lift t g ≫ conjugation χ = (t ≫ χ.hom.hom) * g * (t ≫ χ.hom.hom)⁻¹ := by
  simp only [conjugation, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd]

private theorem exists_conjugation_extension (hM : M.IsSmooth)
    (hχ : ∀ t ∈ (multiplicative R K).integralPoints, ∀ g ∈ M.integralPoints,
      rationalPoints.map χ t * g * (rationalPoints.map χ t)⁻¹ ∈ M.integralPoints) :
    ∃ φ : (Gm (Spec (CommRingCat.of R))).X ⊗ M.group.X ⟶ M.group.X,
      ∀ (T' : Over (Spec (CommRingCat.of K))) (t : T' ⟶ (Gm (Spec (CommRingCat.of K))).X)
        (g : T' ⟶ G.X),
        lift ((multiplicative R K).genericPointsEquiv T' t) (M.genericPointsEquiv T' g) ≫ φ =
          M.genericPointsEquiv T' ((t ≫ χ.hom.hom) * g * (t ≫ χ.hom.hom)⁻¹) := by
  have hP : ((multiplicative R K).product M).IsSmooth :=
    product_isSmooth _ _ (multiplicative_isSmooth R K) hM
  obtain ⟨φ, hφ⟩ := exists_schemeHom_of_integralPoints ((multiplicative R K).product M) M hP
    (conjugation χ) (by
      intro g hg
      rw [product_integralPoints] at hg
      have h := hχ _ hg.1 _ hg.2
      have he : (g ≫ conjugation χ : rationalPoints G) =
          rationalPoints.map χ (rationalPoints.map (fst _ G) g) *
            rationalPoints.map (snd _ G) g *
              (rationalPoints.map χ (rationalPoints.map (fst _ G) g))⁻¹ := by
        simp only [conjugation, MonObj.comp_mul, GrpObj.comp_inv, rationalPoints.map_apply,
          Category.assoc]
        rfl
      rw [he]
      exact h)
  refine ⟨φ, fun T' t g => ?_⟩
  rw [← genericPointsEquiv_product_lift, genericPointsEquiv_comp_schemeHom _ M hφ,
    lift_conjugation]

/-- **Integral extension of a cocharacter conjugation action.** Let `M` be a smooth integral
model of `G` and `χ : 𝔾_{m,K} ⟶ G` a cocharacter such that conjugation by `χ(t)`, for every
integral point `t ∈ R^×` of `𝔾_m`, preserves the integral points of `M`. Then there is an action
of `𝔾_{m,R}` on `M` by group automorphisms which on generic points is conjugation by `χ`. -/
theorem exists_cocharacterConjugationAction (hM : M.IsSmooth)
    (hχ : ∀ t ∈ (multiplicative R K).integralPoints, ∀ g ∈ M.integralPoints,
      rationalPoints.map χ t * g * (rationalPoints.map χ t)⁻¹ ∈ M.integralPoints) :
    ∃ a : AutomorphicAction (Gm (Spec (CommRingCat.of R))).toGrp M.group,
      ∀ (T' : Over (Spec (CommRingCat.of K))) (t : T' ⟶ (Gm (Spec (CommRingCat.of K))).X)
        (g : T' ⟶ G.X),
        a.act ((multiplicative R K).genericPointsEquiv T' t) (M.genericPointsEquiv T' g) =
          M.genericPointsEquiv T' ((t ≫ χ.hom.hom) * g * (t ≫ χ.hom.hom)⁻¹) := by
  obtain ⟨φ, hφ⟩ := exists_conjugation_extension M χ hM hχ
  have hF : Flat (Gm (Spec (CommRingCat.of R))).toGrp.X.hom := (multiplicative R K).flat
  have hF2 : Flat ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ M.group.X).hom :=
    prop_tensor_hom (@Flat) _ _ inferInstance inferInstance
  have hF3 : Flat ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ M.group.X)).hom :=
    prop_tensor_hom (@Flat) _ _ inferInstance hF2
  have hF3' : Flat ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ (M.group.X ⊗ M.group.X)).hom :=
    prop_tensor_hom (@Flat) _ _ inferInstance
      (prop_tensor_hom (@Flat) _ _ inferInstance inferInstance)
  let E := M.genericPointsEquiv
  let Em := (multiplicative R K).genericPointsEquiv
  have hEm1 : ∀ T' : Over (Spec (CommRingCat.of K)),
      (1 : _ ⟶ (Gm (Spec (CommRingCat.of R))).toGrp.X) = Em T' 1 := fun T' => (map_one _).symm
  have hEmMul : ∀ (T' : Over (Spec (CommRingCat.of K))) (t₁ t₂ : T' ⟶ _),
      (Em T' t₁ * Em T' t₂ : _ ⟶ (Gm (Spec (CommRingCat.of R))).toGrp.X) = Em T' (t₁ * t₂) :=
    fun T' t₁ t₂ => (map_mul _ _ _).symm
  have h1 : lift (1 : M.group.X ⟶ (Gm (Spec (CommRingCat.of R))).toGrp.X) (𝟙 M.group.X) ≫ φ = 𝟙 _ := by
    apply hom_ext_of_genericPoints (K := K)
    intro T' x
    obtain ⟨g, rfl⟩ := (E T').surjective x
    rw [comp_lift_assoc, MonObj.comp_one, Category.comp_id, hEm1 T', hφ, MonObj.one_comp, one_mul, inv_one, mul_one]
  have h2 : lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ M.group.X) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) ≫ φ =
      lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ M.group.X))
        (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ φ) ≫ φ := by
    apply hom_ext_of_genericPoints (K := K)
    intro T' x
    obtain ⟨t₁, ht₁⟩ := (Em T').surjective (x ≫ fst _ _)
    obtain ⟨t₂, ht₂⟩ := (Em T').surjective (x ≫ snd _ _ ≫ fst _ _)
    obtain ⟨g, hg⟩ := (E T').surjective (x ≫ snd _ _ ≫ snd _ _)
    have hl : x ≫ lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ M.group.X) * (snd _ _ ≫ fst _ _))
        (snd _ _ ≫ snd _ _) ≫ φ =
        E T' (((t₁ * t₂) ≫ χ.hom.hom) * g * ((t₁ * t₂) ≫ χ.hom.hom)⁻¹) := by
      rw [comp_lift_assoc, MonObj.comp_mul, ← ht₁, ← ht₂, ← hg, hEmMul, hφ]
    have hr : x ≫ lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X ((Gm (Spec (CommRingCat.of R))).toGrp.X ⊗ M.group.X))
        (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ φ) ≫ φ =
        E T' ((t₁ ≫ χ.hom.hom) * ((t₂ ≫ χ.hom.hom) * g * (t₂ ≫ χ.hom.hom)⁻¹) *
          (t₁ ≫ χ.hom.hom)⁻¹) := by
      rw [comp_lift_assoc, comp_lift_assoc, ← ht₁, ← ht₂, ← hg, hφ, hφ]
    rw [hl, hr, MonObj.mul_comp]
    congr 1
    group
  have h3 : lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X (M.group.X ⊗ M.group.X)) ((snd _ _ ≫ fst _ _) * (snd _ _ ≫ snd _ _)) ≫
      φ = (lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X (M.group.X ⊗ M.group.X)) (snd _ _ ≫ fst _ _) ≫ φ) *
        (lift (fst (Gm (Spec (CommRingCat.of R))).toGrp.X (M.group.X ⊗ M.group.X)) (snd _ _ ≫ snd _ _) ≫ φ) := by
    apply hom_ext_of_genericPoints (K := K)
    intro T' x
    obtain ⟨t, ht⟩ := (Em T').surjective (x ≫ fst _ _)
    obtain ⟨g₁, hg₁⟩ := (E T').surjective (x ≫ snd _ _ ≫ fst _ _)
    obtain ⟨g₂, hg₂⟩ := (E T').surjective (x ≫ snd _ _ ≫ snd _ _)
    rw [comp_lift_assoc, MonObj.comp_mul, ← ht, ← hg₁, ← hg₂, ← map_mul, hφ, MonObj.comp_mul,
      comp_lift_assoc, comp_lift_assoc, ← ht, ← hg₁, ← hg₂, hφ, hφ, ← map_mul]
    congr 1
    group
  refine ⟨{ hom := φ, one_left := ?_, mul_left := ?_, mul_right := ?_ }, hφ⟩
  · intro T g
    have h := congrArg (fun k => g ≫ k) h1
    simpa only [comp_lift_assoc, MonObj.comp_one, Category.comp_id] using h
  · intro T h h' g
    have h := congrArg (fun k => lift h (lift h' g) ≫ k) h2
    simpa only [comp_lift_assoc, comp_lift, MonObj.comp_mul, lift_fst, lift_snd_assoc,
      lift_fst_assoc, lift_snd] using h
  · intro T h g g'
    have h := congrArg (fun k => lift h (lift g g') ≫ k) h3
    simpa only [comp_lift_assoc, comp_lift, MonObj.comp_mul, lift_fst, lift_snd_assoc,
      lift_fst_assoc, lift_snd] using h

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- Generic points contracted by `χ` give points of `M` contracted by an action extending
conjugation by `χ`. -/
theorem genericPointsEquiv_mem_unipotent
    (a : AutomorphicAction (Gm (Spec (CommRingCat.of R))).toGrp M.group)
    (ha : ∀ (T' : Over (Spec (CommRingCat.of K))) (t : T' ⟶ (Gm (Spec (CommRingCat.of K))).X)
      (g : T' ⟶ G.X),
      a.act ((multiplicative R K).genericPointsEquiv T' t) (M.genericPointsEquiv T' g) =
        M.genericPointsEquiv T' ((t ≫ χ.hom.hom) * g * (t ≫ χ.hom.hom)⁻¹))
    {T' : Over (Spec (CommRingCat.of K))} {g : T' ⟶ G.X}
    (hg : g ∈ (Dynamic.unipotent χ).carrier T') :
    M.genericPointsEquiv T' g ∈ a.unipotent.carrier ((Over.map (Spec.algebraMap R K)).obj T') := by
  obtain ⟨e, he, he0⟩ := hg
  let b := Spec.algebraMap R K
  have hs : (Gm.mapTensorIso b T').hom ≫ snd _ (Gm (Spec (CommRingCat.of R))).X =
      (multiplicative R K).genericPointsEquiv _ (snd T' (Gm (Spec (CommRingCat.of K))).X) :=
    Gm.mapTensorIso_hom_snd b T'
  have horbit : (Gm.mapTensorIso b T').hom ≫ a.orbit (M.genericPointsEquiv T' g) =
      M.genericPointsEquiv _ (Dynamic.orbit χ g) := by
    rw [AutomorphicAction.orbit, AutomorphicAction.naturality, hs, Gm.mapTensorIso,
      Dynamic.mapTensorIso_hom_fst_assoc, ← genericPointsEquiv_naturality, ha]
    rfl
  have he' : T' ◁ AffineLine.unitInclusion _ ≫ e = Dynamic.orbit χ g := he
  refine ⟨(AffineLine.mapTensorIso b T').inv ≫ M.genericPointsEquiv _ e, ?_, ?_⟩
  · change _ ◁ AffineLine.unitInclusion _ ≫ _ = a.orbit _
    rw [← cancel_epi (Gm.mapTensorIso b T').hom, horbit,
      ← Dynamic.mapTensorIso_unitInclusion_assoc, Iso.hom_inv_id_assoc,
      ← genericPointsEquiv_naturality, he']
  · rw [Dynamic.evalZero, ← Dynamic.mapTensorIso_zeroSection_assoc b T', Iso.hom_inv_id_assoc,
      ← genericPointsEquiv_naturality]
    change M.genericPointsEquiv T' (Dynamic.evalZero e) = 1
    rw [he0, map_one]

omit [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- The schematic closure in `M` of a closed subgroup contracted by `χ` factors through the
identity-limit subgroup of an action extending conjugation by `χ`. -/
theorem exists_closureModelHom_factor_unipotentHom
    (a : AutomorphicAction (Gm (Spec (CommRingCat.of R))).toGrp M.group)
    (ha : ∀ (T' : Over (Spec (CommRingCat.of K))) (t : T' ⟶ (Gm (Spec (CommRingCat.of K))).X)
      (g : T' ⟶ G.X),
      a.act ((multiplicative R K).genericPointsEquiv T' t) (M.genericPointsEquiv T' g) =
        M.genericPointsEquiv T' ((t ≫ χ.hom.hom) * g * (t ≫ χ.hom.hom)⁻¹))
    {U : GroupScheme (Spec (CommRingCat.of K))} (jU : U ⟶ G) [IsClosedImmersion jU.hom.hom.left]
    (hU : SubgroupFunctor.range jU ≤ Dynamic.unipotent χ) :
    ∃ w : (closureModel M jU).group.X ⟶ (AutomorphicAction.Affine.unipotentScheme a).X,
      w ≫ (AutomorphicAction.Affine.unipotentHom a).hom.hom =
        (closureModelHom M jU).hom.hom.hom := by
  let b := Spec.algebraMap R K
  let C := closureModel M jU
  let c := closureModelHom M jU
  let u := AutomorphicAction.Affine.unipotentHom a
  have hu := AutomorphicAction.Affine.isRepresentedBy_unipotentHom a
  have : IsClosedImmersion u.hom.hom.left :=
    AutomorphicAction.Affine.isClosedSubgroup_unipotentHom a
  let pP : (Over.map b).obj ((Over.pullback b).obj C.group.X) ⟶ C.group.X :=
    ((Over.mapPullbackAdj b).homEquiv _ _).symm (𝟙 _)
  have : IsSchemeTheoreticallyDominant pP.left := by
    change IsSchemeTheoreticallyDominant
      ((𝟙 ((Over.pullback b).obj C.group.X) : _ ⟶ _).left ≫ pullback.fst C.group.X.hom b)
    rw [Over.id_left, Category.id_comp]
    infer_instance
  let y : C.genericFibre.X ⟶ G.X := C.genericIso.hom.hom.hom ≫ jU.hom.hom
  have hy : y ∈ (Dynamic.unipotent χ).carrier C.genericFibre.X := hU _ ⟨_, rfl⟩
  have hEy := genericPointsEquiv_mem_unipotent M χ a ha hy
  rw [← hu.2, SubgroupFunctor.mem_range] at hEy
  obtain ⟨h, hh⟩ := hEy
  have hpP : pP ≫ c.hom.hom.hom = M.genericPointsEquiv _ y := by
    have hp : pP = C.genericPointsEquiv _ C.genericIso.hom.hom.hom := by
      rw [genericPointsEquiv_apply, genericIso_hom_inv_hom]
      rfl
    rw [hp, genericPointsEquiv_comp_hom]
  exact exists_over_factor_of_schematic_precomp u.hom.hom pP c.hom.hom.hom h (hpP.trans hh.symm)

/-- **Unipotent fibres of a contracted closure.** Let `R` be a Henselian discrete valuation ring
with separably closed residue field and fraction field `K`, `M` a smooth integral model of `G`,
and `χ : 𝔾_{m,K} ⟶ G` a cocharacter such that conjugation by `χ(t)`, for every integral point
`t ∈ R^×` of `𝔾_m`, preserves the integral points of `M`. Let `jU : U ⟶ G` be a closed immersion
whose points are contracted by `χ`, i.e. lie in `U_G(χ)`. Then every fibre of the schematic
closure of `U` in `M` over a field point of `Spec R` is unipotent. -/
theorem isUnipotent_baseChange_closureModel (hM : M.IsSmooth)
    (hχ : ∀ t ∈ (multiplicative R K).integralPoints, ∀ g ∈ M.integralPoints,
      rationalPoints.map χ t * g * (rationalPoints.map χ t)⁻¹ ∈ M.integralPoints)
    {U : GroupScheme (Spec (CommRingCat.of K))} (jU : U ⟶ G) [IsClosedImmersion jU.hom.hom.left]
    (hU : SubgroupFunctor.range jU ≤ Dynamic.unipotent χ)
    (k : Type u) [Field k] (y : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    IsUnipotent ((GroupScheme.baseChange y).obj (closureModel M jU).group) := by
  obtain ⟨a, ha⟩ := exists_cocharacterConjugationAction M χ hM hχ
  obtain ⟨w, hw⟩ := exists_closureModelHom_factor_unipotentHom M χ a ha jU hU
  have : Smooth a.semidirectProduct.X.hom :=
    prop_tensor_hom (@Smooth) M.group.X (Gm (Spec (CommRingCat.of R))).toGrp.X hM
      (multiplicative_isSmooth R K)
  have : IsAffineHom a.semidirectProduct.X.hom :=
    prop_tensor_hom (@IsAffineHom) M.group.X (Gm (Spec (CommRingCat.of R))).toGrp.X
      inferInstance inferInstance
  have : IsAffine a.semidirectProduct.X.left := isAffine_of_isAffineHom a.semidirectProduct.X.hom
  have hc : IsClosedSubgroup (closureModelHom M jU).hom :=
    (closureModelHom_isSchematicClosure M jU).1
  refine Dynamic.isUnipotent_baseChange_of_range_le_unipotent a.semidirectInr
    ((closureModelHom M jU).hom ≫ a.semidirectInl) (hc.comp a.isClosedSubgroup_semidirectInl)
    ?_ k y
  have hD := Dynamic.Affine.isRepresentedBy_unipotentHom a.semidirectInr
  intro T x hx
  obtain ⟨z, rfl⟩ := hx
  rw [← hD.2, SubgroupFunctor.mem_range]
  refine ⟨z ≫ w, ?_⟩
  rw [← AutomorphicAction.Affine.unipotentHom_comp_semidirectInl]
  change (z ≫ w) ≫ (AutomorphicAction.Affine.unipotentHom a).hom.hom ≫
      a.semidirectInl.hom.hom = z ≫ (closureModelHom M jU).hom.hom.hom ≫ a.semidirectInl.hom.hom
  rw [Category.assoc, reassoc_of% hw]

/-- In particular, the special fibre of the schematic closure is unipotent. -/
theorem isUnipotent_specialFibre_closureModel (hM : M.IsSmooth)
    (hχ : ∀ t ∈ (multiplicative R K).integralPoints, ∀ g ∈ M.integralPoints,
      rationalPoints.map χ t * g * (rationalPoints.map χ t)⁻¹ ∈ M.integralPoints)
    {U : GroupScheme (Spec (CommRingCat.of K))} (jU : U ⟶ G) [IsClosedImmersion jU.hom.hom.left]
    (hU : SubgroupFunctor.range jU ≤ Dynamic.unipotent χ) :
    IsUnipotent ((GroupScheme.baseChange (residueBaseMap R)).obj (closureModel M jU).group) :=
  isUnipotent_baseChange_closureModel M χ hM hχ jU hU _ (residueBaseMap R)

end Action

end Langlands.GroupScheme.IntegralModel
