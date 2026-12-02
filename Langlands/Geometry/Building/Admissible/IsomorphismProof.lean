import Langlands.Geometry.Building.Admissible.IsomorphismStatement
import Langlands.Geometry.Building.ValuationBuildingSameGroupComparison
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.RealTorusAction
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-!
# Admissible maps for isomorphisms: proof (KP Lemma 14.0.5)

This module proves `AdmissibleIsomorphismStatement` (`admissibleIsomorphism`). Let
`f : G ⟶ H` be an isomorphism of connected reductive groups over a nonarchimedean local field,
with building data `B` of `G` and `B'` of `H`.

* Existence (`ValuationBuildingData.isAdmissibleMap_transport`,
  `ValuationBuildingData.isAdmissibleEnlargedMap_transport`): by the conjugacy of maximal split
  tori there are `h ∈ H(F)` and `σ : S ≅ S'` with `f(s) = h⁻¹ σ(s) h`, and by KP
  Proposition 6.2.6 the apartment class of `B` transported along `σ` and `f` followed by
  conjugation by `h` is that of `B'` (`ValuationBuildingData.exists_transfer_of_isIso`). The
  transported map, followed by the action of `h⁻¹`, is an `f`-admissible map `Φ`, and its product
  with `f_*` is an `f`-admissible map of enlarged buildings.
* Uniqueness (`ValuationBuildingData.eq_transport_of_isAdmissibleMap`,
  `ValuationBuildingData.exists_eq_centralTranslate_of_isAdmissibleEnlargedMap`): an admissible
  map read in a chart at the base apartment differs from `Φ` by a translation of the apartment
  fixed by every normalizer point of `S'` (`KPApartmentData.Transfer.eq_e`); such a translation is
  zero because the reflections of the relative roots negate the roots
  (`eq_zero_of_forall_translationAction_eq`). The central coordinate of an admissible map of
  enlarged buildings is `f_*` up to a constant.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel

namespace Langlands.Geometry.Building

/-! ### Fixed translations of the relative Weyl group -/

section WeylFixed

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]

/-- A translation of the apartment fixed by the linear action of every normalizer point is
zero: each root reflection representative negates its root. -/
theorem eq_zero_of_forall_translationAction_eq (R : RelativeRootReflectionData i)
    {c : TranslationSpace i} (hc : ∀ n : normalizerPoints i, translationAction i n c = c) :
    c = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H v =>
    rw [Submodule.Quotient.mk_eq_zero, mem_rootAnnihilator]
    intro a ha
    let α : relativeRoots i := ⟨a, ha⟩
    have h₁ := congrArg (rootForm i α) (hc (R.representative α)⁻¹)
    rw [translationAction_mk, rootForm_mk, rootForm_mk, eval_normalizer_smul, inv_inv,
      R.action, R.pair_self] at h₁
    have h₂ : eval T (a - (2 : ℤ) • a) v = -eval T a v := by
      rw [eval_eq_pair, eval_eq_pair, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub,
        map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply]
      simp only [zsmul_eq_mul, Int.cast_ofNat]
      ring
    change eval T (a - (2 : ℤ) • a) v = eval T a v at h₁
    rw [h₂] at h₁
    linarith

end WeylFixed

/-! ### Charts at the base apartment -/

namespace ValuationBuildingData

section Chart

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {B' : ValuationBuildingData H} {f : G ⟶ H}

/-- For an isomorphism `f`, the torus map `φ : S → S'` of a chart at the base apartment is an
isomorphism, since `f(S)` is a maximal split torus of `H`. -/
theorem IsChartTorusMap.isIso_groupHom [IsIso f] {h₁ : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : IsChartTorusMap B B' f 1 h₁ φ) : IsIso (CommGroupScheme.groupHom φ) := by
  apply (B.isMaximalSplitTorus.comp_iso (asIso f)).2 B'.S (B'.i ≫ (H.innerIso h₁).hom)
    ((IsSplitSubtorus.comp_iso_iff B'.i (H.innerIso h₁)).2 B'.isMaximalSplitTorus.1)
  rw [IsChartTorusMap, innerIso_one_hom, Category.id_comp] at hφ
  exact hφ.symm

/-- Let `σ : S ≅ S'` with `f(s) = h⁻¹ σ(s) h`, and let `φ` be the torus map of a chart at the
base apartment with `f(s) = h₁ φ(s) h₁⁻¹`. Then `h h₁` normalizes `S'`, and its linear action
carries the map `V(S) → V(S')` induced by `φ` to the one induced by `σ`. -/
theorem IsChartTorusMap.exists_normalizer [IsIso f] {h : rationalPoints H} {σ : B.S ≅ B'.S}
    (hσ : B.i ≫ f ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ B'.i)
    {h₁ : rationalPoints H} {φ : B.S ⟶ B'.S} (hφ : IsChartTorusMap B B' f 1 h₁ φ) :
    ∃ hm : h * h₁ ∈ normalizerPoints B'.i, ∀ v : V B.S,
      (⟨h * h₁, hm⟩ : normalizerPoints B'.i) • cocharacterMapReal φ v =
        cocharacterRealCongr σ v := by
  have := hφ.isIso_groupHom
  let φI : B.S ≅ B'.S :=
    { hom := φ
      inv := Additive.ofMul (inv (CommGroupScheme.groupHom φ))
      hom_inv_id := congrArg Additive.ofMul (IsIso.hom_inv_id (CommGroupScheme.groupHom φ))
      inv_hom_id := congrArg Additive.ofMul (IsIso.inv_hom_id (CommGroupScheme.groupHom φ)) }
  have hφ' : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h₁).hom := by
    rw [IsChartTorusMap, innerIso_one_hom, Category.id_comp] at hφ
    exact hφ
  have hcomp : CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h₁).hom ≫ (H.innerIso h).hom =
      CommGroupScheme.groupHom σ.hom ≫ B'.i := by
    rw [← hσ, reassoc_of% hφ']
  have hN : IsNormalizingPoint B'.i (h * h₁) (φI.symm ≪≫ σ) := by
    rw [IsNormalizingPoint, innerIso_mul_hom]
    change _ = inv (CommGroupScheme.groupHom φ) ≫ CommGroupScheme.groupHom σ.hom ≫ B'.i
    rw [IsIso.eq_inv_comp, hcomp]
  have hm : h * h₁ ∈ normalizerPoints B'.i := ⟨_, hN⟩
  have hAut : normalizingAut B'.i ⟨h * h₁, hm⟩ = φI.symm ≪≫ σ :=
    (isNormalizingPoint_normalizingAut B'.i ⟨h * h₁, hm⟩).unique B'.i hN
  refine ⟨hm, fun v => ?_⟩
  induction v using TensorProduct.inductionOn with
  | tmul r ν =>
    rw [normalizer_smul_def, cocharacterMapReal_tmul, normalizerAction_tmul, hAut,
      cocharacterRealCongr_tmul]
    congr 1
    change ν ≫ φI.hom ≫ φI.inv ≫ σ.hom = ν ≫ σ.hom
    rw [φI.hom_inv_id_assoc]
  | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy]

/-- The central components of the translations of enlarged apartments are compatible with a
chart torus map: rational characters are invariant under inner automorphisms. -/
theorem IsChartTorusMap.enlargedTranslation_snd {g : rationalPoints G} {h : rationalPoints H}
    {φ : B.S ⟶ B'.S} (hφ : IsChartTorusMap B B' f g h φ) (v : V B.S) :
    (B'.enlargedTranslation (cocharacterMapReal φ v)).2 =
      centralFactorMap f (B.enlargedTranslation v).2 := by
  apply (CentralFactor.dualEquiv H).injective
  refine AddMonoidHom.ext fun χ => ?_
  rw [B'.enlargedTranslation_snd, centralFactorMap_apply, B.enlargedTranslation_snd,
    eval_cocharacterMapReal]
  have hχ : φ ≫ BruhatTits.Cartan.characterRestriction B'.i χ =
      BruhatTits.Cartan.characterRestriction B.i (characterRestrict f χ) := by
    change Additive.ofMul (CommGroupScheme.groupHom φ ≫ B'.i ≫ χ.toMul) =
      Additive.ofMul (B.i ≫ f ≫ χ.toMul)
    have hf := DominantMultiple.innerIso_hom_comp_character g (characterRestrict f χ)
    rw [characterRestrict_apply] at hf
    rw [← DominantMultiple.innerIso_hom_comp_character h χ, ← reassoc_of% hφ, hf,
      DominantMultiple.innerIso_hom_comp_character h χ]
  rw [hχ]

/-- Every vector of `V(A_G)` is the central component of the translation by a vector of
`V(S)^Φ`. -/
theorem exists_enlargedTranslation_snd_eq (B : ValuationBuildingData G) (c : CentralFactor G) :
    ∃ v ∈ rootAnnihilator B.i, (B.enlargedTranslation v).2 = c := by
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G B.isConnectedReductive).1
  obtain ⟨fA, hfA, -, -, hrange, -⟩ :=
    (relativeSplitCentralDirections F G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus).2.2.2.2.2.2 A a ha
  obtain ⟨hinj, hfin⟩ :=
    Langlands.GroupScheme.characterRestriction F G B.isConnectedReductive A a ha
  obtain ⟨w, hw⟩ := (BruhatTits.Cartan.restrictionEvaluation_bijective ha.1.1.1 a hinj).2
    (CentralFactor.dualEquiv G c)
  refine ⟨cocharacterMapReal fA w, ?_, ?_⟩
  · rw [rootAnnihilator, ← hrange]
    exact LinearMap.mem_range_self _ w
  · apply (CentralFactor.dualEquiv G).injective
    rw [← hw]
    refine AddMonoidHom.ext fun χ => ?_
    rw [enlargedTranslation_snd, eval_cocharacterMapReal]
    have hχ : fA ≫ BruhatTits.Cartan.characterRestriction B.i χ =
        BruhatTits.Cartan.characterRestriction a χ := by
      change Additive.ofMul (CommGroupScheme.groupHom fA ≫ B.i ≫ χ.toMul) =
        Additive.ofMul (a ≫ χ.toMul)
      rw [← hfA, Category.assoc]
    rw [hχ]
    rfl

end Chart

end ValuationBuildingData

/-! ### Rigidity of transfers -/

namespace KPApartmentData.Transfer

variable {k : Type u} [Field k] {ω : kˣ → ℝ}
  {S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of k))}
  {G₁ G₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G₁.X.hom] [IsAffineHom G₂.X.hom]
  {i₁ : S₁.toGrp ⟶ G₁} {i₂ : S₂.toGrp ⟶ G₂} [Mono i₁.hom.hom.left] [Mono i₂.hom.hom.left]
  {D₁ : KPApartmentData i₁ ω} {D₂ : KPApartmentData i₂ ω}
  {θ : rationalPoints G₁ →* rationalPoints G₂}

/-- Let `t` be a transfer along a surjective `θ`. A map of apartments with the same linear
part as `t.e`, intertwining the normalizer actions through `θ`, is `t.e`: it differs from
`t.e` by a translation fixed by all normalizer points of the target, which is zero. -/
theorem eq_e (t : Transfer D₁ D₂ θ) (hθ : Function.Surjective θ)
    (R : RelativeRootReflectionData i₂) (b : D₁.Apartment → D₂.Apartment)
    (hb₁ : ∀ (u : TranslationSpace i₁) (x : D₁.Apartment), b (u +ᵥ x) = t.e.linear u +ᵥ b x)
    (hb₂ : ∀ (n : normalizerPoints i₁) (x : D₁.Apartment),
      b (n • x) = (⟨θ n, t.map_mem_normalizerPoints n⟩ : normalizerPoints i₂) • b x) :
    b = t.e := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty D₁.Apartment)
  set c := b x₀ -ᵥ t.e x₀ with hc
  have hbe : ∀ y, b y = c +ᵥ t.e y := by
    intro y
    have h1 := hb₁ (y -ᵥ x₀) x₀
    rw [vsub_vadd] at h1
    have he : t.e.linear (y -ᵥ x₀) = t.e y -ᵥ t.e x₀ := t.e.toAffineMap.linear_apply_vsub y x₀
    rw [h1, he, eq_vadd_iff_vsub_eq, vadd_vsub_assoc, add_comm, vsub_add_vsub_cancel]
  have hfix : ∀ n' : normalizerPoints i₂, translationAction i₂ n' c = c := by
    intro n'
    obtain ⟨g, hg⟩ := hθ n'
    have hgN : g ∈ normalizerPoints i₁ := t.mem_normalizerPoints_of_map g (hg ▸ n'.2)
    have h2 : b ((⟨g, hgN⟩ : normalizerPoints i₁) • x₀) = n' • b x₀ := by
      rw [hb₂]
      exact congrArg (· • b x₀) (Subtype.ext hg)
    have h3 : t.e ((⟨g, hgN⟩ : normalizerPoints i₁) • x₀) = n' • t.e x₀ := by
      rw [t.e_smul]
      exact congrArg (· • t.e x₀) (Subtype.ext hg)
    rw [hbe, hbe, h3, smul_vadd] at h2
    exact (vadd_right_cancel _ h2).symm
  have hc0 : c = 0 := eq_zero_of_forall_translationAction_eq R hfix
  funext y
  rw [hbe, hc0, zero_vadd]

end KPApartmentData.Transfer

/-! ### The admissible map given by transport -/

namespace KPApartmentData.Transfer

variable {k : Type u} [Field k] {ω : kˣ → ℝ}
  {S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of k))}
  {G₁ G₂ : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G₁.X.hom] [IsAffineHom G₂.X.hom]
  {i₁ : S₁.toGrp ⟶ G₁} {i₂ : S₂.toGrp ⟶ G₂} [Mono i₁.hom.hom.left] [Mono i₂.hom.hom.left]

/-- Replacing the target class of a transfer by an equal one keeps the linear part. -/
theorem congrRight_e_linear {D₁ : KPApartmentData i₁ ω} {D₂ D₂' : KPApartmentData i₂ ω}
    {θ : rationalPoints G₁ →* rationalPoints G₂} (t : Transfer D₁ D₂ θ) (hD : D₂ = D₂')
    (u : TranslationSpace i₁) : (t.congrRight hD).e.linear u = t.e.linear u := by
  subst hD
  rfl

end KPApartmentData.Transfer

/-- The map of real cocharacter spaces induced by an isomorphism of tori is its transport. -/
theorem cocharacterMapReal_hom {k : Type u} [Field k]
    {S S' : CommGroupScheme (Spec (CommRingCat.of k))} (σ : S ≅ S') (v : V S) :
    cocharacterMapReal σ.hom v = cocharacterRealCongr σ v := by
  induction v using TensorProduct.inductionOn with
  | tmul r ν => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

namespace ValuationBuildingData

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {B' : ValuationBuildingData H} {f : G ⟶ H}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [IsAffineHom H.X.hom] in
/-- `f` followed by conjugation by `h` acts on rational points by `g ↦ h f(g) h⁻¹`. -/
theorem map_comp_innerIso_apply (h : rationalPoints H) (g : rationalPoints G) :
    rationalPoints.map (f ≫ (H.innerIso h).hom) g = h * rationalPoints.map f g * h⁻¹ := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply]
  change (g ≫ f.hom.hom) ≫ (H.innerIso h).hom.hom.hom = _
  rw [comp_innerIso_hom, constantPoint_self]

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The map `V(A_G) → V(A_H)` induced by `f` is `f`-equivariant. -/
theorem centralFactorMap_smul (f : G ⟶ H) (g : rationalPoints G) (c : CentralFactor G) :
    centralFactorMap f (g • c) = rationalPoints.map f g • centralFactorMap f c := by
  apply (CentralFactor.dualEquiv H).injective
  refine AddMonoidHom.ext fun χ => ?_
  rw [centralFactorMap_apply, CentralFactor.smul_apply, CentralFactor.smul_apply,
    centralFactorMap_apply, rationalCharacterValuation_characterRestrict]

/-- For an isomorphism `f`, there are `h ∈ H(F)` and `σ : S ≅ S'` with `f(s) = h⁻¹ σ(s) h`, and
a transfer of the apartment class of `B` to that of `B'` along `g ↦ h f(g) h⁻¹` whose linear part
is induced by `σ`. -/
theorem exists_transfer_of_isIso (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    (f : G ⟶ H) [IsIso f] :
    ∃ (h : rationalPoints H) (σ : B.S ≅ B'.S)
      (_ : B.i ≫ f ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ B'.i)
      (t : B.apartment.Transfer B'.apartment (rationalPoints.map (f ≫ (H.innerIso h).hom))),
      ∀ v : V B.S, t.e.linear (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (cocharacterRealCongr σ v) := by
  obtain ⟨h, e, he⟩ := (maximalSplitTorusConjugacy F H B'.isConnectedReductive).1
    B.S B'.S (B.i ≫ f) B'.i (B.isMaximalSplitTorus.comp_iso (asIso f)) B'.isMaximalSplitTorus
  let σ : B.S ≅ B'.S :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let f' : G ≅ H := asIso f ≪≫ H.innerIso h
  have hσ : B.i ≫ f'.hom = CommGroupScheme.groupHom σ.hom ≫ B'.i := by
    change B.i ≫ f ≫ (H.innerIso h).hom = _
    rw [← Category.assoc]
    exact he
  have hEq : B.apartment.transport σ f' hσ = B'.apartment :=
    omegaCompatibleApartmentUniqueness F H B'.isConnectedReductive B'.S B'.i
      B'.isMaximalSplitTorus B'.centralizer _ _
      (B.isOmegaCompatible.transport_basedIso B.centralizer B'.centralizer σ f' hσ)
      B'.isOmegaCompatible
  refine ⟨h, σ, hσ, (KPApartmentData.Transfer.ofTransport σ f' hσ B.apartment).congrRight hEq,
    fun v => ?_⟩
  rw [KPApartmentData.Transfer.congrRight_e_linear]
  rfl

/-- With `σ` as in `exists_transfer_of_isIso`, `f` maps `g S g⁻¹` into `(f(g) h⁻¹) S' (f(g) h⁻¹)⁻¹`
through `σ`. -/
theorem isChartTorusMap_transport {h : rationalPoints H} {σ : B.S ≅ B'.S}
    (hσ : B.i ≫ f ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ B'.i)
    (g : rationalPoints G) :
    IsChartTorusMap B B' f g (rationalPoints.map f g * h⁻¹) σ.hom := by
  rw [IsChartTorusMap, innerIso_hom_comp f g, innerIso_mul_hom, ← reassoc_of% hσ,
    ← Category.assoc (H.innerIso h).hom, ← innerIso_mul_hom, inv_mul_cancel, innerIso_one_hom,
    Category.id_comp]
  rfl

variable {h : rationalPoints H}
  (t : B.apartment.Transfer B'.apartment (rationalPoints.map (f ≫ (H.innerIso h).hom)))

/-- The chart identity of the transported map `y ↦ h⁻¹ · t(y)` on `g · A(S)`. -/
theorem transport_translatedApartmentMap (g : rationalPoints G) (x : B.Apartment) :
    h⁻¹ • t.reducedBuildingEquiv (B.translatedApartmentMap g x) =
      B'.translatedApartmentMap (rationalPoints.map f g * h⁻¹) (t.e x) := by
  rw [TransferIso.translatedApartmentMap, translatedApartmentMap, translatedApartmentMap,
    map_comp_innerIso_apply, ← mul_smul]
  congr 1
  group

/-- The transported map `y ↦ h⁻¹ · t(y)` is `f`-admissible. -/
theorem isAdmissibleMap_transport {σ : B.S ≅ B'.S}
    (hσ : B.i ≫ f ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ B'.i)
    (ht : ∀ v : V B.S, t.e.linear (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (cocharacterRealCongr σ v)) :
    IsAdmissibleMap B B' f (fun y => h⁻¹ • t.reducedBuildingEquiv y) where
  map_smul g y := by
    change h⁻¹ • t.reducedBuildingEquiv (g • y) =
      rationalPoints.map f g • h⁻¹ • t.reducedBuildingEquiv y
    rw [t.reducedBuildingEquiv_smul, map_comp_innerIso_apply, ← mul_smul, ← mul_smul]
    congr 1
    group
  apartment g := by
    refine ⟨rationalPoints.map f g * h⁻¹, σ.hom, isChartTorusMap_transport hσ g, t.e,
      transport_translatedApartmentMap t g, fun v x => ?_⟩
    rw [AffineEquiv.map_vadd, ht, cocharacterMapReal_hom]

/-- The product of the transported map with `f_*` is an `f`-admissible map of enlarged
buildings. -/
theorem isAdmissibleEnlargedMap_transport {σ : B.S ≅ B'.S}
    (hσ : B.i ≫ f ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ B'.i)
    (ht : ∀ v : V B.S, t.e.linear (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (cocharacterRealCongr σ v)) :
    IsAdmissibleEnlargedMap B B' f
      (fun z => (h⁻¹ • t.reducedBuildingEquiv z.1, centralFactorMap f z.2)) where
  map_smul g z :=
    Prod.ext ((isAdmissibleMap_transport t hσ ht).map_smul g z.1) (centralFactorMap_smul f g z.2)
  apartment g := by
    refine ⟨rationalPoints.map f g * h⁻¹, σ.hom, isChartTorusMap_transport hσ g,
      fun x => (t.e x.1, h • centralFactorMap f x.2), fun x => Prod.ext ?_ ?_,
      fun v x => Prod.ext ?_ ?_⟩
    · exact transport_translatedApartmentMap t g x.1
    · change centralFactorMap f (g • x.2) =
        (rationalPoints.map f g * h⁻¹) • h • centralFactorMap f x.2
      rw [centralFactorMap_smul, smul_smul, inv_mul_cancel_right]
    · change t.e (Submodule.Quotient.mk v +ᵥ x.1) =
        Submodule.Quotient.mk (cocharacterMapReal σ.hom v) +ᵥ t.e x.1
      rw [AffineEquiv.map_vadd, ht, cocharacterMapReal_hom]
    · change h • centralFactorMap f ((B.enlargedTranslation v).2 + x.2) =
        (B'.enlargedTranslation (cocharacterMapReal σ.hom v)).2 + h • centralFactorMap f x.2
      rw [(isChartTorusMap_transport hσ 1).enlargedTranslation_snd, map_add,
        CentralFactor.smul_eq, CentralFactor.smul_eq, add_sub_assoc]

end Transport

/-! ### Uniqueness -/

section Uniqueness

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {B' : ValuationBuildingData H} {f : G ⟶ H}

omit [IsAffineHom H.X.hom] in
/-- Two `f`-equivariant maps on the reduced building that agree on the base apartment are
equal, since the building is the union of the translates of the base apartment. -/
theorem eq_of_map_smul_of_apartmentMap {X : Type*} [MulAction (rationalPoints H) X]
    {Φ Ψ : B.ReducedBuilding → X} (hΦ : ∀ g y, Φ (g • y) = rationalPoints.map f g • Φ y)
    (hΨ : ∀ g y, Ψ (g • y) = rationalPoints.map f g • Ψ y)
    (heq : ∀ x, Φ (B.apartmentMap x) = Ψ (B.apartmentMap x)) : Φ = Ψ := by
  funext y
  obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap y
  rw [hΦ, hΨ, heq]

omit [IsAffineHom H.X.hom] in
/-- Two `f`-equivariant maps on the enlarged building that agree on the enlarged base apartment
are equal. -/
theorem eq_of_map_smul_of_enlargedApartmentMap {X : Type*} [MulAction (rationalPoints H) X]
    {Φ Ψ : B.EnlargedBuilding → X} (hΦ : ∀ g y, Φ (g • y) = rationalPoints.map f g • Φ y)
    (hΨ : ∀ g y, Ψ (g • y) = rationalPoints.map f g • Ψ y)
    (heq : ∀ x c, Φ (B.apartmentMap x, c) = Ψ (B.apartmentMap x, c)) : Φ = Ψ := by
  funext z
  obtain ⟨g, x, hx⟩ := B.exists_smul_apartmentMap z.1
  have hz : z = g • (B.apartmentMap x, g⁻¹ • z.2) :=
    Prod.ext hx.symm (smul_inv_smul g z.2).symm
  rw [hz, hΦ, hΨ, heq]

variable [IsIso f] {h : rationalPoints H}
  (t : B.apartment.Transfer B'.apartment (rationalPoints.map (f ≫ (H.innerIso h).hom)))
  {σ : B.S ≅ B'.S}
  (hσ : B.i ≫ f ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ B'.i)
  (ht : ∀ v : V B.S, t.e.linear (Submodule.Quotient.mk v) =
    Submodule.Quotient.mk (cocharacterRealCongr σ v))
include hσ ht

/-- The torus map `φ` of a chart at the base apartment maps `V(S)^Φ` into `V(S')^Φ'`. -/
theorem IsChartTorusMap.mk_cocharacterMapReal_eq_zero {h₁ : rationalPoints H}
    {φ : B.S ⟶ B'.S} (hφ : IsChartTorusMap B B' f 1 h₁ φ) {v : V B.S}
    (hv : v ∈ rootAnnihilator B.i) :
    (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) = 0 := by
  obtain ⟨hm, hmv⟩ := hφ.exists_normalizer hσ
  apply (translationAction B'.i ⟨h * h₁, hm⟩).injective
  rw [translationAction_mk, hmv, map_zero, ← ht, (Submodule.Quotient.mk_eq_zero _).2 hv,
    map_zero]

/-- Rigidity of the transported map. Let `φ` be the torus map of a chart `h₁ · A(S')` at the
base apartment, and let `a : A(S) → A(S')` be equivariant for the map `V(S) → V(S')` induced by
`φ` and, read in the chart `h₁ · A(S')`, intertwine the normalizer action through `f`. Then
`h₁ · a(x) = h⁻¹ · t(x)` in `B(H)`: the map `x ↦ (h h₁) · a(x)` has the linear part of `t` and
intertwines the normalizer actions, so it is `t`. -/
theorem translatedApartmentMap_eq_of_chart
    (hθ : Function.Surjective (rationalPoints.map (f ≫ (H.innerIso h).hom)))
    (R : RelativeRootReflectionData B'.i) {h₁ : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : IsChartTorusMap B B' f 1 h₁ φ) (a : B.Apartment → B'.Apartment)
    (ha₁ : ∀ (v : V B.S) (x : B.Apartment),
      a ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x) =
        (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ a x)
    (ha₂ : ∀ (n : normalizerPoints B.i) (x : B.Apartment),
      B'.translatedApartmentMap h₁ (a (n • x)) =
        rationalPoints.map f n • B'.translatedApartmentMap h₁ (a x))
    (x : B.Apartment) :
    B'.translatedApartmentMap h₁ (a x) = h⁻¹ • B'.apartmentMap (t.e x) := by
  obtain ⟨hm, hmv⟩ := hφ.exists_normalizer hσ
  let m : normalizerPoints B'.i := ⟨h * h₁, hm⟩
  have hinj :=
    B'.apartment.apartmentMap_injective B'.isConnectedReductive B'.isMaximalSplitTorus
  have hb : (fun y => m • a y) = t.e := by
    refine KPApartmentData.Transfer.eq_e t hθ R _ (fun u y => ?_) (fun n y => ?_)
    · induction u using Submodule.Quotient.induction_on with
      | H v =>
        change m • a (Submodule.Quotient.mk v +ᵥ y) = _ +ᵥ m • a y
        rw [ha₁, KPApartmentData.smul_vadd, translationAction_mk, hmv, ht]
    · apply hinj
      change B'.apartmentMap (m • a (n • y)) = B'.apartmentMap (_ • m • a y)
      rw [← B'.normalizer_smul_apartmentMap, ← B'.normalizer_smul_apartmentMap,
        ← B'.normalizer_smul_apartmentMap]
      have h2 := ha₂ n y
      simp only [translatedApartmentMap] at h2
      change (h * h₁) • B'.apartmentMap (a (n • y)) =
        rationalPoints.map (f ≫ (H.innerIso h).hom) n • (h * h₁) • B'.apartmentMap (a y)
      rw [mul_smul, h2, map_comp_innerIso_apply, smul_smul, smul_smul, smul_smul]
      congr 1
      group
  rw [translatedApartmentMap, ← congrFun hb x, ← B'.normalizer_smul_apartmentMap]
  change _ = h⁻¹ • (h * h₁) • _
  rw [smul_smul, inv_mul_cancel_left]

/-- Every `f`-admissible map of reduced buildings is the transported map. -/
theorem eq_transport_of_isAdmissibleMap
    (hθ : Function.Surjective (rationalPoints.map (f ≫ (H.innerIso h).hom)))
    (R : RelativeRootReflectionData B'.i) {Ψ : B.ReducedBuilding → B'.ReducedBuilding}
    (hΨ : IsAdmissibleMap B B' f Ψ) : Ψ = fun y => h⁻¹ • t.reducedBuildingEquiv y := by
  obtain ⟨h₁, φ, hφ, a, ha, ha₁⟩ := hΨ.apartment 1
  have hΨa : ∀ x, Ψ (B.apartmentMap x) = B'.translatedApartmentMap h₁ (a x) := fun x => by
    rw [← ha, translatedApartmentMap_one]
  refine eq_of_map_smul_of_apartmentMap hΨ.map_smul
    (isAdmissibleMap_transport t hσ ht).map_smul fun x => ?_
  rw [hΨa, t.reducedBuildingEquiv_apartmentMap]
  refine translatedApartmentMap_eq_of_chart t hσ ht hθ R hφ a ha₁ (fun n y => ?_) x
  rw [← hΨa, ← hΨa, ← B.normalizer_smul_apartmentMap, hΨ.map_smul]

/-- Every `f`-admissible map of enlarged buildings is a central translate of the product of
the transported map with `f_*`. -/
theorem exists_eq_centralTranslate_of_isAdmissibleEnlargedMap
    (hθ : Function.Surjective (rationalPoints.map (f ≫ (H.innerIso h).hom)))
    (R : RelativeRootReflectionData B'.i) {Φ' : B.EnlargedBuilding → B'.EnlargedBuilding}
    (hΦ' : IsAdmissibleEnlargedMap B B' f Φ') :
    ∃ w : CentralFactor H, ∀ z : B.EnlargedBuilding,
      Φ' z = B'.centralTranslate w (h⁻¹ • t.reducedBuildingEquiv z.1, centralFactorMap f z.2) := by
  obtain ⟨h₁, φ, hφ, a, ha, ha₁⟩ := hΦ'.apartment 1
  have ha' : ∀ y, Φ' (B.enlargedApartmentMap y) = h₁ • B'.enlargedApartmentMap (a y) :=
    fun y => by
      have := ha y
      rwa [enlargedTranslatedApartmentMap, one_smul] at this
  -- the apartment coordinate of `a (x, c)` does not depend on `c`
  have hindep : ∀ (x : B.Apartment) (c c' : CentralFactor G), (a (x, c')).1 = (a (x, c)).1 := by
    intro x c c'
    obtain ⟨v, hv, hvc⟩ := exists_enlargedTranslation_snd_eq B (c' - c)
    have hxc : B.enlargedTranslation v +ᵥ (x, c) = (x, c') := by
      refine Prod.ext ?_ ?_
      · change (Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x = x
        rw [(Submodule.Quotient.mk_eq_zero _).2 hv, zero_vadd]
      · change (B.enlargedTranslation v).2 + c = c'
        rw [hvc, sub_add_cancel]
    rw [← hxc, ha₁]
    change (B'.enlargedTranslation (cocharacterMapReal φ v)).1 +ᵥ (a (x, c)).1 = _
    rw [enlargedTranslation_fst, hφ.mk_cocharacterMapReal_eq_zero t hσ ht hv, zero_vadd]
  have hred : ∀ x, B'.translatedApartmentMap h₁ (a (x, 0)).1 =
      h⁻¹ • B'.apartmentMap (t.e x) := by
    refine translatedApartmentMap_eq_of_chart t hσ ht hθ R hφ (fun x => (a (x, 0)).1)
      (fun v x => ?_) (fun n x => ?_)
    · obtain ⟨v', hv', hv'c⟩ :=
        exists_enlargedTranslation_snd_eq B (-(B.enlargedTranslation v).2)
      have hxc : B.enlargedTranslation (v + v') +ᵥ (x, (0 : CentralFactor G)) =
          ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x, (0 : CentralFactor G)) := by
        refine Prod.ext ?_ ?_
        · change (Submodule.Quotient.mk (v + v') : TranslationSpace B.i) +ᵥ x = _
          rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 hv', add_zero]
        · change (B.enlargedTranslation (v + v')).2 + 0 = 0
          rw [map_add, Prod.snd_add, hv'c, add_neg_cancel, add_zero]
      change (a (_, (0 : CentralFactor G))).1 = _ +ᵥ (a (x, 0)).1
      rw [← hxc, ha₁]
      change (B'.enlargedTranslation (cocharacterMapReal φ (v + v'))).1 +ᵥ (a (x, 0)).1 = _
      rw [enlargedTranslation_fst, map_add, Submodule.Quotient.mk_add,
        hφ.mk_cocharacterMapReal_eq_zero t hσ ht hv', add_zero]
    · have h1 := congrArg Prod.fst (hΦ'.map_smul n (B.enlargedApartmentMap (x, 0)))
      rw [B.normalizer_smul_enlargedApartmentMap, ha', ha'] at h1
      change h₁ • B'.apartmentMap (a (n • x, 0)).1 =
        rationalPoints.map f n • h₁ • B'.apartmentMap (a (x, 0)).1
      rw [hindep (n • x) ((n : rationalPoints G) • (0 : CentralFactor G)) 0]
      exact h1
  -- the central coordinate of `a (x, c)` is `f_* c` up to a constant
  obtain ⟨x₀⟩ := (inferInstance : Nonempty B.Apartment)
  have hγ : ∀ x c, (a (x, c)).2 = centralFactorMap f c + (a (x₀, 0)).2 := by
    intro x c
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (rootAnnihilator B.i) (x -ᵥ x₀)
    obtain ⟨v, hv, hvc⟩ :=
      exists_enlargedTranslation_snd_eq B (c - (B.enlargedTranslation u).2)
    have hxc : B.enlargedTranslation (u + v) +ᵥ (x₀, (0 : CentralFactor G)) = (x, c) := by
      refine Prod.ext ?_ ?_
      · change (Submodule.Quotient.mk (u + v) : TranslationSpace B.i) +ᵥ x₀ = x
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 hv, add_zero, hu,
          vsub_vadd]
      · change (B.enlargedTranslation (u + v)).2 + 0 = c
        rw [map_add, Prod.snd_add, hvc, add_zero, add_sub_cancel]
    rw [← hxc, ha₁]
    change (B'.enlargedTranslation (cocharacterMapReal φ (u + v))).2 + (a (x₀, 0)).2 = _
    rw [hφ.enlargedTranslation_snd, map_add, Prod.snd_add, hvc, add_sub_cancel]
  refine ⟨h₁ • (a (x₀, 0)).2, congrFun (eq_of_map_smul_of_enlargedApartmentMap
    (Ψ := fun z => B'.centralTranslate (h₁ • (a (x₀, 0)).2)
      (h⁻¹ • t.reducedBuildingEquiv z.1, centralFactorMap f z.2))
    hΦ'.map_smul (fun g y => ?_) (fun x c => ?_))⟩
  · change B'.centralTranslate _ (h⁻¹ • t.reducedBuildingEquiv (g • y).1,
        centralFactorMap f (g • y).2) = rationalPoints.map f g • B'.centralTranslate _
        (h⁻¹ • t.reducedBuildingEquiv y.1, centralFactorMap f y.2)
    rw [(isAdmissibleEnlargedMap_transport t hσ ht).map_smul, B'.centralTranslate_smul]
  · have hx := ha' (x, c)
    change Φ' (B.apartmentMap x, c) = h₁ • B'.enlargedApartmentMap (a (x, c)) at hx
    rw [hx]
    refine Prod.ext ?_ ?_
    · change h₁ • B'.apartmentMap (a (x, c)).1 =
        h⁻¹ • t.reducedBuildingEquiv (B.apartmentMap x)
      rw [hindep x 0 c, t.reducedBuildingEquiv_apartmentMap]
      exact hred x
    · change h₁ • (a (x, c)).2 = centralFactorMap f c + h₁ • (a (x₀, 0)).2
      rw [hγ, CentralFactor.smul_eq, CentralFactor.smul_eq, add_sub_assoc]

end Uniqueness

end ValuationBuildingData

/-! ### KP Lemma 14.0.5 -/

open ValuationBuildingData in
/-- **KP Lemma 14.0.5.** For an isomorphism `f : G ⟶ H` there is a unique `f`-admissible map
`Φ : B(G) → B(H)`; it is bijective, `(x, c) ↦ (Φ x, f_* c)` is `f`-admissible on enlarged
buildings, and every `f`-admissible map of enlarged buildings is a central translate of it. -/
theorem admissibleIsomorphism : AdmissibleIsomorphismStatement.{u} := by
  intro 𝔅 _ F _ _ _ _ G H _ _ hG hH f hf B B'
  obtain ⟨h, σ, hσ, t, ht⟩ := exists_transfer_of_isIso B B' f
  have hθ : Function.Surjective (rationalPoints.map (f ≫ (H.innerIso h).hom)) :=
    (rationalPoints.mapEquiv (asIso f ≪≫ H.innerIso h)).surjective
  have R : RelativeRootReflectionData B'.i := (𝔅.datum F H hH).rootDatum
  refine ⟨fun y => h⁻¹ • t.reducedBuildingEquiv y, isAdmissibleMap_transport t hσ ht,
    fun Ψ hΨ => eq_transport_of_isAdmissibleMap t hσ ht hθ R hΨ, ?_,
    isAdmissibleEnlargedMap_transport t hσ ht,
    fun Φ' hΦ' => exists_eq_centralTranslate_of_isAdmissibleEnlargedMap t hσ ht hθ R hΦ'⟩
  exact (MulAction.bijective h⁻¹).comp t.reducedBuildingEquiv.bijective

end Langlands.Geometry.Building
