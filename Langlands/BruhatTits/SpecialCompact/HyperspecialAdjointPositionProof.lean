import Langlands.BruhatTits.SpecialCompact.HyperspecialAdjointPositionStatement
import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanReduction
import Langlands.BruhatTits.IntegralModels.Transport.Model
import Langlands.BruhatTits.SpecialCompact.AvailableCompactCore
import Langlands.GroupScheme.Rational.RelativeWeylGroupRestrictProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.AutomorphicActionBasePointHom
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof

/-! # Aligning integral split tori at a common special vertex -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.SpecialCompact
open IntegralModels Cartan

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Position

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

section Building

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom]

private abbrev specialModel (D : KPBuildingDatum G) (x : D.base.Apartment)
    (g : rationalPoints G) :=
  (D.models.model (BuildingModelIndex.ofApartment g {x}
    (Set.singleton_nonempty x) (isBoundedSubset_singleton D x))).full

/-- Two reductive models with the same integral points receive maps over the generic
identity from the full model of one special point. -/
private theorem common (hG : IsConnectedReductive G)
    (M N : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (hN : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj N.group))
    (h : M.integralPoints = N.integralPoints) :
    ∃ D : KPBuildingDatum G, D.SatisfiesGroupAxioms ∧
      ∃ (x : D.base.Apartment) (g : rationalPoints G),
        AffineRootSystem.IsSpecialPoint D.base.affineRoots x ∧
        N.integralPoints = D.base.compactStabilizer (g • D.base.apartmentMap x) ∧
        Nonempty ((specialModel D x g).Hom M (𝟙 G)) ∧
        Nonempty ((specialModel D x g).Hom N (𝟙 G)) := by
  obtain ⟨D₀, hD₀⟩ := groupAxiomsExistence F G hG
  obtain ⟨D, hD, hUR, -⟩ := unramifiedDescentOfGroupAxioms
    ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, G, inferInstance, hG⟩ D₀ hD₀
  obtain ⟨_, _, _, _, _, _, _, _, _, e, hinj, heq, hrange, _, E, hModels⟩ := hUR
  obtain ⟨x, g, hx, hK, hφ⟩ := exists_special_modelHom_of_descent hG M hM D hD
    _ _ e hinj heq hrange E hModels
  obtain ⟨y, g', _, hK', hψ⟩ := exists_special_modelHom_of_descent hG N hN D hD
    _ _ e hinj heq hrange E hModels
  have hp : g' • D.base.apartmentMap y = g • D.base.apartmentMap x :=
    D.base.eq_of_compactStabilizer_fixed_of_special_translate
      hD.affineRootSystem.apartmentAxioms D.base.hasOppositeFactorPairs
      hD.affineRootSystem.compatibleApartmentFacets.injective hx
      (D.realization.hasCommonApartmentWith_of_isBuilding hD.building.isBuilding _) g
      (fun a ha => (D.base.mem_compactStabilizer.mp (by rwa [← hK', ← h, hK])).2)
  have hi : BuildingModelIndex.ofApartment g' {y} (Set.singleton_nonempty y)
      (isBoundedSubset_singleton D y) = BuildingModelIndex.ofApartment g {x}
        (Set.singleton_nonempty x) (isBoundedSubset_singleton D x) := by
    apply Subtype.ext
    change (fun z => g' • D.base.apartmentMap z) '' {y} =
      (fun z => g • D.base.apartmentMap z) '' {x}
    rw [Set.image_singleton, Set.image_singleton, hp]
  rw [hi] at hψ
  exact ⟨D, hD, x, g, hx, h.symm.trans hK, hφ, hψ⟩

/-- Conjugate the apartment torus at the translated point to the specified torus of
the model by an integral point. -/
private theorem align (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    (x : D.base.Apartment) (g : rationalPoints G)
    (φ : (specialModel D x g).Hom M (𝟙 G))
    {S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))}
    {j : S.toGrp ⟶ M.group}
    (hS : IsSplitTorus S.toGrp) (hj : IsClosedSubgroup j)
    (hmax : IsMaximalSplitTorus (M.genericTorusMap S j)) :
    ∃ k ∈ M.integralPoints,
    ∃ b : D.base.S.toGrp ≅ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S.toGrp,
      D.base.i ≫ (G.innerIso (k * g)).hom = b.hom ≫ M.genericTorusMap S j := by
  let Ω := BuildingModelIndex.ofApartment g {x} (Set.singleton_nonempty x)
    (isBoundedSubset_singleton D x)
  let τ := D.models.torus Ω g {x} rfl
  have hτ : τ.SatisfiesTorusClause := hD.bruhatTitsGroupSchemes.torus_clause Ω g {x} rfl
  let j₀ := τ.inclusion ≫ (D.models.model Ω).inclusion.hom ≫ φ.hom
  have hgen : M.genericTorusMap τ.torus j₀ = τ.genericIso.hom ≫ D.base.i ≫ (G.innerIso g).hom := by
    have h₁ := (D.models.model Ω).inclusion.generic_comm
    have h₂ := φ.generic_comm
    simp only [Category.comp_id] at h₁ h₂
    change (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j₀ ≫ M.genericIso.hom = _
    dsimp only [j₀]
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      h₂, h₁, τ.generic_comm]
  have h₀ : IsMaximalSplitTorus (M.genericTorusMap τ.torus j₀) := by
    rw [hgen]
    exact IsMaximalSplitTorus.iso_comp
      (T' := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj τ.torus)
      τ.genericIso (D.base.isMaximalSplitTorus.comp_iso (G.innerIso g))
  let : HenselianLocalRing ↥𝒪[F] := henselianLocalRing_integer
  let : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group).X.left :=
    hM.connectedSpace
  let C := M.henselianSplitTorusConjugator (k := 𝓀[F]) (M.isSmooth_of_reductive_localField hG hM)
    IsLocalRing.residue_surjective hG hτ.1.1 hS
    (IntegralModel.isClosedSubgroup_of_split_generic M τ.torus hτ.1.1 j₀ h₀.1.2) hj h₀ hmax
  let b := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).mapIso
    (CommGroupScheme.groupIso C.torusIso)
  refine ⟨C.genericPoint M, C.genericPoint_mem_integralPoints M, τ.genericIso.symm ≪≫ b, ?_⟩
  have he : M.genericTorusMap τ.torus j₀ ≫ (G.innerIso (C.genericPoint M)).hom =
      b.hom ≫ M.genericTorusMap S j := C.generic_comm M
  rw [hgen, Category.assoc, Category.assoc, ← innerIso_mul_hom] at he
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he, Iso.inv_hom_id_assoc]

end Building

variable {A S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {Gad : GroupScheme (Spec (CommRingCat.of F))} {p : G ⟶ Gad}

/-- Conjugate two maximal split tori containing `A` inside its centralizer. -/
private theorem conjugate (hG : IsConnectedReductive G)
    {i : A.toGrp ⟶ G} (hi : IsSplitSubtorus i)
    {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    (hs : IsMaximalSplitTorus s) (ht : IsMaximalSplitTorus t)
    {a : A.toGrp ⟶ S.toGrp} {b : A.toGrp ⟶ T.toGrp}
    (ha : a ≫ s = i) (hb : b ≫ t = i) :
    ∃ l ∈ centralizerPoints i, ∃ e : T.toGrp ≅ S.toGrp,
      t ≫ (G.innerIso l).hom = e.hom ≫ s := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨L, j, hj, -, hrep⟩ := torusCentralizer_hasSmoothClosedRepresentative i hi hG.smooth
  have hL := splitTorusCentralizerReductive F G hG A i hi.1 L j hrep
  have hs' := range_le_torusCentralizer_of_factor i s a ha
  have ht' := range_le_torusCentralizer_of_factor i t b hb
  let s' := hrep.factorHom s hs'
  let t' := hrep.factorHom t ht'
  have es : s' ≫ j = s := hrep.factorHom_comp s hs'
  have et : t' ≫ j = t := hrep.factorHom_comp t ht'
  obtain ⟨l, e, he⟩ := (maximalSplitTorusConjugacy F L hL).1 T S t' s'
    (IsMaximalSplitTorus.of_comp hj (by rw [et]; exact ht))
    (IsMaximalSplitTorus.of_comp hj (by rw [es]; exact hs))
  refine ⟨l ≫ j.hom.hom, ?_, e, ?_⟩
  · rw [mem_centralizerPoints, ← mem_torusCentralizer_base_iff, ← hrep.2]
    exact ⟨l, rfl⟩
  · rw [← et, Category.assoc, ← innerIso_hom_comp, ← Category.assoc, he, Category.assoc, es]

open CategoryTheory.Limits

/-- Realize the action of an adjoint point on a maximal split torus by a rational
normalizer point. The adjoint point itself is lifted only over a flat cover. -/
private theorem rational (hp : IsAdjointQuotient p)
    {s : S.toGrp ⟶ G} (hs : IsMaximalSplitTorus s)
    (y : rationalPoints Gad) (e : S.toGrp ≅ S.toGrp)
    (he : s ≫ (hp.innerAction.basePointIso y).hom = e.hom ≫ s) :
    ∃ n : normalizerPoints s, s ≫ (G.innerIso n.val).hom =
      s ≫ (hp.innerAction.basePointIso y).hom := by
  let := hp.flat
  let := hp.surjective
  let z := Gad.constantPoint y S.X
  let U : Over (Spec (CommRingCat.of F)) :=
    Over.mk (pullback.fst z.left p.hom.hom.left ≫ S.X.hom)
  let q : U ⟶ S.X := Over.homMk (pullback.fst z.left p.hom.hom.left) rfl
  let g : U ⟶ G.X := Over.homMk (pullback.snd z.left p.hom.hom.left) (by
    rw [← Over.w p.hom.hom, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w z]
    rfl)
  have hq : q ≫ z = g ≫ p.hom.hom := Over.OverMorphism.ext pullback.condition
  have : Flat q.left := by change Flat (pullback.fst _ _); infer_instance
  have : Surjective q.left := by change Surjective (pullback.fst _ _); infer_instance
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  have : Epi q := Over.epi_of_epi_left q
  have hg (V : Over (Spec (CommRingCat.of F))) (a : V ⟶ U) (t : V ⟶ S.X) :
      (a ≫ g) * (t ≫ s.hom.hom) * (a ≫ g)⁻¹ = (t ≫ e.hom.hom.hom) ≫ s.hom.hom := by
    have hy : (a ≫ g) ≫ p.hom.hom = Gad.constantPoint y V := by
      rw [Category.assoc, ← hq, ← Category.assoc]
      exact Gad.constantPoint_naturality y (a ≫ q)
    rw [← hp.innerAction_act_lift, hy, ← AutomorphicAction.comp_basePointIso_hom,
      Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, Category.assoc]
  have hn : g ∈ (torusNormalizer s).carrier U := by
    rw [mem_torusNormalizer]
    intro V a t
    refine ⟨⟨_, hg V a t⟩, t ≫ e.inv.hom.hom, ?_⟩
    have h := hg V a (t ≫ e.inv.hom.hom)
    rw [Category.assoc t _ e.hom.hom.hom, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] at h
    rw [← h]
    group
  let σ : S ≅ S :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  obtain ⟨n, h⟩ := RelativeWeylSurjective.exists_inv_mul_mem_torusCentralizer
    genericMinimalParabolic minimalParabolicConjugacy minimalParabolicSplitTorusConjugacy
    genericCentralizer (fun P j hj => parabolicSelfNormalizer F G hp.isConnectedReductive P j hj)
    hp.isConnectedReductive s hs hn σ hg
  refine ⟨n, Grp.hom_ext _ _ ((cancel_epi q).mp ?_)⟩
  have hc := (h U (𝟙 U) q).eq
  rw [Category.id_comp] at hc
  rw [he, Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    ← Category.assoc, ← hg U (𝟙 U) q, Category.id_comp]
  calc
    _ = G.constantPoint n.val U * ((G.constantPoint n.val U)⁻¹ * g * (q ≫ s.hom.hom)) *
          g⁻¹ := by rw [hc]; group
    _ = _ := by group

/-- At a special point the same torus action has a compact representative. -/
private theorem compact [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffineHom G.X.hom] (hp : IsAdjointQuotient p)
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    {x : D.base.Apartment} (hx : AffineRootSystem.IsSpecialPoint D.base.affineRoots x)
    (y : rationalPoints Gad) (e : D.base.S.toGrp ≅ D.base.S.toGrp)
    (he : D.base.i ≫ (hp.innerAction.basePointIso y).hom = e.hom ≫ D.base.i) :
    ∃ m ∈ D.base.compactStabilizer (D.base.apartmentMap x),
      D.base.i ≫ (G.innerIso m).hom = D.base.i ≫ (hp.innerAction.basePointIso y).hom := by
  obtain ⟨n, hn⟩ := rational hp D.base.isMaximalSplitTorus y e he
  have hA := hD.affineRootSystem.apartmentAxioms
  have hF := rootRankOneFactorization F G D.base.isConnectedReductive D.base.S D.base.i
    D.base.isMaximalSplitTorus
  have := D.base.isConnectedReductive.smooth
  obtain ⟨v, hv⟩ := D.base.isMaximalSplitTorus.1.1.exists_genericCocharacter D.base.i
  obtain ⟨m, hm, heq⟩ := WeylRepresentatives.special_parahoric_normalizer_surjective
    D.base hA hD.rootGroupAction.zeroFixerGenerators hF v hv hx (QuotientGroup.mk n)
  refine ⟨m.val, D.base.parahoricAt_le_compactStabilizer hA.topologyCompatible x hm, ?_⟩
  have hc := QuotientGroup.eq.mp heq
  change m.val⁻¹ * n.val ∈ centralizerPoints D.base.i at hc
  rw [mem_centralizerPoints, innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc] at hc
  rw [← hn, ← cancel_mono (G.innerIso m.val).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, hc]

private theorem action_mul (hp : IsAdjointQuotient p) (x y : rationalPoints Gad) :
    (hp.innerAction.basePointIso (x * y)).hom =
      (hp.innerAction.basePointIso y).hom ≫ (hp.innerAction.basePointIso x).hom := by
  apply hom_ext_points
  intro V t
  rw [Grp.comp_hom_hom, ← Category.assoc, AutomorphicAction.comp_basePointIso_hom,
    AutomorphicAction.comp_basePointIso_hom, AutomorphicAction.comp_basePointIso_hom,
    constantPoint_mul, AutomorphicAction.act_mul_left]

private theorem action_lift (hp : IsAdjointQuotient p) (g : rationalPoints G) :
    (hp.innerAction.basePointIso (g ≫ p.hom.hom)).hom = (G.innerIso g).hom := by
  apply hom_ext_points
  intro V t
  rw [AutomorphicAction.comp_basePointIso_hom, ← constantPoint_comp,
    hp.innerAction_act_lift, comp_innerIso_hom]

/-- Correct the transporter on the left by a member of the target compact subgroup
so that the composite fixes the embedding of `A`. -/
private theorem correct [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffineHom G.X.hom] (hp : IsAdjointQuotient p)
    {i : A.toGrp ⟶ G} (hi : IsSplitSubtorus i)
    {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    (hs : IsMaximalSplitTorus s) (ht : IsMaximalSplitTorus t)
    {a : A.toGrp ⟶ S.toGrp} {b : A.toGrp ⟶ T.toGrp}
    (ha : a ≫ s = i) (hb : b ≫ t = i)
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    {v : D.base.Apartment} (hv : AffineRootSystem.IsSpecialPoint D.base.affineRoots v)
    (K : Subgroup (rationalPoints G)) {g : rationalPoints G}
    (hK : K = D.base.compactStabilizer (g • D.base.apartmentMap v))
    {k₁ k₂ : rationalPoints G} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (x : rationalPoints Gad) (b₁ : D.base.S.toGrp ≅ S.toGrp) (b₂ : D.base.S.toGrp ≅ T.toGrp)
    (h₁ : D.base.i ≫ (G.innerIso (k₁ * g)).hom = b₁.hom ≫ s ≫ (hp.innerAction.basePointIso x).hom)
    (h₂ : D.base.i ≫ (G.innerIso (k₂ * g)).hom = b₂.hom ≫ t) :
    ∃ k ∈ K, i ≫ (hp.innerAction.basePointIso x).hom ≫ (G.innerIso k).hom = i := by
  obtain ⟨l, hl, e, he⟩ := conjugate hp.isConnectedReductive hi hs ht ha hb
  rw [mem_centralizerPoints] at hl
  let f₁ := k₁ * g
  let f₂ := k₂ * g
  let α := hp.innerAction.basePointIso x
  let y : rationalPoints Gad :=
    (f₁⁻¹ ≫ p.hom.hom) * x * ((l * f₂) ≫ p.hom.hom)
  have hy : D.base.i ≫ (hp.innerAction.basePointIso y).hom =
      D.base.i ≫ (G.innerIso f₂).hom ≫ (G.innerIso l).hom ≫ α.hom ≫ (G.innerIso f₁).inv := by
    rw [action_mul, action_mul, action_lift, action_lift, innerIso_mul_hom, innerIso_inv_hom]
    simp only [Category.assoc, α]
  have h₁' : s ≫ α.hom ≫ (G.innerIso f₁).inv = b₁.inv ≫ D.base.i := by
    rw [← cancel_mono (G.innerIso f₁).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, f₁, h₁, Iso.inv_hom_id_assoc, α]
  have hσ : D.base.i ≫ (hp.innerAction.basePointIso y).hom =
      (b₂ ≪≫ e ≪≫ b₁.symm).hom ≫ D.base.i := by
    rw [hy, ← Category.assoc, show D.base.i ≫ (G.innerIso f₂).hom = _ from h₂,
      Category.assoc, ← Category.assoc t, he, Category.assoc, h₁']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  obtain ⟨m, hm, hm'⟩ := compact hp D hD hv y _ hσ
  refine ⟨f₂ * m⁻¹ * f₁⁻¹, ?_, ?_⟩
  · have hg : g * m⁻¹ * g⁻¹ ∈ K := by
      rw [hK]
      exact D.base.conj_mem_compactStabilizer g (Subgroup.inv_mem _ hm)
    rw [show f₂ * m⁻¹ * f₁⁻¹ = k₂ * (g * m⁻¹ * g⁻¹) * k₁⁻¹ by unfold f₁ f₂; group]
    exact K.mul_mem (K.mul_mem hk₂ hg) (K.inv_mem hk₁)
  · have ht' : (b ≫ b₂.inv) ≫ D.base.i ≫ (G.innerIso f₂).hom = i := by
      rw [show D.base.i ≫ (G.innerIso f₂).hom = _ from h₂, Category.assoc,
        Iso.inv_hom_id_assoc, hb]
    have hi' : i = (b ≫ b₂.inv) ≫ D.base.i ≫ (G.innerIso f₂).hom ≫ (G.innerIso l).hom := by
      rw [← Category.assoc D.base.i, ← Category.assoc (b ≫ b₂.inv), ht', hl]
    rw [hy] at hm'
    rw [innerIso_mul_hom, innerIso_mul_hom, innerIso_inv_hom, innerIso_inv_hom]
    change i ≫ α.hom ≫ (G.innerIso f₁).inv ≫ (G.innerIso m).inv ≫ (G.innerIso f₂).hom = i
    conv_lhs => lhs; rw [hi']
    have heq := (reassoc_of% hm') ((G.innerIso m).inv ≫ (G.innerIso f₂).hom)
    simp only [Iso.hom_inv_id_assoc] at heq
    simp only [Category.assoc] at ht' ⊢
    rw [← heq, ht']

/-- The correction fixes all test points of `A` after transport and preserves the
image of the original compact subgroup. -/
private theorem finish (hp : IsAdjointQuotient p) {i : A.toGrp ⟶ G}
    {K K' : Subgroup (rationalPoints G)} (x : rationalPoints Gad)
    (hx : hp.innerAction.act x '' (K : Set (rationalPoints G)) = (K' : Set (rationalPoints G)))
    {k : rationalPoints G} (hk : k ∈ K')
    (h : i ≫ (hp.innerAction.basePointIso x).hom ≫ (G.innerIso k).hom = i) :
    ∃ m : rationalPoints Gad,
      (∀ (V : Over (Spec (CommRingCat.of F))) (z : V ⟶ A.toGrp.X),
        hp.innerAction.act (Gad.constantPoint m V) (z ≫ i.hom.hom) = z ≫ i.hom.hom) ∧
      hp.innerAction.act m '' (K : Set (rationalPoints G)) = (K' : Set (rationalPoints G)) := by
  refine ⟨(k ≫ p.hom.hom) * x, ?_, ?_⟩
  · intro V z
    rw [← AutomorphicAction.comp_basePointIso_hom, Category.assoc, ← Grp.comp_hom_hom,
      action_mul, action_lift, h]
  · have hact : hp.innerAction.act ((k ≫ p.hom.hom) * x) =
        (MulAut.conj k) ∘ hp.innerAction.act x := by
      funext z
      rw [AutomorphicAction.act_mul_left, hp.innerAction_act_lift]
      rfl
    rw [hact, Set.image_comp, hx]
    exact Subgroup.mem_normalizer_iff_conj_image_eq.mp (K'.le_normalizer hk)

end Position

open Position in
/-- An adjoint conjugacy between hyperspecial subgroups in good position can be chosen
to act trivially on the given split subtorus. -/
theorem hyperspecialAdjointPosition : HyperspecialAdjointPositionStatement.{u} := by
  rintro F _ _ _ _ G Gad p hp A i hi M N
    ⟨hM, S, j, hS, hj, -, hs, a, ha⟩ ⟨hN, T, j', hT, hj', -, ht, b, hb⟩ x hx
  have hG := hp.isConnectedReductive
  have := hG.isAffineHom
  let α := hp.innerAction.basePointIso x
  have hK : (M.transport α).integralPoints = N.integralPoints := by
    rw [IntegralModel.transport_integralPoints]
    apply SetLike.coe_injective
    change (rationalPoints.map α.hom) '' (M.integralPoints : Set (rationalPoints G)) = _
    have heq : ⇑(rationalPoints.map α.hom) = hp.innerAction.act x := by
      funext z
      rw [rationalPoints.map_apply, show α = hp.innerAction.basePointIso x from rfl,
        AutomorphicAction.comp_basePointIso_hom,
        constantPoint_self]
    rw [heq]
    exact hx
  obtain ⟨D, hD, v, g, hv, hN', ⟨φ⟩, ⟨ψ⟩⟩ :=
    common hG (M.transport α) N hM hN hK
  have he : (M.transport α).genericTorusMap S j = M.genericTorusMap S j ≫ α.hom := by
    rw [IntegralModel.genericTorusMap, IntegralModel.transport_genericIso_hom,
      IntegralModel.genericTorusMap, Category.assoc]
  have hs' : IsMaximalSplitTorus ((M.transport α).genericTorusMap S j) := by
    rw [he]
    exact hs.comp_iso α
  obtain ⟨k₁, hk₁, b₁, h₁⟩ := align hG (M.transport α) hM D hD v g φ hS hj hs'
  obtain ⟨k₂, hk₂, b₂, h₂⟩ := align hG N hN D hD v g ψ hT hj' ht
  rw [he] at h₁
  rw [hK] at hk₁
  obtain ⟨k, hk, hc⟩ :=
    correct hp hi hs ht ha hb D hD hv N.integralPoints hN' hk₁ hk₂ x b₁ b₂ h₁ h₂
  exact finish hp x hx hk hc

end Langlands.BruhatTits.SpecialCompact
