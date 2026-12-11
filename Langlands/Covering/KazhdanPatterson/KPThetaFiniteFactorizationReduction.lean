import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentReduction
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationStatement
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueFiniteEquivariance
import Langlands.Representation.RestrictedTensor.Exactness
import Langlands.Representation.RestrictedTensor.Isotypic

/-! # Restricted tensor assembly for the finite exceptional representation -/

noncomputable section
set_option autoImplicit false

open scoped Classical Manifold

namespace Langlands.KazhdanPatterson

open RestrictedTensor RestrictedTensor.CyclicEvaluation
open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Translation

variable {G X V : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V]
  (j : G →* X) (W : Submodule ℂ (X → ℂ))
  (hstable : ∀ g : G, ∀ x ∈ W, Whittaker.rightTranslation ℂ X (j g) x ∈ W)

private def translationOn : Representation ℂ G W :=
  ({ toSubmodule := W
     apply_mem_toSubmodule := hstable } :
    Subrepresentation ((Whittaker.rightTranslation ℂ X).comp j)).toRepresentation

private theorem iSup_range_translationOn
    (ρ : Representation ℂ G V) (π : Representation ℂ G W)
    (hπ : ∀ g x, (π g x : X → ℂ) = Whittaker.rightTranslation ℂ X (j g) (x : X → ℂ))
    (hisotypic : IsRightTranslationIsotypic ρ j W) :
    ⨆ f : ρ.IntertwiningMap π, LinearMap.range f.toLinearMap = ⊤ := by
  let U := ⨆ f : ρ.IntertwiningMap π, LinearMap.range f.toLinearMap
  have hrange : (⨆ T ∈ rightTranslationIntertwiners ρ j W, LinearMap.range T) ≤
      U.map W.subtype := by
    refine iSup_le fun T => iSup_le fun hT => ?_
    let f : ρ.IntertwiningMap π :=
      { toLinearMap := T.codRestrict W hT.1
        isIntertwining' := fun g => LinearMap.ext fun v => Subtype.ext (by
          change T (ρ g v) = (π g ⟨T v, hT.1 v⟩ : X → ℂ)
          rw [hπ]
          exact hT.2 g v) }
    rintro x ⟨v, rfl⟩
    exact ⟨f v, (le_iSup (fun f : ρ.IntertwiningMap π =>
      LinearMap.range f.toLinearMap) f) (LinearMap.mem_range_self f.toLinearMap v), rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, heq⟩ := hrange (hisotypic.2 x.property)
  rwa [show y = x from Subtype.ext heq] at hy

private theorem isRightTranslationIsotypic_of_iSup_range
    (ρ : Representation ℂ G V) (hne : ∃ x ∈ W, x ≠ 0)
    (hspan : ⨆ f : ρ.IntertwiningMap (translationOn j W hstable), LinearMap.range f.toLinearMap = ⊤) :
    IsRightTranslationIsotypic ρ j W := by
  let extend (f : ρ.IntertwiningMap (translationOn j W hstable)) := W.subtype.comp f.toLinearMap
  have hmem (f : ρ.IntertwiningMap (translationOn j W hstable)) :
      extend f ∈ rightTranslationIntertwiners ρ j W :=
    ⟨fun v => (f v).property, fun g v =>
      congrArg Subtype.val (Representation.IntertwiningMap.isIntertwining _ _ f g v)⟩
  rw [isRightTranslationIsotypic_iff]
  constructor
  · by_contra! h
    have hzero (f : ρ.IntertwiningMap (translationOn j W hstable)) : f.toLinearMap = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (f.toLinearMap v : X → ℂ) = 0
      simpa only [extend, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (h (extend f) (hmem f)) v
    obtain ⟨x, hx, hx0⟩ := hne
    have hbot : (⊥ : Submodule ℂ W) = ⊤ := by
      simpa only [hzero, LinearMap.range_zero, iSup_const] using hspan
    have hxmem : (⟨x, hx⟩ : W) ∈ (⊥ : Submodule ℂ W) := by
      rw [hbot]
      exact Submodule.mem_top
    exact hx0 (congrArg (fun z : W => (z : X → ℂ)) ((Submodule.mem_bot ℂ).mp hxmem))
  · let U := ⨆ T ∈ rightTranslationIntertwiners ρ j W, LinearMap.range T
    have hrange : (⨆ f : ρ.IntertwiningMap (translationOn j W hstable),
        LinearMap.range f.toLinearMap) ≤ U.comap W.subtype := by
      refine iSup_le fun f => ?_
      rintro x ⟨v, rfl⟩
      have hle : LinearMap.range (extend f) ≤ U :=
        le_iSup_of_le (extend f) (le_iSup (fun _ : extend f ∈
          rightTranslationIntertwiners ρ j W => LinearMap.range (extend f)) (hmem f))
      exact hle (LinearMap.mem_range_self (extend f) v)
    rw [hspan] at hrange
    exact fun x hx => hrange (Submodule.mem_top : (⟨x, hx⟩ : W) ∈ (⊤ : Submodule ℂ W))

private theorem isRightTranslationIsotypic_comp_equiv
    {G' : Type*} [Group G'] (ρ : Representation ℂ G V) (e : G' ≃* G) :
    IsRightTranslationIsotypic (ρ.comp e.toMonoidHom) (j.comp e.toMonoidHom) W ↔
      IsRightTranslationIsotypic ρ j W := by
  have heq : rightTranslationIntertwiners (ρ.comp e.toMonoidHom) (j.comp e.toMonoidHom) W =
      rightTranslationIntertwiners ρ j W := by
    ext T
    constructor
    · rintro ⟨hW, hT⟩
      exact ⟨hW, fun g v => by simpa using hT (e.symm g) v⟩
    · rintro ⟨hW, hT⟩
      exact ⟨hW, fun g v => hT (e g) v⟩
  simp only [isRightTranslationIsotypic_iff, heq]

private theorem exists_ne_zero_mem_of_isRightTranslationIsotypic
    (ρ : Representation ℂ G V) (hiso : IsRightTranslationIsotypic ρ j W) :
    ∃ x ∈ W, x ≠ 0 := by
  obtain ⟨T, hT, hT0⟩ := ((isRightTranslationIsotypic_iff ρ j W).mp hiso).1
  by_contra! h
  exact hT0 (LinearMap.ext fun x => by simpa only [LinearMap.zero_apply] using h (T x) (hT.1 x))

end Translation

section Product

variable {ι X : Type*} {G : ι → Type*} [∀ i, Group (G i)] [Group X]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

private def LocalImageTypes (H : ∀ i, Subgroup (G i)) (τ : ∀ i, Representation ℂ (G i) (V i)) :
    Prop :=
  (∀ i, (τ i).IsIrreducible) ∧
  (∀ i, ∀ T : (τ i).IntertwiningMap (τ i), ∃ a : ℂ, T = a • Representation.IntertwiningMap.id (τ i)) ∧
  ∀ᶠ i in cofinite, ∀ (w : V i), w ≠ 0 → (∀ k ∈ H i, τ i k w = w) →
    ∀ x, (∀ k ∈ H i, τ i k x = x) → ∃ a : ℂ, x = a • w

set_option maxHeartbeats 400000 in
private theorem isRightTranslationIsotypic_product_of_local
    (H : ∀ i, Subgroup (G i)) (τ : ∀ i, Representation ℂ (G i) (V i))
    (j : RestrictedGroup G H →* X) (W : Submodule ℂ (X → ℂ))
    (hstable : ∀ g, ∀ x ∈ W, Whittaker.rightTranslation ℂ X (j g) x ∈ W)
    (E : Finset ι) (e : ReferenceVectors V E)
    (he : ∀ i (hi : i ∉ E), ∀ g ∈ H i, τ i g (e.vector i hi) = e.vector i hi)
    (htype : LocalImageTypes H τ)
    (hlocal : ∀ i, IsRightTranslationIsotypic (τ i)
      (j.comp (RestrictedProduct.mulSingleMonoidHom H i)) W)
    (htail : ∀ x ∈ W, ∃ S : Finset ι, ∀ g ∈ tailReferenceSubgroup H S,
      Whittaker.rightTranslation ℂ X (j g) x = x)
    (hne : Nonempty ι) : IsRightTranslationIsotypic (productRepresentation H τ E e he) j W := by
  obtain ⟨hirr, hscalar, hline⟩ := htype
  let _ : ∀ i, (τ i).IsIrreducible := hirr
  let π := translationOn j W hstable
  have hπapply (g : RestrictedGroup G H) (x : W) :
      (π g x : X → ℂ) = Whittaker.rightTranslation ℂ X (j g) (x : X → ℂ) := rfl
  choose v hv using fun i => CommutingFamily.exists_ne_zero_of_irreducible (τ i)
  let w (i : ι) := if hi : i ∈ E then v i else e.vector i hi
  have hw (i : ι) : w i ≠ 0 := by
    by_cases hi : i ∈ E
    · simpa [w, hi] using hv i
    · simpa [w, hi] using e.nonzero i hi
  have hwe (i : ι) (hi : i ∉ E) : w i = e.vector i hi := dite_eq_right hi
  have hfix (i : ι) (hi : i ∉ E) (g : G i) (hg : g ∈ H i) : τ i g (w i) = w i := by
    simpa only [hwe i hi] using he i hi g hg
  have hiso (i : ι) :
      ⨆ f : (τ i).IntertwiningMap (localAction H π i), LinearMap.range f.toLinearMap = ⊤ :=
    iSup_range_translationOn _ W (τ i) _ (fun g x =>
      hπapply (RestrictedProduct.mulSingleMonoidHom H i g) x) (hlocal i)
  have hl : ∀ᶠ i in cofinite, ∀ v : V i,
      (∀ g ∈ H i, τ i g v = v) → ∃ c : ℂ, v = c • w i :=
    (hline.and E.eventually_cofinite_notMem).mono fun i hi v hv =>
      hi.1 (w i) (hw i) (hfix i hi.2) v hv
  have hπ (x : W) : ∃ S : Finset ι, ∀ g ∈ tailReferenceSubgroup H S, π g x = x := by
    obtain ⟨S, hS⟩ := htail x x.property
    exact ⟨S, fun g hg => Subtype.ext (hS g hg)⟩
  let ρ := representation H τ E w hfix
  let ρ₀ := productRepresentation H τ E e he
  have hspan : ⨆ f : ρ.IntertwiningMap π, LinearMap.range f.toLinearMap = ⊤ :=
    iSup_range_intertwiningMap_eq_top_of_local_isotypic H π τ E w hfix hirr hw hscalar hiso hl hπ
  have hco : ∀ᶠ i in cofinite, (LinearMap.id : V i →ₗ[ℂ] V i) (e.family i) = w i :=
    E.eventually_cofinite_notMem.mono fun i hi => by
      rw [LinearMap.id_apply, e.family_of_not_mem hi, hwe i hi]
  let changeRef : ρ₀.IntertwiningMap ρ :=
    { toLinearMap := map E E e.family w (fun _ => LinearMap.id) hco
      isIntertwining' := map_intertwines H τ τ E E e.family w _ hfix _
        hco (fun _ _ => by rw [LinearMap.id_comp, LinearMap.comp_id]) }
  have hsurj : Function.Surjective changeRef :=
    map_surjective_of_surjective E E e.family w _ hco (fun _ => fun x => ⟨x, rfl⟩)
  have hW : ∃ x ∈ W, x ≠ 0 := by
    obtain ⟨i⟩ := hne
    exact exists_ne_zero_mem_of_isRightTranslationIsotypic _ W (τ i) (hlocal i)
  apply isRightTranslationIsotypic_of_iSup_range j W hstable ρ₀ hW
  rw [eq_top_iff, ← hspan]
  refine iSup_le fun f => ?_
  rintro x ⟨v, rfl⟩
  obtain ⟨v₀, rfl⟩ := hsurj v
  exact (le_iSup (fun f : ρ₀.IntertwiningMap π => LinearMap.range f.toLinearMap)
    (f.comp changeRef)) (LinearMap.mem_range_self (f.comp changeRef).toLinearMap v₀)

end Product

namespace RestrictedProductCocycleData

variable {ι₁ ι₂ : Type*} {G : ι₁ ⊕ ι₂ → Type*} [∀ i, Group (G i)]
  {L : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData L A)

private theorem coverMap_inlExtendByOne_comp_mulSingle (i : ι₁) :
    (D.coverMap.comp D.inlExtendByOne).comp
        (RestrictedProduct.mulSingleMonoidHom (fun v => D.liftedLevel (.inl v)) i) =
      D.localEmbedding (.inl i) := by
  apply MonoidHom.ext
  intro x
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro p
  rcases p with v | w
  · by_cases hv : v = i
    · subst v
      simp [RestrictedProduct.mulSingleMonoidHom]
    · simp [RestrictedProduct.mulSingleMonoidHom, hv]
  · simp [RestrictedProduct.mulSingleMonoidHom]

end RestrictedProductCocycleData

universe u

section FinitePlaces

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Local inputs to finite tensor assembly for the actual longest-intertwiner images.
The level condition bounds the fixed space by a line at almost every finite place. -/
def KPThetaFiniteLocalTypeProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ), IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ (Dv : ∀ v : HeightOneSpectrum (𝓞 K),
        LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
      (P : ∀ v, KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (Dv v) (kpFinitePlaceCoefficientCharacter hζ v ε hε))
      (g : ∀ v, (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (hg : ∀ v, projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) (g v) =
        GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm)
      (I : ∀ v, KPPrincipalSeriesIntertwiner (F := (HeightOneSpectrum.adicAbv K v).Completion)
        (r := r) (n := n) (σ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (D := Dv v) (ε := kpFinitePlaceCoefficientCharacter hζ v ε hε)
        (kpFinitePlace_natCast_ne_zero v) (P v) ((P v).weylTwist (hg v))),
      (∀ v, IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v (Dv v) (P v) (g v)
        (hg v) (I v)) →
      LocalImageTypes (fun v => (D₀).liftedLevel (.inl v))
        (fun v => kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v
          (Dv := Dv v) (P := P v) (Q := (P v).weylTwist (hg v)) (I v))

omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension] in
private theorem kpFinitePlaceAdelicEmbedding_comp_coverEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs).comp
        (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).toMonoidHom =
      (((D₀).coverMap.comp (D₀).inlExtendByOne).comp
        (RestrictedProduct.mulSingleMonoidHom (fun v => (D₀).liftedLevel (.inl v)) v)) := by
  rw [RestrictedProductCocycleData.coverMap_inlExtendByOne_comp_mulSingle]
  apply MonoidHom.ext
  intro x
  let ev := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  change (D₀).localEmbedding (.inl v) (ev.symm (ev x)) = _
  rw [MulEquiv.symm_apply_apply]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension] in
private theorem finitePlaceRightTranslationIsotypic
    {v : HeightOneSpectrum (𝓞 K)}
    {Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))}
    {P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε)}
    {g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension}
    {hg : projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) g =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm}
    {I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg)}
    (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hiso : letI := Dv.topology
      IsRightTranslationIsotypic
        (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs) W) :
    IsRightTranslationIsotypic (kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v I)
      (((D₀).coverMap.comp (D₀).inlExtendByOne).comp
        (RestrictedProduct.mulSingleMonoidHom (fun v => (D₀).liftedLevel (.inl v)) v)) W := by
  let := Dv.topology
  rw [← kpFinitePlaceAdelicEmbedding_comp_coverEquiv hζ c hc ρ hJ s hs v]
  unfold kpFinitePlaceImageRepresentation KPFinitePlaceImageSpace
  with_reducible_and_instances
    rwa [isRightTranslationIsotypic_comp_equiv]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem finitePlaceRightTranslationIsotypic_of_realization
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {v : HeightOneSpectrum (𝓞 K)}
    {Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))}
    {P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε)}
    {g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension}
    {hg : projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) g =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm}
    {I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg)}
    (hreal : IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v Dv P g hg I)
    (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hiso : letI := Dv.topology
      let σv := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
      let U' := kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g
      letI : MeasurableSpace U' := kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
      ∀ μ : Measure U', μ.IsHaarMeasure →
        ∀ I' : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
          HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I' →
          IsRightTranslationIsotypic
            (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I').obj.representation
            (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs) W) :
    IsRightTranslationIsotypic (kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v I)
      (((D₀).coverMap.comp (D₀).inlExtendByOne).comp
        (RestrictedProduct.mulSingleMonoidHom (fun v => (D₀).liftedLevel (.inl v)) v)) W := by
  let := Dv.topology
  have hex := hreal.2.2
  have hi := hiso hex.choose hex.choose_spec.1 I hex.choose_spec.2
  with_reducible_and_instances
    exact finitePlaceRightTranslationIsotypic hζ c hc ρ hJ s hs ε hε
      (v := v) (Dv := Dv) (P := P) (g := g) (hg := hg) (I := I) W hi

private theorem exists_finite_tail_fixed
    {f : (D₀).cocycle.Extension → ℂ}
    (hlevel : let _ := (D₀).adelicTopology; HasFiniteLevel (kpNumberFieldAdelicProjection D₀) f) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ g ∈ tailReferenceSubgroup (fun v => (D₀).liftedLevel (.inl v)) S,
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (((D₀).coverMap.comp (D₀).inlExtendByOne) g) f = f := by
  obtain ⟨B, hB⟩ := (D₀).exists_finset_forall_mul_coverMap_eq_of_hasFiniteLevel hlevel
  let S := (B.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h) :
    Finset (HeightOneSpectrum (𝓞 K)))
  refine ⟨S, fun g hg => funext (hB ((D₀).inlExtendByOne g) ?_ ?_)⟩
  · intro v
    rcases v with v | v
    · exact tailReferenceSubgroup_integral _ S hg v
    · exact ((D₀).liftedLevel (.inr v)).one_mem
  · intro v hv
    rcases v with v | v
    · exact hg.1 v (Finset.mem_preimage.mpr hv)
    · rfl

omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension] in
private theorem infinite_projection_coverMap_inlExtendByOne
    (z : RestrictedGroup (fun v => ((D₀).localCocycle (.inl v)).Extension)
      (fun v => (D₀).liftedLevel (.inl v))) :
    AdelicGL.infinite K r (kpNumberFieldAdelicProjection D₀ ((D₀).coverMap ((D₀).inlExtendByOne z))) =
      1 := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  funext w
  change (kpNumberFieldAdelicProjection D₀ ((D₀).coverMap ((D₀).inlExtendByOne z)) a b).1 w =
    (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing K)) a b w
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply]
  change ((D₀).coverMap ((D₀).inlExtendByOne z)).right (.inr w) a b = _
  rw [RestrictedProductCocycleData.coverMap_right_apply,
    RestrictedProductCocycleData.inlExtendByOne_apply_inr]
  change (1 : GeneralLinear r (placeCompletion K (.inr w))) a b = _
  rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

variable [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)

set_option hygiene false in
local notation "F₀" => kpEisensteinSections D₀ c σ hOpen hπ
  (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ

set_option maxRecDepth 2048 in
set_option maxHeartbeats 180000 in
/-- Single-place isotypy and the local image properties for a given cover assemble into finite
restricted tensor factorization on that cover. -/
theorem kpThetaFiniteFactorizationProperties_of_local
    (hcomp : KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hlocal : KPThetaFiniteLocalTypeProperties hζ c hc ρ hJ s hs ε hε) :
    KPThetaFiniteFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ Dv P g hg I hI E e he
  have hcomponent := by
    as_aux_lemma =>
      exact hcomp ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ
  have hlin := by
    as_aux_lemma =>
      exact hθ.map_add_smul _ _ _ _ _ _ _ _ hω hl hchamber hmero
        (fun i j hij => (hΛ i j hij).1)
  let q : F₀ ω →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ) :=
    { toFun := fun f => θ f
      map_add' := fun f f' => hlin.1 _ f.property _ f'.property
      map_smul' := fun a f => hlin.2 a _ f.property }
  let W := Submodule.span ℂ (θ '' (F₀ ω : Set _))
  have hW : W = LinearMap.range q := by
    as_aux_lemma =>
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro x ⟨f, hf, rfl⟩
        exact ⟨⟨f, hf⟩, rfl⟩
      · rintro x ⟨f, rfl⟩
        exact Submodule.subset_span ⟨f, f.property, rfl⟩
  let j := (D₀).coverMap.comp (D₀).inlExtendByOne
  have hcov (f : (D₀).cocycle.Extension → ℂ) (hf : f ∈ F₀ ω)
      (z : RestrictedGroup (fun v => ((D₀).localCocycle (.inl v)).Extension)
        (fun v => (D₀).liftedLevel (.inl v))) :
      θ (Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (j z) f) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (j z) (θ f) := by
    as_aux_lemma =>
      have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n
        (fun i j hij => (hΛ i j hij).1) (hmero 0 (Submodule.zero_mem _) 1).2.1
      refine kpExceptionalResidue_rightTranslation_of_infinite_eq_one D₀ c hOpen hπ _ σ hσ ω
        hω hl hchamber hmero hfilter hθ hf ?_
      exact infinite_projection_coverMap_inlExtendByOne hζ c hc ρ hJ s hs z
  have hstable z x (hx : x ∈ W) : Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (j z) x ∈ W := by
    as_aux_lemma =>
      rw [hW] at hx ⊢
      obtain ⟨f, rfl⟩ := hx
      refine ⟨⟨_, rightTranslation_mem_kpEisensteinSections _ _ _ _ _ _ _ f.property (j z)⟩, ?_⟩
      exact hcov f f.property z
  have htail x (hx : x ∈ W) :
      ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ z ∈ tailReferenceSubgroup (fun v => (D₀).liftedLevel (.inl v)) S,
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (j z) x = x := by
    as_aux_lemma =>
      rw [hW] at hx
      obtain ⟨f, rfl⟩ := hx
      let _ := (D₀).adelicTopology
      have hlevel := ((mem_borelInducedFunctions _ _ _ _ _ _).mp
        (Submodule.mem_inf.mp f.property).1).2.2.1
      obtain ⟨S, hS⟩ := exists_finite_tail_fixed hζ c hc ρ hJ s hs hlevel
      refine ⟨S, fun z hz => ?_⟩
      change Whittaker.rightTranslation ℂ (D₀).cocycle.Extension (j z) (θ f) = θ f
      rw [← hcov f f.property z, hS z hz]
  with_reducible_and_instances
    let τ (v : HeightOneSpectrum (𝓞 K)) :=
      kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v (Dv := Dv v)
        (ε := kpFinitePlaceCoefficientCharacter hζ v ε hε)
        (P := P v) (Q := (P v).weylTwist (hg v)) (I v)
  unfold KPThetaFiniteLocalTypeProperties at hlocal
  have htypes : LocalImageTypes (fun v => (D₀).liftedLevel (.inl v)) τ := by
    dsimp only [τ]
    with_reducible_and_instances exact hlocal ω hexc Dv P g hg I hI
  have hiso (v : HeightOneSpectrum (𝓞 K)) : IsRightTranslationIsotypic (τ v)
      (j.comp (RestrictedProduct.mulSingleMonoidHom (fun v => (D₀).liftedLevel (.inl v)) v)) W := by
    have hv := hI v
    have hi := hcomponent v (Dv v) hv.1 (P v) hv.2.1 (g v) (hg v)
    dsimp only [τ, j]
    with_reducible_and_instances
      exact finitePlaceRightTranslationIsotypic_of_realization hζ c hc ρ hJ s hs ε hε
        (v := v) (Dv := Dv v) (P := P v) (g := g v) (hg := hg v) (I := I v) hv W hi
  have hn : Nonempty (HeightOneSpectrum (𝓞 K)) := by
    obtain ⟨P, hP, hPr⟩ :=
      (Ring.not_isField_iff_exists_prime (R := 𝓞 K)).mp (RingOfIntegers.not_isField K)
    exact ⟨⟨P, hPr, hP⟩⟩
  with_reducible_and_instances
    exact isRightTranslationIsotypic_product_of_local _ τ j W hstable E e he htypes hiso htail hn

end FinitePlaces

/-- Local irreducibility, scalar endomorphisms and the cofinite fixed-line bound
for the finite-place images in `KPThetaFiniteFactorizationStatement`. -/
def KPThetaFiniteLocalTypeStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (_hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPThetaFiniteLocalTypeProperties hζ c hc ρ hJ s hs ε hε

/-- Finite-place isotypy and the local image properties imply the finite restricted tensor
product factorization. -/
def KPThetaFiniteFactorizationFromLocal : Prop :=
  KPThetaFiniteComponentStatement.{u} → KPThetaFiniteLocalTypeStatement.{u} →
    KPThetaFiniteFactorizationStatement.{u}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem kpThetaFiniteFactorizationFromLocal : KPThetaFiniteFactorizationFromLocal.{u} := by
  intro hcomp hlocal K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaFiniteFactorizationProperties_of_local hζ c hc ρ hJ s hs ε hε hOpen hπ _ _
    (hcomp K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hlocal K n hζ r c hc ρ J hJ s hs hcoeff ε hε)

/-- The finite tensor factorization with the global residue statement among its hypotheses. -/
def KPThetaFiniteFactorizationReduction : Prop :=
  KPExceptionalResidueStatement.{u} → KPThetaFiniteComponentStatement.{u} →
    KPThetaFiniteLocalTypeStatement.{u} → KPThetaFiniteFactorizationStatement.{u}

theorem kpThetaFiniteFactorizationReduction : KPThetaFiniteFactorizationReduction.{u} := by
  intro _ hcomp hlocal
  exact kpThetaFiniteFactorizationFromLocal hcomp hlocal

end Langlands.KazhdanPatterson
