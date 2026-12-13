import Langlands.Covering.KazhdanPatterson.KPThetaStarInterpolation
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerTransformation

/-! # A single exceptional tensor image for a prescribed infinite factor -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Manifold NNReal commutatorElement

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

open TensorInterpolation
open scoped Classical TensorProduct

/-- The compact-finite global kernel comparison and continuation suffice for the
single tensor image assertion. -/
def KPThetaFixedInfiniteFactorImageReduction : Prop :=
  KPExceptionalGlobalKernelKFiniteStatement.{u} → KPEisensteinContinuationKFiniteStatement.{u} →
    KPThetaFixedInfiniteFactorImageStatement.{u}

section Star

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) (rootsOfUnity n K))
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  {G P V : S → Type*} [∀ i, Group (G i)] [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {W₀ W : Submodule ℂ (D.cocycle.Extension → ℂ)} (e : W₀ ≃ₗ[ℂ] W)
  {Φ : ∀ i : S, (D.localCocycle (.inl i.val)).Extension ≃* G i}
  {π : ∀ i, Representation ℂ (G i) (P i)} (X : ∀ i, Expansion W (Φ i) (π i))

local notation "E" => D.cocycle.Extension
local notation "R" => Whittaker.rightTranslation ℂ E
set_option hygiene false in
local notation "j" => (fun i : S => (D.localEmbedding (.inl i.val)).comp (Φ i).symm.toMonoidHom)

private theorem star_image (he : ∀ (f : W₀) (g : E) (hf : R g f ∈ W₀),
      (e ⟨_, hf⟩).val = R g (e f)) (good : W₀ → Prop)
    (hline : let M := starModel D S e X
             ∀ f, good f → ∀ g, good g → ∀ x z b d,
               M.ev x b f * M.ev z d g = M.ev x d f * M.ev z b g)
    (σ : ∀ i, Representation ℂ (G i) (V i))
    (q : ∀ i, P i →ₗ[ℂ] V i) (hs : ∀ i, Function.Surjective (q i))
    (hq : ∀ i a u, q i (π i a u) = σ i a (q i u))
    (res : W₀ →ₗ[ℂ] (E → ℂ)) (Z : Submodule ℂ (E → ℂ)) (hr : ∀ f, res f ∈ Z)
    (hstable : ∀ i a (f : W₀), R (j i a) f ∈ W₀)
    (hlocal : ∀ i (T : P i →ₗ[ℂ] W₀), W₀.subtype.comp T ∈ rightTranslationIntertwiners (π i) (j i) W₀ →
        (∀ u, q i u = 0 → res (T u) = 0) ∧ (∀ a u, res (T (π i a u)) = R (j i a) (res (T u)))) :
    ∃ T : (⨂[ℂ] i, V i) →ₗ[ℂ] (E → ℂ), (∀ y, T y ∈ Z) ∧
      (∀ i a y, T (TensorIsotypy.slotRep σ i a y) = R (j i a) (T y)) ∧
      ∀ f, good f → res f ∈ LinearMap.range T := by
  refine exists_tensor_image (starModel D S e X) good hline π σ (fun i => (R).comp (j i))
    (fun i => (X i).act) q hs hq res Z hr ?_
  intro i T ht
  refine hlocal i T ⟨fun u => (T u).2, fun a u => ?_⟩
  let := Classical.decEq (↥S)
  exact starModel_action D S e X he i a (T u) (T (π i a u)) (hstable i a (T u)) (ht a u)

local notation "B" => D.RestrictedLocalCovers
local notation "F" => Set.range (Sum.inl : HeightOneSpectrum (𝓞 K) → KTheory.NumberFieldPlace K)
local notation "L" => D.liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))

private theorem star_line [NeZero n] (a : E → ℂ)
    (he : ∀ (f : W₀) (g : E) (hf : R g f ∈ W₀), (e ⟨_, hf⟩).val = R g (e f))
    (ha : ∀ (g : W₀), HasKPInfiniteFactor D a g →
      ∃ b : B → ℂ, ∀ x : B, (e g).val (D.coverMap x) =
        b (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)))
    (swap : ∀ v ∉ S, ∀ {f g : E → ℂ}, f ∈ W → g ∈ W →
      (∀ k ∈ D.liftedLevel (.inl v), ∀ x, f (x * D.localEmbedding (.inl v) k) = f x) →
      (∀ k ∈ D.liftedLevel (.inl v), ∀ x, g (x * D.localEmbedding (.inl v) k) = g x) →
      ∀ x y : B, f (D.coverMap x) * g (D.coverMap y) =
        f (D.coverMap (D.replaceAt x (.inl v) (y (.inl v)))) *
        g (D.coverMap (D.replaceAt y (.inl v) (x (.inl v))))) :
    let M := starModel D S e X
    let good := fun f : W₀ => HasKPInfiniteFactor D a f ∧ (∀ k ∈ L, ∀ x, f.val (x * k) = f.val x)
    ∀ f, good f → ∀ g, good g → ∀ x z b d,
      M.ev x b f * M.ev z d g = M.ev x d f * M.ev z b g := by
  intro M good
  have inv (f : W₀) (hf : good f) (k) (hk : k ∈ L) : ∀ x, (e f).val (x * k) = (e f).val x := by
    have h : R k f = f.val := funext (hf.2 k hk)
    have hmem : R k f ∈ W₀ := by rw [h]; exact f.2
    have hi : (⟨_,hmem⟩ : W₀) = f := Subtype.ext h
    have ht := he f k hmem
    rw [hi] at ht
    exact congrFun ht.symm
  have hmem (v) (hv : v ∉ S) (k) (hk : k ∈ D.liftedLevel (.inl v)) :
      D.localEmbedding (.inl v) k ∈ L := by
    refine D.mem_liftedLevelAway_iff.mpr
      ⟨RestrictedProduct.mulSingle D.liftedLevel (.inl v) k, ?_, ?_, rfl⟩
    · intro w
      by_cases hw : w = .inl v
      · subst w; rw [RestrictedProduct.mulSingle_eq_same]; exact hk
      rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]; exact one_mem _
    · rintro _ ⟨w, hw, rfl⟩
      exact RestrictedProduct.mulSingle_eq_of_ne _ _ (by simpa using ne_of_mem_of_not_mem hw hv)
  intro f hf g hg x z b d
  obtain ⟨_,hu⟩ := ha f hf.1
  obtain ⟨_,hw⟩ := ha g hg.1
  refine slots_line D S (fun i => (Φ i).symm) hu hw (inv f hf) (inv g hg) ?_ x z b d
  intro v hv
  exact swap v hv (e f).2 (e g).2 (fun k hk => inv f hf _ (hmem v hv k hk))
    (fun k hk => inv g hg _ (hmem v hv k hk))

end Star

private theorem principal_quotient
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (hn : (n : F) ≠ 0) {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
    letI := D.topology
    ∃ q : (P.principalSeries hn).obj →ₗ[ℂ] (kpPrincipalSeriesIntertwinerImage hn I).obj,
      Function.Surjective q ∧ (∀ x, q x = 0 → I x = 0) ∧
      ∀ g x, q ((P.principalSeries hn).obj.representation g x) =
        (kpPrincipalSeriesIntertwinerImage hn I).obj.representation g (q x) := by
  let := D.topology
  exact ⟨I.toLinearMap.rangeRestrict, LinearMap.surjective_rangeRestrict _,
    fun x hx => congrArg Subtype.val hx,
    fun g x => Subtype.ext (LinearMap.congr_fun (I.isIntertwining' g) x)⟩

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))

set_option hygiene false in
local notation "σR" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
set_option hygiene false in
local notation "hA₀" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
set_option hygiene false in
local notation "𝓕" => kpArchimedeanFiniteEisensteinSections D₀ σR c hOpen hπ hA₀ hσR
set_option hygiene false in
local notation "E₀" => (D₀).cocycle.Extension
set_option hygiene false in
local notation "Rt" => Whittaker.rightTranslation ℂ E₀

omit [CompactSpace (AdeleQuotient K)] in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 480000 in
private theorem interpolate [IsTotallyComplex K] {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S)
    (R : ∀ i : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω i)
    (a : E₀ → ℂ) (res : 𝓕 ω →ₗ[ℂ] (E₀ → ℂ)) (V : Submodule ℂ (E₀ → ℂ)) (hres : ∀ f, res f ∈ V)
    (hker : ∀ i : S, letI := (R i).Dv.topology
      let P := ((R i).P.principalSeries (kpFinitePlace_natCast_ne_zero i.val)).obj
      let j := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.val c hc ρ hJ s hs
      ∀ T : P →ₗ[ℂ] 𝓕 ω, (𝓕 ω).subtype.comp T ∈ rightTranslationIntertwiners P.representation j (𝓕 ω) →
        (∀ u, (R i).I u = 0 → res (T u) = 0) ∧
        (∀ a u, res (T (P.representation a u)) = Rt (j a) (res (T u)))) :
    ∃ T : KPRealizationTensorSpace R →ₗ[ℂ] (E₀ → ℂ),
      (∀ y, T y ∈ V) ∧
      (∀ i g y, T (kpRealizationTensorRep R i g y) =
        Rt (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.val c hc ρ hJ s hs g) (T y)) ∧
      ∀ f : 𝓕 ω, HasKPInfiniteFactor D₀ a f →
        (∀ k ∈ (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K)))),
          ∀ x, f.val (x * k) = f.val x) → res f ∈ LinearMap.range T := by
  let F := 𝓕 ω
  let L := (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))
  by_cases hn : ∃ f ∈ F, f ≠ 0
  case neg =>
    refine ⟨0, fun _ => V.zero_mem, by simp, fun f _ _ => ?_⟩
    have he : f = 0 := Subtype.ext (of_not_not fun h => hn ⟨f,f.2,h⟩)
    rw [he, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨f₀,hf₀,hne⟩ := hn
  obtain ⟨H,hH,hc',ω',hω',e,he,ha⟩ :=
    exists_star hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ hε hω hf₀ hne
  let W := starSpace hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ hH ω'
  let Φ := fun i : S => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ i.val c hc ρ hJ s hs
  let j := fun i : S => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.val c hc ρ hJ s hs
  let π := fun i : S => letI := (R i).Dv.topology;
                          ((R i).P.principalSeries (kpFinitePlace_natCast_ne_zero i.val)).obj.representation
  have hex (i : S) : Nonempty (Expansion W (Φ i) (π i)) :=
    selected_expansion hζ c hc ρ hJ s hs hcoeff i.val hTor hOpen hπ hε hω hH hω'
      (R i).Dv (R i).isHomeomorph (R i).P (R i).centralCharacter_eq
  let X := fun i => Classical.choice (hex i)
  let M := starModel D₀ S e X
  let good := fun f : F => HasKPInfiniteFactor D₀ a f ∧ (∀ k ∈ L, ∀ x, f.val (x * k) = f.val x)
  have hline : ∀ f, good f → ∀ g, good g → ∀ x z b d,
      M.ev x b f * M.ev z d g = M.ev x d f * M.ev z b g := by
    refine star_line D₀ S e X a he (ha a) ?_
    intro v hv f g hf hg
    have ht : HeightOneSpectrum.adicAbv K v (n : K) = 1 := of_not_not fun h => hv (hS v h)
    exact tame_swap hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ hε hω hH hω' (Nat.succ_pos _) ht
      hf hg
  have hquot (i : S) :
      letI := (R i).Dv.topology
      let P := ((R i).P.principalSeries (kpFinitePlace_natCast_ne_zero i.val)).obj
      ∃ q : P →ₗ[ℂ] (R i).space.obj,
        Function.Surjective q ∧ (∀ x, q x = 0 → (R i).I x = 0) ∧
          ∀ g x, q (π i g x) = (R i).rep g (q x) := by
    have h := principal_quotient (kpFinitePlace_natCast_ne_zero i.val) (R i).I
    unfold KPFinitePlaceRealization.rep
    with_reducible_and_instances exact h
  choose q hsQ hzero hq using hquot
  have hinf (i : S) (a) : AdelicGL.infinite K (r + 1) (kpNumberFieldAdelicProjection D₀ (j i a)) = 1 :=
    infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ i.val _
  have hstable (i : S) (a) (f : F) : Rt (j i a) f ∈ F :=
    rightTranslation_mem_kpArchimedeanFiniteEisensteinSections D₀ c hOpen hπ hA₀ σR hσR ω f.2 (hinf i a)
  have hlocal : ∀ i : S, ∀ T : (letI := (R i).Dv.topology;
      ((R i).P.principalSeries (kpFinitePlace_natCast_ne_zero i.val)).obj) →ₗ[ℂ] F,
      F.subtype.comp T ∈ rightTranslationIntertwiners (π i) (j i) F →
      (∀ u, q i u = 0 → res (T u) = 0) ∧ (∀ a u, res (T (π i a u)) = Rt (j i a) (res (T u))) := by
    intro i T hinter
    have h := hker i T hinter
    exact ⟨fun u hu => h.1 u (hzero i u hu), h.2⟩
  obtain ⟨T,ht,hτ,hr⟩ := star_image D₀ S e X he good hline (fun i => (R i).rep)
    q hsQ hq res V hres hstable hlocal
  refine ⟨T, ht, ?_, fun f ha hl => hr f ⟨ha,hl⟩⟩
  intro i g y
  rw [kpRealizationTensorRep_eq_slotRep]
  exact hτ i g y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem fixed_image [IsTotallyComplex K] (hK : KPExceptionalGlobalKernelKFiniteStatement.{u})
    (hC : KPEisensteinContinuationKFiniteStatement.{u}) :
    KPThetaFixedInfiniteFactorImageProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σR hσR := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hE hm θ hθ _ S hS
  let F := 𝓕 ω
  let V := Submodule.span ℂ (θ '' (F : Set _))
  let L := (D₀).liftedLevelAway (Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))))
  intro _ _ _ R a
  have hΛm : ∀ i j : Fin (r + 1), i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm
    (hm 0 (Submodule.zero_mem _) 1).2.1
  have hlinθ := hθ.map_add_smul_kFinite D₀ c hOpen hπ hA₀ σR hσR ω hω hl hE hm hΛm
  let res : F →ₗ[ℂ] (E₀ → ℂ) :=
    { toFun := fun f => θ f.val
      map_add' := fun f g => hlinθ.1 _ f.2 _ g.2
      map_smul' := fun c f => hlinθ.2 c _ f.2 }
  have hres : ∀ f, res f ∈ V := fun f => Submodule.subset_span ⟨_,f.2,rfl⟩
  have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  obtain ⟨Ĩ, hlin, hprop⟩ := exists_longMap_kFinite
    (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    ω hμA
    (hK K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    (hC K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    hω hl hexc hχ hΛ hE hm hθ
  have hinf (i : S) (a) : AdelicGL.infinite K (r + 1) (kpNumberFieldAdelicProjection D₀
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.val c hc ρ hJ s hs a)) = 1 :=
    infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ i.val _
  suffices ∃ T : KPRealizationTensorSpace R →ₗ[ℂ] (E₀ → ℂ),
      (∀ y, T y ∈ V) ∧ (∀ i g y, T (kpRealizationTensorRep R i g y) =
        Rt (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ i.val c hc ρ hJ s hs g) (T y)) ∧
      ∀ f : F, HasKPInfiniteFactor D₀ a f → (∀ k ∈ L, ∀ x, f.val (x * k) = f.val x) →
        res f ∈ LinearMap.range T by
    obtain ⟨T, ht, hτ, hr⟩ := this
    exact ⟨T, ht, hτ, fun f hf => hr ⟨f,hf⟩⟩
  apply interpolate hζ c hc ρ hJ s hs hcoeff hTor ε hε hOpen hπ hω S hS R a res V hres
  intro i _ _ T hinter
  let T' := F.subtype.comp T
  have hT := hinter.1
  constructor
  · intro u hu'
    change θ (T' u) = 0
    with_reducible
      exact (hprop (T' u) (hT u)).2.2.mpr (longMap_eq_zero_kFinite hζ c hc ρ hJ s hs hOpen hπ
        σR hσR ω hε hl hexc hlin (fun f hf => (hprop f hf).1) (fun f hf => (hprop f hf).2.1)
        i.val (R i).Dv (R i).P (R i).centralCharacter_eq (R i).hg
        (μ := (R i).μ) (R i).isHaarMeasure (I := (R i).I) (R i).hasIntegral (T := T') hinter
        (x := u) hu')
  · intro a u
    exact (congrArg θ (hinter.2 a u)).trans
      (kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one D₀ c hOpen hπ hA₀ σR hσR ω
        hω hl hE hm hfilter hθ (T u).2 (hinf i a))
end Properties

/-- The residue descends from the finite tensor interpolation by the local kernel laws. -/
theorem kpThetaFixedInfiniteFactorImage_of_inputs : KPThetaFixedInfiniteFactorImageReduction.{u} := by
  intro hK hC K _ _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact fixed_image hζ c hc ρ hJ s hs hcoeff hTor ε hε hOpen hπ hK hC

end Langlands.KazhdanPatterson
