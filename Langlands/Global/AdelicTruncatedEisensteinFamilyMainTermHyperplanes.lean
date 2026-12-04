import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermHyperplanesStatement
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermCentralPairing
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.ArthurTruncationWeyl
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.GroupScheme.Rational.RelativeCharacterRootComplementProof
import Langlands.GroupScheme.Rational.StandardLeviCharacterAnnihilatorProof
import Langlands.Representation.Exponents.MaximalLeviExponentTransport

/-! # Exceptional hyperplanes of the main-term splitting

Lapid's first limit argument (2011, §7, p.324) factors each regularized integral
`I_Q(φ, ψ, τ̂_Q, T, ω)` through `A_Q`. With `Λ = wλ + w' conj(λ')` in the Library's
sesquilinear convention, the summand of `J_1(T, ω)` indexed by `(Q, w, w')` divides by
`∏_{α ∈ Δ_Q} ⟨Λ + ω, α^∨⟩`, so the factorization holds for `(λ, λ', ω)` in general position.
At zero twist `ω = 0` the factors are `⟨Λ, α^∨⟩`, and these are the factors treated here.
For imaginary parameters `λ = i μ`, `λ' = i μ'` with equal central components, each of them is
the imaginary unit times a real linear form on `(μ, μ')` that is not identically zero on the
equal-center locus. Its zero set has closed trace and dense complement on that locus, as does
their finite union.

* `closed_dense_compl_union`, `subset_closure_diff_biUnion`, `subset_closure_diff_iUnion`
  preserve closed traces and dense complements under finite unions.
* `subset_closure_diff_ker`: the zero set of a continuous linear form that is not identically
  zero on a closed submodule `Y`.
* `closed_dense_compl_preimage_on`, `mainTermEqualCentre_projections`: open dense coordinate
  domains pull back to relatively open dense sets on the equal-center locus.
* `realWeylParameter_bijective`: the real Weyl map of a Weyl conjugation between standard
  parabolics is bijective.
* `exists_realParameter_pairing_levelProjection_coroot`: for a Weyl conjugation from `P_J` to
  `P_S`, `S ⊆ SQ`, and `α ∈ Δ_0 ∖ SQ`, some real parameter `μ` of `P_J` in the real root span has
  `⟨wμ, (α^∨_{SQ})_S⟩ = 1`.
* `mainTermHyperplane_closed_dense`: the zero set of the factor
  `⟨w(iμ), (α^∨_{SQ})_S⟩ + conj ⟨w'(iμ'), (α^∨_{SQ})_{S'}⟩` in linear coordinates. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct Filter Topology
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- The pullback of an open dense domain has closed complementary trace and dense trace on a
closed set where the coordinate map is open. -/
theorem closed_dense_compl_preimage_on {W : Type*} [TopologicalSpace W] {Y : Set X}
    (hY : IsClosed Y) {f : X → W} (hf : Continuous f)
    (hopen : IsOpenMap (fun x : Y => f x)) {U : Set W} (ho : IsOpen U) (hd : Dense U) :
    IsClosed (Y ∩ (f ⁻¹' U)ᶜ) ∧ Y ⊆ closure (Y \ (f ⁻¹' U)ᶜ) := by
  refine ⟨hY.inter (ho.preimage hf).isClosed_compl, ?_⟩
  intro x hx
  have hx' := hd.preimage hopen (⟨x, hx⟩ : Y)
  apply closure_mono _ (closure_subtype.mp hx')
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.2, fun hc => hc hy⟩

/-- The union of two sets with closed trace and dense complement on `Y` has these properties. -/
theorem closed_dense_compl_union {Y Z₁ Z₂ : Set X}
    (h₁ : IsClosed (Y ∩ Z₁) ∧ Y ⊆ closure (Y \ Z₁))
    (h₂ : IsClosed (Y ∩ Z₂) ∧ Y ⊆ closure (Y \ Z₂)) :
    IsClosed (Y ∩ (Z₁ ∪ Z₂)) ∧ Y ⊆ closure (Y \ (Z₁ ∪ Z₂)) := by
  constructor
  · rw [Set.inter_union_distrib_left]
    exact h₁.1.union h₂.1
  · intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨y, hyo, hyY, hyZ₁⟩ := mem_closure_iff.mp (h₁.2 hx) o ho hxo
    have ho' : IsOpen (o ∩ (Y ∩ Z₁)ᶜ) := ho.inter h₁.1.isOpen_compl
    obtain ⟨z, ⟨hzo, hzc⟩, hzY, hzZ₂⟩ :=
      mem_closure_iff.mp (h₂.2 hyY) _ ho' ⟨hyo, fun h => hyZ₁ h.2⟩
    exact ⟨z, hzo, hzY, fun h => h.elim (fun h' => hzc ⟨hzY, h'⟩) hzZ₂⟩

/-- A finite union of sets that are closed in `Y` and have dense complement in `Y` is closed in
`Y` and has dense complement in `Y`. -/
theorem subset_closure_diff_biUnion {κ : Type*} (s : Finset κ) {Y : Set X} {Z : κ → Set X}
    (hc : ∀ k ∈ s, IsClosed (Y ∩ Z k)) (hd : ∀ k ∈ s, Y ⊆ closure (Y \ Z k)) :
    IsClosed (Y ∩ ⋃ k ∈ s, Z k) ∧ Y ⊆ closure (Y \ ⋃ k ∈ s, Z k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.inter_empty,
      Set.sdiff_empty]
    exact ⟨isClosed_empty, subset_closure⟩
  | insert a s ha ih =>
    have hs := ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))
      (fun k hk => hd k (Finset.mem_insert_of_mem hk))
    rw [Finset.set_biUnion_insert]
    have ha' := Finset.mem_insert_self a s
    exact closed_dense_compl_union ⟨hc a ha', hd a ha'⟩ hs

/-- The version of `subset_closure_diff_biUnion` for a union over a finite type. -/
theorem subset_closure_diff_iUnion {κ : Type*} [Finite κ] {Y : Set X} {Z : κ → Set X}
    (hc : ∀ k, IsClosed (Y ∩ Z k)) (hd : ∀ k, Y ⊆ closure (Y \ Z k)) :
    IsClosed (Y ∩ ⋃ k, Z k) ∧ Y ⊆ closure (Y \ ⋃ k, Z k) := by
  have := Fintype.ofFinite κ
  have h := subset_closure_diff_biUnion Finset.univ (Z := Z) (fun k _ => hc k) (fun k _ => hd k)
  simpa only [Finset.mem_univ, Set.iUnion_true] using h

end Topology

section Kernel

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The zero set of a continuous real linear form `L` is closed in a closed submodule `Y`, and
its complement is dense in `Y` as soon as `L` does not vanish identically on `Y`. -/
theorem subset_closure_diff_ker {Y : Submodule ℝ V} (L : V →ₗ[ℝ] ℝ) (hL : Continuous L)
    (hY : IsClosed (Y : Set V)) {y₀ : V} (hy₀ : y₀ ∈ Y) (hLy₀ : L y₀ ≠ 0) :
    IsClosed ((Y : Set V) ∩ {v | L v = 0}) ∧
      (Y : Set V) ⊆ closure ((Y : Set V) \ {v | L v = 0}) := by
  refine ⟨hY.inter (isClosed_eq hL continuous_const), fun x hx => ?_⟩
  by_cases hLx : L x = 0
  · have hc : Continuous (fun t : ℝ => x + t • y₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun t : ℝ => x + t • y₀) (𝓝[≠] 0) (𝓝 x) := by
      have h0 := hc.tendsto 0
      simp only [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have htne : t ≠ 0 := ht0
    refine ⟨Y.add_mem hx (Y.smul_mem t hy₀), ?_⟩
    change ¬ L (x + t • y₀) = 0
    rw [map_add, map_smul, hLx, zero_add, smul_eq_mul]
    exact mul_ne_zero htne hLy₀
  · exact subset_closure ⟨hx, hLx⟩

end Kernel

section Centre

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

/-- Every real parabolic parameter has the same central component as a real parameter of
any other standard parabolic. Restrict a character of `G` representing its class modulo
the real root span. -/
private theorem exists_matchingCentre (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {J S : Set (characterLattice T)}
    (x : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    ∃ y : RealCharacterParameter F (Standard.parabolicScheme i ν S),
      restrictToTorus F i ν J x - restrictToTorus F i ν S y ∈ relativeRootSpanReal i := by
  have hs := (relativeCharacterRootComplement F G hG T i hi).2.sup_eq_top
  have hx : restrictToTorus F i ν J x ∈
      relativeRootSpanReal i ⊔ (rationalCharacterRestrictReal i).range := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨a, ha, _, ⟨χ, rfl⟩, h⟩ := Submodule.mem_sup.mp hx
  refine ⟨rationalCharacterRestrictReal (Standard.parabolicHom i ν S) χ, ?_⟩
  change restrictToTorus F i ν J x -
    rationalCharacterRestrictReal (torusToParabolic F i ν S)
      (rationalCharacterRestrictReal (Standard.parabolicHom i ν S) χ) ∈ _
  rw [rationalCharacterRestrictReal_comp_apply, torusToParabolic_comp, ← h, add_sub_cancel_right]
  exact ha

/-- The equal-center locus of two real parabolic parameter spaces is closed in their linear
coordinates. Both coordinate projections from this locus are open. -/
theorem mainTermEqualCentre_projections (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {J J' : Set (characterLattice T)} {n n' : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J')) :
    let Y : Set ((Fin n → ℝ) × (Fin n' → ℝ)) :=
      {x | restrictToTorus F i ν J (e x.1) - restrictToTorus F i ν J' (e' x.2) ∈
        relativeRootSpanReal i}
    IsClosed Y ∧ IsOpenMap (fun x : Y => x.val.1) ∧ IsOpenMap (fun x : Y => x.val.2) := by
  let Φ : ((Fin n → ℝ) × (Fin n' → ℝ)) →ₗ[ℝ] Vstar T :=
    (restrictToTorus F i ν J ∘ₗ e.toLinearMap ∘ₗ LinearMap.fst ℝ _ _) -
      (restrictToTorus F i ν J' ∘ₗ e'.toLinearMap ∘ₗ LinearMap.snd ℝ _ _)
  let Y := (relativeRootSpanReal i).comap Φ
  let p := (LinearMap.fst ℝ (Fin n → ℝ) (Fin n' → ℝ)).comp Y.subtype
  let p' := (LinearMap.snd ℝ (Fin n → ℝ) (Fin n' → ℝ)).comp Y.subtype
  refine ⟨Submodule.closed_of_finiteDimensional Y,
    IsModuleTopology.isOpenMap_of_surjective (φ := p) ?_,
    IsModuleTopology.isOpenMap_of_surjective (φ := p') ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := exists_matchingCentre hG hi (S := J') (e x)
    refine ⟨⟨(x, e'.symm y), ?_⟩, rfl⟩
    change restrictToTorus F i ν J (e x) - restrictToTorus F i ν J' (e' (e'.symm y)) ∈
      relativeRootSpanReal i
    rwa [LinearEquiv.apply_symm_apply]
  · intro y
    obtain ⟨x, hx⟩ := exists_matchingCentre hG hi (S := J) (e' y)
    refine ⟨⟨(e.symm x, y), ?_⟩, rfl⟩
    change restrictToTorus F i ν J (e (e.symm x)) - restrictToTorus F i ν J' (e' y) ∈
      relativeRootSpanReal i
    rw [LinearEquiv.apply_symm_apply, ← neg_sub]
    exact Submodule.neg_mem _ hx

end Centre

section Coroot

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The real Weyl map of a Weyl conjugation between standard parabolics with rational Levi
factors is bijective. -/
theorem realWeylParameter_bijective {J S : Set (characterLattice T)}
    (hlJ : IsRationalLeviSubgroup (Standard.leviToParabolic i ν J))
    (hlS : IsRationalLeviSubgroup (Standard.leviToParabolic i ν S))
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c) :
    Function.Bijective (realWeylParameter (Standard.leviToParabolic i ν J) c π) := by
  obtain ⟨_, _, πJ, _, _, hπJ, _⟩ := hlJ.exists_unipotentRadical_retraction
  obtain ⟨e, he⟩ := hw.exists_realWeylParameter_linearEquiv hlJ hlS hπJ hπ
  rw [← he]
  exact e.bijective

/-- **A parameter off the hyperplane.** Let `(w, c)` be a Weyl conjugation from `P_J` to `P_S`,
let `S ⊆ SQ ⊆ Δ_0` and `α ∈ Δ_0 ∖ SQ`. Then some real parameter `μ` of `P_J` whose restriction to
the torus lies in the real span of the relative roots satisfies `⟨wμ, (α^∨_{SQ})_S⟩ = 1`, where
`α^∨_{SQ}` is the projection of `α^∨` to `𝔞_{SQ}` (`levelProjection`). The parameter is the
preimage under `w` of the fundamental weight `ϖ_α`, read as a character of `P_S`. -/
theorem exists_realParameter_pairing_levelProjection_coroot (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i)
    {J S SQ : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)
    (hS : S ⊆ SQ) (hSQ : SQ ⊆ simpleRelativeRoots i ν)
    (hlJ : IsRationalLeviSubgroup (Standard.leviToParabolic i ν J))
    (hlS : IsRationalLeviSubgroup (Standard.leviToParabolic i ν S))
    (π : Standard.parabolicScheme i ν S ⟶ Standard.leviScheme i ν S)
    (hπ : Standard.leviToParabolic i ν S ≫ π = 𝟙 (Standard.leviScheme i ν S))
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {c : Standard.leviScheme i ν S ⟶ Standard.leviScheme i ν J}
    (hw : IsWeylConjugation (Standard.parabolicHom i ν J) (Standard.leviToParabolic i ν J)
      (Standard.parabolicHom i ν S) (Standard.leviToParabolic i ν S) w c)
    {α : characterLattice T} (hα : α ∈ simpleRelativeRoots i ν) (hαQ : α ∉ SQ) :
    ∃ x : RealCharacterParameter F (Standard.parabolicScheme i ν J),
      restrictToTorus F i ν J x ∈ relativeRootSpanReal i ∧
      realParameterPairing F (Standard.parabolicScheme i ν S)
          (realWeylParameter (Standard.leviToParabolic i ν J) c π x)
          (toCharacterDual F i ν S
            (ArthurRelative.levelProjection hG hi ν D SQ (corootVector D α))) = 1 := by
  let a : simpleRelativeRoots i ν := ⟨α, hα⟩
  let y := Idempotence.fundamentalWeight hG hi hν D a
  have hyv (v : V T) : pair T y v = ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α v :=
    Idempotence.pair_fundamentalWeight hG hi hν D a v
  have hAnn : y ∈ corootAnnihilator i D S := by
    rw [mem_corootAnnihilator]
    intro β hβ
    change pair T y (D.realCoroot β) = 0
    have hne : α ≠ β.1 := fun h => hαQ (h.symm ▸ hS hβ)
    rw [hyv, ArthurRelative.weight_coroot hG hi D hν Set.Subset.rfl hα β (hSQ (hS hβ)),
      ite_eq_right hne]
  let L := Standard.leviHom i ν S
  let hL := Standard.isRepresentedBy_leviHom i ν S
  let t := standardLeviTorusFactor i ν S hL
  have ht : t ≫ L = i := standardLeviTorusFactor_comp i ν S hL
  have hrange := standardLeviCharacterAnnihilator F G hG T i hi ν hν S (hS.trans hSQ) _ L
    (Standard.isClosedSubgroup_leviHom i ν S) hL t ht D
  obtain ⟨v, hv⟩ := hrange.symm ▸ hAnn
  have hlt : t ≫ Standard.leviToParabolic i ν S = torusToParabolic F i ν S := by
    apply (Standard.isRepresentedBy_parabolicHom i ν S).hom_ext
    rw [Category.assoc, Standard.leviToParabolic_comp, ht, torusToParabolic_comp]
  let x' := rationalCharacterRestrictReal π v
  have hx' : restrictToTorus F i ν S x' = y := by
    change rationalCharacterRestrictReal (torusToParabolic F i ν S)
      (rationalCharacterRestrictReal π v) = y
    rw [rationalCharacterRestrictReal_comp_apply, ← hlt, Category.assoc, hπ, Category.comp_id, hv]
  obtain ⟨x, hx⟩ := (realWeylParameter_bijective hlJ hlS π hπ hw).surjective x'
  refine ⟨x, ?_, ?_⟩
  · have hroot := restrictToTorus_realWeylParameter_sub_mem hG hi hν hJ (hS.trans hSQ) π hπ hw x
    rw [hx, hx'] at hroot
    have hy : y ∈ relativeRootSpanReal i := (Idempotence.isRealFundamentalWeight hG hi hν D a).1
    simpa only [sub_sub_cancel] using Submodule.sub_mem (relativeRootSpanReal i) hy hroot
  · rw [hx, realParameterPairing_toCharacterDual, hx', hyv,
      ArthurTruncation.weight_levelProjection_outside hG hi D hν hSQ hα hαQ]
    have hαr := simpleRelativeRoots_subset_relativeRoots i ν hα
    rw [corootVector, dite_eq_left hαr,
      ArthurRelative.weight_coroot hG hi D hν Set.Subset.rfl hα _ hα, ite_eq_left rfl]

/-- The zero set of an individual coroot factor has closed trace and dense complement on the
locus of imaginary parameter pairs with equal central components. -/
theorem mainTermHyperplane_closed_dense :
    LocalTruncatedEisensteinFamilyMainTermHyperplanesStatement := by
  intro F _ _ G _ _ _ T i _ ν hG hi hν D J J' S S' SQ hJ hS hSQ hlJ hlS π hπ π' w c hw c'
    n n' e e' α hα hαQ
  dsimp only
  set H := ArthurRelative.levelProjection hG hi ν D SQ (corootVector D α) with hH
  let Vc := (Fin n → ℝ) × (Fin n' → ℝ)
  let Φ : Vc →ₗ[ℝ] Vstar T :=
    (restrictToTorus F i ν J ∘ₗ e.toLinearMap ∘ₗ LinearMap.fst ℝ _ _) -
      (restrictToTorus F i ν J' ∘ₗ e'.toLinearMap ∘ₗ LinearMap.snd ℝ _ _)
  let Y : Submodule ℝ Vc := (relativeRootSpanReal i).comap Φ
  let Lr : Vc →ₗ[ℝ] ℝ :=
    ((realParameterPairing F (Standard.parabolicScheme i ν S)).flip (toCharacterDual F i ν S H) ∘ₗ
        realWeylParameter (Standard.leviToParabolic i ν J) c π ∘ₗ e.toLinearMap ∘ₗ
          LinearMap.fst ℝ _ _) -
      ((realParameterPairing F (Standard.parabolicScheme i ν S')).flip
          (toCharacterDual F i ν S' H) ∘ₗ
        realWeylParameter (Standard.leviToParabolic i ν J') c' π' ∘ₗ e'.toLinearMap ∘ₗ
          LinearMap.snd ℝ _ _)
  have hfun : ∀ x : Vc,
      complexParameterPairing F (Standard.parabolicScheme i ν S)
          (weylParameter (Standard.leviToParabolic i ν J) c π (imaginaryParameter F _ (e x.1)))
          (toCharacterDual F i ν S H) +
        (starRingEnd ℂ) (complexParameterPairing F (Standard.parabolicScheme i ν S')
          (weylParameter (Standard.leviToParabolic i ν J') c' π'
            (imaginaryParameter F _ (e' x.2)))
          (toCharacterDual F i ν S' H)) = Complex.I * (Lr x : ℂ) := by
    intro x
    rw [weylParameter_imaginaryParameter, weylParameter_imaginaryParameter,
      complexParameterPairing_imaginaryParameter, complexParameterPairing_imaginaryParameter,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [Lr, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearEquiv.coe_coe, Complex.ofReal_sub]
    rw [mul_sub, neg_mul, ← sub_eq_add_neg]
    rfl
  have hzero : {x : Vc |
      complexParameterPairing F (Standard.parabolicScheme i ν S)
          (weylParameter (Standard.leviToParabolic i ν J) c π (imaginaryParameter F _ (e x.1)))
          (toCharacterDual F i ν S H) +
        (starRingEnd ℂ) (complexParameterPairing F (Standard.parabolicScheme i ν S')
          (weylParameter (Standard.leviToParabolic i ν J') c' π'
            (imaginaryParameter F _ (e' x.2)))
          (toCharacterDual F i ν S' H)) = 0} = {x | Lr x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hfun x, mul_eq_zero, Complex.I_ne_zero, false_or,
      Complex.ofReal_eq_zero]
  obtain ⟨x₀, hx₀, hx₀H⟩ := exists_realParameter_pairing_levelProjection_coroot hG hi hν D hJ hS
    hSQ hlJ hlS π hπ hw hα hαQ
  have hy₀ : ((e.symm x₀, 0) : Vc) ∈ Y := by
    change restrictToTorus F i ν J (e (e.symm x₀)) - restrictToTorus F i ν J' (e' 0) ∈
      relativeRootSpanReal i
    rw [LinearEquiv.apply_symm_apply, map_zero, map_zero, sub_zero]
    exact hx₀
  have hLy₀ : Lr (e.symm x₀, 0) ≠ 0 := by
    change realParameterPairing F (Standard.parabolicScheme i ν S)
        (realWeylParameter (Standard.leviToParabolic i ν J) c π (e (e.symm x₀)))
        (toCharacterDual F i ν S H) -
      realParameterPairing F (Standard.parabolicScheme i ν S')
        (realWeylParameter (Standard.leviToParabolic i ν J') c' π' (e' 0))
        (toCharacterDual F i ν S' H) ≠ 0
    simp only [LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply, sub_zero]
    rw [hH, hx₀H]
    exact one_ne_zero
  have hres := subset_closure_diff_ker (Y := Y) Lr (LinearMap.continuous_of_finiteDimensional Lr)
    (Submodule.closed_of_finiteDimensional Y) hy₀ hLy₀
  rw [hzero]
  exact hres

end Coroot

end Langlands.Global
