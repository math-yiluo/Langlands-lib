import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsStatement
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepReduction
import Langlands.Covering.KazhdanPatterson.PureTensorLocalLaws

/-!
# The relations `(*)` at an added place from the separation of cosets and the kernel sections

This module proves that the separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`
(`KPPlaceSetWhittakerSeparationStatement`) and the vanishing of the residues of pure tensors with a
local factor in the kernel of the long intertwining integral (`KPThetaPlaceKernelSectionsStatement`)
imply the relations `(*)` of Kazhdan and Patterson at an added place
(`KPThetaWhittakerPlaceRelationsStatement`). It proves none of the three statements.

* `borelWhittakerCoefficient_zero_fun`: the Whittaker coefficient of the zero function vanishes.
* `kpPlaceSetWhittakerIntegral_insert_eq_mul_of_update`: the splitting
  `Λ_{S ∪ {p}}(x ι_p(u), f') = Λ_S(x, f) J_p(u)` of the Jacquet integral at an added place `p`,
  for a pure tensor `f` spherical outside `S` and a pure tensor `f'` with the same local factors
  away from `p`; `J_p` is the local Jacquet integral of the factor of `f'` at `p`.
* `kpThetaWhittakerPlaceRelationsProperties_numberField_of_sections` and
  `kpThetaWhittakerPlaceRelationsStatement_of_sections`: the reduction.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)

attribute [local instance] trivialCoefficientAction

universe u v w

section Whittaker

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The Whittaker coefficient of the zero function is zero. -/
theorem borelWhittakerCoefficient_zero_fun (U : UnipotentLiftFamily p s)
    (ψ : AddChar (Adeles K) Circle) : borelWhittakerCoefficient U ψ (0 : E → ℂ) = 0 := by
  unfold borelWhittakerCoefficient
  generalize List.finRange r = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons]
    convert ih using 2
    funext e
    simp only [blockWhittakerAverage,
      Langlands.Covering.GenuineAutomorphic.constantTermIntegrand, Pi.zero_apply, mul_zero,
      MeasureTheory.integral_zero]

end Whittaker

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- **The splitting at an added place with a general local factor.** On a cover `D` as in
`kpPlaceSetWhittakerIntegral_insert_eq_mul`, let `f(coverMap y) = ∏_w Φ_w(y_w)` with `Φ_w = 1` on
the lifted level for `w ∉ S`, and let `f'(coverMap y) = ∏_w Φ'_w(y_w)` with `Φ'_w = Φ_w` for every
`w ≠ p`. Let `x_b` be a family with image `σ(w₀)⁻¹` and component `s_p(w₀)⁻¹` at `p` in the lifted
level, and `x` a family in the lifted level outside `S` whose component at `p` is absorbed by
`Φ'_p` on the left. Then `Λ_{S'}(coverMap x · ι_p(u), f') = Λ_S(coverMap x, f) J_p(u)`, with `J_p`
the local Jacquet integral of `Φ'_p` for `ψ_p = ψ ∘ kpAdeleSingle p` and `μ_p`. -/
theorem kpPlaceSetWhittakerIntegral_insert_eq_mul_of_update [DecidableEq V]
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    (p : HeightOneSpectrum (𝓞 K)) (hp : (Sum.inl p : V) ∈ kpNumberFieldTamePlaces n)
    (μv : @Measure (F (Sum.inl p)) (borel (F (Sum.inl p))))
    (hμv : IsKPPlaceHaar (Sum.inl p) μv) (ψ : AddChar (Adeles K) Circle)
    (hψ : ∀ c ∈ O (Sum.inl p), ψ (kpAdeleSingle (Sum.inl p) c) = 1)
    {S S' : Finset V} (hSt : ∀ w ∉ S, w ∈ kpNumberFieldTamePlaces n)
    (hpS : (Sum.inl p : V) ∉ S) (hS' : ∀ w, w ∈ S' ↔ w = Sum.inl p ∨ w ∈ S)
    (f : D.cocycle.Extension → ℂ) (Φ : ∀ w, (D.localCocycle w).Extension → ℂ)
    (hΦ : ∀ w ∉ S, ∀ k ∈ D.liftedLevel w, Φ w k = 1)
    (hf : ∀ y : D.RestrictedLocalCovers, f (D.coverMap y) = ∏ᶠ w, Φ w (y w))
    (f' : D.cocycle.Extension → ℂ) (Φ' : ∀ w, (D.localCocycle w).Extension → ℂ)
    (hΦ' : ∀ w, w ≠ Sum.inl p → Φ' w = Φ w)
    (hf' : ∀ y : D.RestrictedLocalCovers, f' (D.coverMap y) = ∏ᶠ w, Φ' w (y w))
    (x xb : D.RestrictedLocalCovers)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    (hxbp : xb (Sum.inl p) = (sectionMap (D.localCocycle (Sum.inl p))
      (GroupScheme.GeneralLinear.permGL (F (Sum.inl p)) Fin.revPerm))⁻¹)
    (hxbL : xb (Sum.inl p) ∈ D.liftedLevel (Sum.inl p))
    (hxS : ∀ w ∉ S, x w ∈ D.liftedLevel w)
    (hxp : ∀ g, Φ' (Sum.inl p) (x (Sum.inl p) * g) = Φ' (Sum.inl p) g)
    (u : (D.localCocycle (Sum.inl p)).Extension) :
    letI := D.adelicTopology
    kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D S' : Set D.cocycle.Extension) f'
        (D.coverMap x * D.localEmbedding (Sum.inl p) u) =
      kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (kpPlaceSetCover D S : Set D.cocycle.Extension) f (D.coverMap x) *
        kpLocalJacquetIntegral D hA (Sum.inl p) μv (ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
          (Φ' (Sum.inl p)) u := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have hS'S : ∀ w ∉ S', w ∉ S := fun w hw h => hw ((hS' w).mpr (Or.inr h))
  have hS't : ∀ w ∉ S', w ∈ kpNumberFieldTamePlaces n := fun w hw => hSt w (hS'S w hw)
  have hS'p : ∀ w ∉ S', w ≠ Sum.inl p := fun w hw h => hw ((hS' w).mpr (Or.inl h))
  have hΦ'1 : ∀ w ∉ S', ∀ k ∈ D.liftedLevel w, Φ' w k = 1 := fun w hw k hk => by
    rw [hΦ' w (hS'p w hw)]
    exact hΦ w (hS'S w hw) k hk
  let G : Set (W → Adeles K) :=
    {Y | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S}
  let G' : Set (W → Adeles K) :=
    {Y | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S'}
  let P : (W → Adeles K) → ℂ := fun Y =>
    ∏ᶠ (w) (_ : w ≠ Sum.inl p), Φ w ((x * xb * kpWeylUnipotentFamily D hA Y) w)
  let Ψ : (W → Adeles K) → ℂ := fun Y =>
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
      (Y - fun q => kpAdeleSingle (Sum.inl p) (kpAdeleEval (Sum.inl p) (Y q))))) : Circle) : ℂ)
  let g : (W → Adeles K) → ℂ := fun Y => G'.indicator 1 Y * P Y * Ψ Y
  let h : (W → F (Sum.inl p)) → ℂ := fun c =>
    Φ' (Sum.inl p) (u * (sectionMap (D.localCocycle (Sum.inl p))
        (GroupScheme.GeneralLinear.permGL (F (Sum.inl p)) Fin.revPerm))⁻¹ *
      kpLocalUpperUnipotentLift D hA (Sum.inl p) (weylInversionUnipotent Fin.revPerm c)) *
    (((ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
      (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm c)) : Circle) : ℂ)
  have hG : ∀ Y, Y ∈ G ↔ ∀ w ∉ S, ∀ q, kpAdeleEval w (Y q) ∈ O w :=
    coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hSt
  have hG' : ∀ Y, Y ∈ G' ↔ ∀ w ∉ S', ∀ q, kpAdeleEval w (Y q) ∈ O w :=
    coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hS't
  have hGG' : ∀ Y, Y ∈ G ↔ Y ∈ G' ∧ ∀ q, kpAdeleEval (Sum.inl p) (Y q) ∈ O (Sum.inl p) := by
    intro Y
    rw [hG, hG']
    constructor
    · intro hY
      exact ⟨fun w hw => hY w (hS'S w hw), hY _ hpS⟩
    · rintro ⟨hY, hYp⟩ w hw
      by_cases hwp : w = Sum.inl p
      · subst hwp
        exact hYp
      · exact hY w fun h => ((hS' w).mp h).elim hwp hw
  have hset : ∀ T : Finset V, {Y : W → Adeles K | borelUnipotentLift
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (weylInversionMatrix Fin.revPerm Y) ∈
      (kpPlaceSetCover D T : Set D.cocycle.Extension)} =
      {Y | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D T} := by
    intro T
    ext Y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe,
      borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ]
    rfl
  have hsplit : ∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      Φ (Sum.inl p) (z (Sum.inl p)) * ∏ᶠ (w) (_ : w ≠ Sum.inl p), Φ w (z w) := by
    intro z
    rw [hf, mul_finprod_cond_ne (Sum.inl p)
      (RestrictedProductCocycleData.finite_mulSupport_of_eq_one_off Φ S.finite_toSet hΦ z)]
  have hsplit' : ∀ z : D.RestrictedLocalCovers, f' (D.coverMap z) =
      Φ' (Sum.inl p) (z (Sum.inl p)) * ∏ᶠ (w) (_ : w ≠ Sum.inl p), Φ' w (z w) := by
    intro z
    rw [hf', mul_finprod_cond_ne (Sum.inl p)
      (RestrictedProductCocycleData.finite_mulSupport_of_eq_one_off Φ' S'.finite_toSet hΦ'1 z)]
  have hLeft : D.coverMap x * D.localEmbedding (Sum.inl p) u =
      D.coverMap (x * RestrictedProduct.mulSingle D.liftedLevel (Sum.inl p) u) := by
    rw [map_mul]
    rfl
  have hPx : ∀ Y, ∏ᶠ (w) (_ : w ≠ Sum.inl p),
      Φ' w ((x * RestrictedProduct.mulSingle D.liftedLevel (Sum.inl p) u * xb *
        kpWeylUnipotentFamily D hA Y) w) = P Y := by
    intro Y
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    rw [hΦ' w hw, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
      RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_of_ne _ _ hw, mul_one]
    rfl
  have hΦp : ∀ Y, Φ' (Sum.inl p) ((x * RestrictedProduct.mulSingle D.liftedLevel (Sum.inl p) u *
      xb * kpWeylUnipotentFamily D hA Y) (Sum.inl p)) =
      Φ' (Sum.inl p) (u * (sectionMap (D.localCocycle (Sum.inl p))
        (GroupScheme.GeneralLinear.permGL (F (Sum.inl p)) Fin.revPerm))⁻¹ *
        kpLocalUpperUnipotentLift D hA (Sum.inl p)
          (weylInversionUnipotent Fin.revPerm fun q => kpAdeleEval (Sum.inl p) (Y q))) := by
    intro Y
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
      RestrictedProduct.mulSingle_eq_same, kpWeylUnipotentFamily_apply, hxbp, mul_assoc,
      mul_assoc, hxp, ← mul_assoc]
  have hL : kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (kpPlaceSetCover D S' : Set D.cocycle.Extension) f'
      (D.coverMap x * D.localEmbedding (Sum.inl p) u) =
      ∫ Y, g Y * h (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∂(Measure.pi fun _ => μ) := by
    rw [hLeft, kpPlaceSetWhittakerIntegral_eq_setIntegral, hset S',
      ← integral_indicator (measurableSet_coverMap_kpWeylUnipotentFamily_mem D hA hS't)]
    congr 1
    funext Y
    by_cases hY : Y ∈ G'
    · rw [Set.indicator_of_mem hY, kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ f' _ xb hxb Y,
        hsplit', psi_simpleRootEntrySum_eq_mul ψ (Sum.inl p) Y, hPx, hΦp]
      show _ = G'.indicator 1 Y * P Y * Ψ Y * h _
      rw [Set.indicator_of_mem hY, Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem hY]
      show (0 : ℂ) = G'.indicator 1 Y * P Y * Ψ Y * h _
      rw [Set.indicator_of_notMem hY, zero_mul, zero_mul, zero_mul]
  have hR : kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (kpPlaceSetCover D S : Set D.cocycle.Extension) f (D.coverMap x) =
      ∫ Y, g Y * (Set.univ.pi fun _ => (O (Sum.inl p) : Set (F (Sum.inl p)))).indicator 1
        (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∂(Measure.pi fun _ => μ) := by
    rw [kpPlaceSetWhittakerIntegral_eq_setIntegral, hset S,
      ← integral_indicator (measurableSet_coverMap_kpWeylUnipotentFamily_mem D hA hSt)]
    congr 1
    funext Y
    by_cases hY : Y ∈ G
    · obtain ⟨hY', hYp⟩ := (hGG' Y).mp hY
      have hev : (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∈
          Set.univ.pi fun _ => (O (Sum.inl p) : Set (F (Sum.inl p))) :=
        Set.mem_univ_pi.mpr hYp
      have h1 : Φ (Sum.inl p) ((x * xb * kpWeylUnipotentFamily D hA Y) (Sum.inl p)) = 1 :=
        hΦ _ hpS _ (mul_mem (mul_mem (hxS _ hpS) hxbL)
          (kpWeylUnipotentFamily_apply_mem_liftedLevel D hA hp Y hYp))
      have h2 : (((ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
          (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
            fun q => kpAdeleEval (Sum.inl p) (Y q))) : Circle) : ℂ) = 1 := by
        show ((ψ (kpAdeleSingle (Sum.inl p) (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
            fun q => kpAdeleEval (Sum.inl p) (Y q)))) : Circle) : ℂ) = 1
        rw [hψ _ (neg_mem (simpleRootEntrySum_weylInversionMatrix_mem _ _ _ hYp)), Circle.coe_one]
      rw [Set.indicator_of_mem hY, Set.indicator_of_mem hev, Pi.one_apply, mul_one,
        kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ f x xb hxb Y, hsplit,
        psi_simpleRootEntrySum_eq_mul ψ (Sum.inl p) Y, h1, h2]
      show 1 * P Y * (Ψ Y * 1) = G'.indicator 1 Y * P Y * Ψ Y
      rw [Set.indicator_of_mem hY', Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem hY]
      by_cases hY' : Y ∈ G'
      · have hev : (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∉
            Set.univ.pi fun _ => (O (Sum.inl p) : Set (F (Sum.inl p))) := fun hev =>
          hY ((hGG' Y).mpr ⟨hY', Set.mem_univ_pi.mp hev⟩)
        rw [Set.indicator_of_notMem hev, mul_zero]
      · show (0 : ℂ) = G'.indicator 1 Y * P Y * Ψ Y * _
        rw [Set.indicator_of_notMem hY', zero_mul, zero_mul, zero_mul]
  have hginv : ∀ (Y : W → Adeles K) (b : W → F (Sum.inl p)),
      g (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) = g Y := by
    intro Y b
    have hmem : (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) ∈ G' ↔ Y ∈ G' := by
      rw [hG', hG']
      refine forall₂_congr fun w hw => forall_congr' fun q => ?_
      rw [Pi.add_apply, kpAdeleEval_add_kpAdeleSingle_of_ne _ _ (hS'p w hw)]
    have hP : P (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) = P Y := by
      refine finprod_congr fun w => finprod_congr fun hw => ?_
      rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
        kpWeylUnipotentFamily_add_kpAdeleSingle_apply_of_ne D hA Y b hw]
      rfl
    have hZ : ((Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) - fun q =>
        kpAdeleSingle (Sum.inl p)
          (kpAdeleEval (Sum.inl p) ((Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) q))) =
        Y - fun q => kpAdeleSingle (Sum.inl p) (kpAdeleEval (Sum.inl p) (Y q)) := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply, map_add, kpAdeleEval_kpAdeleSingle_self]
      abel
    have hΨ : Ψ (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) = Ψ Y :=
      congrArg (fun Z => ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) :
        Circle) : ℂ)) hZ
    show G'.indicator 1 _ * P _ * Ψ _ = G'.indicator 1 Y * P Y * Ψ Y
    rw [hP, hΨ]
    by_cases hY : Y ∈ G'
    · rw [Set.indicator_of_mem hY, Set.indicator_of_mem (hmem.mpr hY)]
      rfl
    · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem (mt hmem.mp hY)]
  rw [hL, hR, integral_mul_kpAdeleEval_eq p μ hμ μv hμv g hginv h]
  rfl

end Cover

section NumberField

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "σ₀" =>
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

open Classical in
/-- On the number field cover built from the Hilbert symbol, with an injective central character
`ε` and a covolume-one Haar measure `μ`, the separation of the cosets
(`KPPlaceSetWhittakerSeparationProperties`) and the vanishing of the residues of pure tensors with a
local factor in the kernel of the long intertwining integral
(`KPThetaPlaceKernelSectionsProperties`) imply the relations
`KPThetaWhittakerPlaceRelationsProperties`. -/
theorem kpThetaWhittakerPlaceRelationsProperties_numberField_of_sections
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hsep : KPPlaceSetWhittakerSeparationProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ₀
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ)
    (hker : KPThetaPlaceKernelSectionsProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ₀
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε) :
    KPThetaWhittakerPlaceRelationsProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ₀
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hcH hB ω' hω' ψ hψc hψK hψ
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  let := (D₀).adelicTopology
  obtain ⟨S₁, hS₁⟩ := hsep ω hω H hH hcH hB ω' hω' ψ hψc hψK hψ
  obtain ⟨S₂, hS₂⟩ := hker ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ H hH hcH hB ω' hω'
  obtain ⟨xb, hxb⟩ :=
    (D₀).coverMap_surjective (σ₀ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  have hxbfin : {w | xb w ∉ (D₀).liftedLevel w}.Finite :=
    Filter.eventually_cofinite.mp xb.eventually
  have hψfin := finite_setOf_kpAdeleSingle_ne_one ψ hψc
  have hEfin := kpStarExceptionalPlaces_finite D₀ hH
  refine ⟨S₁ ∪ S₂ ∪ (hEfin.union (hψfin.union hxbfin)).toFinset, ?_⟩
  intro S hS v hvS cS' hcS' μv hμv η hη
  have hS₁S : S₁ ⊆ S := fun w hw => hS (Finset.mem_union_left _ (Finset.mem_union_left _ hw))
  have hS₂S : S₂ ⊆ S := fun w hw => hS (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
  have hnot : ∀ w ∉ S, w ∉ kpStarExceptionalPlaces D₀ H ∧
      (∀ x ∈ kpNumberFieldIntegralRings (K := K) w, ψ (kpAdeleSingle w x) = 1) ∧
      xb w ∈ (D₀).liftedLevel w := by
    intro w hw
    have h0 : w ∉ (hEfin.union (hψfin.union hxbfin)).toFinset :=
      fun h => hw (hS (Finset.mem_union_right _ h))
    rw [Set.Finite.mem_toFinset] at h0
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at h0
    exact ⟨h0.1, h0.2.1, h0.2.2⟩
  have htame : ∀ w ∉ S, w ∈ kpNumberFieldTamePlaces (K := K) n := fun w hw => by
    by_contra h
    exact (hnot w hw).1 (Or.inl h)
  have hLH : ∀ w ∉ S, (D₀).liftedLevel w ⊓ kpLocalTorusPreimage D₀ w ≤ H w := fun w hw => by
    by_contra h
    exact (hnot w hw).1 (Or.inr h)
  rcases v with p | w
  swap
  · exact (htame _ hvS : False).elim
  intro φ hφ hIφ
  -- the separating pure tensor at `S`
  obtain ⟨f₀, hf₀, f, hf, hf₀f, ⟨⟨Φ, hF1, hpureΦ⟩, hlevel⟩, hΛη, hvan⟩ := hS₁ S hS₁S η hη
  have hfne : f ≠ 0 := by
    rintro rfl
    apply hΛη
    simp [kpPlaceSetWhittakerIntegral]
  have hne : ∃ x₀ : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfne
    funext e
    obtain ⟨x₀, rfl⟩ := (D₀).coverMap_surjective e
    exact hall x₀
  -- the pure tensor with the factor `φ` at `p`, and the vanishing of its residue
  obtain ⟨f₀', hf₀', f', hf', hf₀'f', hpure', hlevel', hθ0⟩ :=
    hS₂ S hS₂S (Sum.inl p) hvS f hf hfne Φ hF1 hpureΦ hlevel μv hμv φ hφ hIφ
  obtain ⟨hc1, hc2, hc3⟩ := hcS'
  have hF1' : ∀ w ∉ insert (Sum.inl p) S, ∀ k ∈ (D₀).liftedLevel w,
      Function.update Φ (Sum.inl p) φ w k = 1 := by
    intro w hw k hk
    rw [Function.update_of_ne (fun h => hw (by rw [h]; exact Finset.mem_insert_self _ _))]
    exact hF1 w (fun h => hw (Finset.mem_insert_of_mem h)) k hk
  have hexp := hc3 f₀' hf₀' f' hf' hf₀'f' ⟨_, hF1', hpure'⟩ hlevel'
  rw [hθ0, borelWhittakerCoefficient_zero_fun, Pi.zero_apply] at hexp
  -- the laws of `f` and `f'`
  let Uf := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ₀ hA
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  have hlaw := hf.2.2.2
  have hlaw' := hf'.2.2.2
  obtain ⟨_, _, _, htor, _⟩ :=
    (mem_borelInducedFunctions (kpNumberFieldAdelicProjection D₀) Uf _ _ ω' f).mp hf
  -- the component at `p` of `σ(w₀)⁻¹`
  have hxbright : (xb (Sum.inl p)).right = (GroupScheme.GeneralLinear.permGL
      (placeCompletion K (Sum.inl p)) (Fin.revPerm : Equiv.Perm (Fin r)))⁻¹ := by
    have h := congrArg (fun e : (D₀).cocycle.Extension => e.right (Sum.inl p)) hxb
    simp only [NormalizedTwoCocycle.Extension.inv_right,
      WeilHilbertSymbol.kpNumberFieldAdelicRationalLift_right] at h
    rw [← (D₀).coverMap_right_apply, h, RestrictedProduct.inv_apply, adelicLinearDiagonal_apply,
      GroupScheme.GeneralLinear.map_permGL]
  have hxbL : xb (Sum.inl p) ∈ (D₀).liftedLevel (Sum.inl p) := (hnot _ hvS).2.2
  have hxbp := eq_inv_sectionMap_permGL_of_mem_liftedLevel D₀ (htame _ hvS) _ hxbL hxbright
  -- abbreviations
  let ΛS : (D₀).cocycle.Extension → ℂ := fun y =>
    kpPlaceSetWhittakerIntegral Uf μ ψ (kpPlaceSetCover D₀ S : Set (D₀).cocycle.Extension) f y
  let Λ' : (D₀).cocycle.Extension → ℂ := fun y =>
    kpPlaceSetWhittakerIntegral Uf μ ψ
      (kpPlaceSetCover D₀ (insert (Sum.inl p) S) : Set (D₀).cocycle.Extension) f' y
  let Jφ : ((D₀).localCocycle (Sum.inl p)).Extension → ℂ :=
    kpLocalJacquetIntegral D₀ hA (Sum.inl p) μv (ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p))) φ
  let R : (D₀).cocycle.Extension → ℂ := fun y =>
    ∑ᶠ x : Quotient (QuotientGroup.rightRel
        ((H (Sum.inl p)).subgroupOf (kpLocalTorusPreimage D₀ (Sum.inl p)))),
      cS' (y * (D₀).localEmbedding (Sum.inl p) (Quotient.out x).1) * Jφ (Quotient.out x).1
  -- the splitting at `p`
  have hsplitη : ∀ η' ∈ kpAdelicTorusPreimage D₀ ⊓ kpPlaceSetCover D₀ S,
      ∀ u : ((D₀).localCocycle (Sum.inl p)).Extension,
      Λ' (η' * (D₀).localEmbedding (Sum.inl p) u) = ΛS η' * Jφ u := by
    intro η' hη' u
    obtain ⟨xη, hxηS, rfl⟩ := (mem_kpPlaceSetCover_iff D₀ S η').mp (Subgroup.mem_inf.mp hη').2
    have htorη : ∀ w, xη w ∈ kpLocalTorusPreimage D₀ w :=
      (coverMap_mem_kpAdelicTorusPreimage_iff D₀ xη).mp (Subgroup.mem_inf.mp hη').1
    have hmH : xη (Sum.inl p) ∈ H (Sum.inl p) :=
      hLH _ hvS (Subgroup.mem_inf.mpr ⟨hxηS _ hvS, htorη _⟩)
    have hmem : (D₀).localEmbedding (Sum.inl p) (xη (Sum.inl p)) ∈ kpAdelicLocalProduct D₀ H := by
      refine ⟨RestrictedProduct.mulSingle (D₀).liftedLevel (Sum.inl p) (xη (Sum.inl p)),
        fun w => ?_, rfl⟩
      by_cases hw : w = Sum.inl p
      · subst hw
        rw [RestrictedProduct.mulSingle_eq_same]
        exact hmH
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
        exact (H w).one_mem
    have hlawp := RestrictedProductCocycleData.local_left_law Φ S.finite_toSet hF1 f hpureΦ hne
      (Sum.inl p) (xη (Sum.inl p)) _ (fun e => htor ⟨_, hmem⟩ e)
    have h1 := hlawp 1
    rw [mul_one, hF1 _ hvS _ (hxηS _ hvS), hF1 _ hvS _ (one_mem _), mul_one] at h1
    have hχ1 : (kpLocalSphericalCharacter D₀ H hB ω' (Sum.inl p) ⟨xη (Sum.inl p), hmH⟩ : ℂ) = 1 := by
      rw [coe_kpLocalSphericalCharacter]
      exact h1.symm
    have hxp : ∀ g, Function.update Φ (Sum.inl p) φ (Sum.inl p) (xη (Sum.inl p) * g) =
        Function.update Φ (Sum.inl p) φ (Sum.inl p) g := by
      intro g
      rw [Function.update_self]
      have h := hφ.1 ⟨xη (Sum.inl p), hmH⟩ 1 g (one_mem _)
      rwa [mul_one, hχ1, one_mul] at h
    have hcore := kpPlaceSetWhittakerIntegral_insert_eq_mul_of_update D₀ hA hOpen hπ σ₀
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      μ hμ.1 p (htame _ hvS) μv hμv ψ (hnot _ hvS).2.1 htame hvS (fun w => Finset.mem_insert)
      f Φ hF1 hpureΦ f' (Function.update Φ (Sum.inl p) φ)
      (fun w hw => Function.update_of_ne hw _ _) hpure' xη xb hxb hxbp hxbL hxηS hxp u
    rw [Function.update_self] at hcore
    exact hcore
  -- the inner sums
  have hinner : ∀ η' ∈ kpAdelicTorusPreimage D₀ ⊓ kpPlaceSetCover D₀ S,
      ∑ᶠ x : Quotient (QuotientGroup.rightRel
          ((H (Sum.inl p)).subgroupOf (kpLocalTorusPreimage D₀ (Sum.inl p)))),
        cS' (η' * (D₀).localEmbedding (Sum.inl p) (Quotient.out x).1) *
          Λ' (η' * (D₀).localEmbedding (Sum.inl p) (Quotient.out x).1) = ΛS η' * R η' := by
    intro η' hη'
    have := finite_kpLocalTorusCosets D₀ hH hA (Sum.inl p)
    rw [mul_finsum]
    refine finsum_congr fun x => ?_
    rw [hsplitη η' hη']
    ring
  -- the cosets other than that of `η` do not contribute
  let qη : KPPlaceSetTorusCosets D₀ H S := Quotient.mk'' ⟨η, hη⟩
  have hzero : ∀ q : KPPlaceSetTorusCosets D₀ H S, q ≠ qη → ΛS (Quotient.out q).1 = 0 := by
    intro q hq
    have h := hvan (Quotient.out q).1 (Quotient.out q).2 (fun h' hh' heq => hq (by
      rw [← Quotient.out_eq' q]
      refine (rightRel_subgroupOf_mk_eq_mk ?_).symm
      rw [heq, mul_inv_cancel_right]
      exact hh')) 0
    rwa [flatBorelFamily_zero] at h
  -- the representative of the coset of `η`
  have hP : (η * ((Quotient.out qη).1)⁻¹) ∈ kpAdelicLocalProduct D₀ H ⊓ kpPlaceSetCover D₀ S :=
    rightRel_subgroupOf_mul_inv_out_mem (P := kpAdelicLocalProduct D₀ H ⊓ kpPlaceSetCover D₀ S)
      ⟨η, hη⟩
  let h₀ : kpAdelicLocalProduct D₀ H := ⟨(η * ((Quotient.out qη).1)⁻¹)⁻¹, inv_mem hP.1⟩
  have hh₀S : (h₀ : (D₀).cocycle.Extension) ∈ kpPlaceSetCover D₀ (insert (Sum.inl p) S) :=
    kpPlaceSetCover_mono D₀ (Finset.subset_insert _ S) (inv_mem hP.2)
  have hqη : (Quotient.out qη).1 = (h₀ : (D₀).cocycle.Extension) * η := by
    change _ = (η * ((Quotient.out qη).1)⁻¹)⁻¹ * η
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hcne : (ω' h₀ : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
      ⟨h₀, hB h₀.2⟩ : ℂ) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hsub : kpAdelicTorusPreimage D₀ ⊓ kpPlaceSetCover D₀ S ≤
      kpAdelicTorusPreimage D₀ ⊓ kpPlaceSetCover D₀ (insert (Sum.inl p) S) :=
    inf_le_inf_left _ (kpPlaceSetCover_mono D₀ (Finset.subset_insert _ S))
  have hRη : R (Quotient.out qη).1 =
      ((ω' h₀ : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨h₀, hB h₀.2⟩ : ℂ))⁻¹ *
        R η := by
    have := finite_kpLocalTorusCosets D₀ hH hA (Sum.inl p)
    change ∑ᶠ x, _ = _ * ∑ᶠ x, _
    rw [mul_finsum]
    refine finsum_congr fun x => ?_
    have hmemx : η * (D₀).localEmbedding (Sum.inl p) (Quotient.out x).1 ∈
        kpAdelicTorusPreimage D₀ ⊓ kpPlaceSetCover D₀ (insert (Sum.inl p) S) :=
      Subgroup.mul_mem _ (hsub hη)
        (localEmbedding_mem_kpPlaceSetTorus D₀ (Finset.mem_insert_self _ S) (Quotient.out x).2)
    rw [hqη, mul_assoc, hc2 h₀ _ hh₀S hmemx]
    ring
  have hΛqη : ΛS (Quotient.out qη).1 =
      ((ω' h₀ : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨h₀, hB h₀.2⟩ : ℂ)) *
        ΛS η := by
    change kpPlaceSetWhittakerIntegral _ _ _ _ _ _ = _ * kpPlaceSetWhittakerIntegral _ _ _ _ _ _
    rw [hqη, kpPlaceSetWhittakerIntegral_mul_left _ _ _ _ hlaw h₀ η]
  -- the expansion at `S ∪ {p}`
  have hmain : (0 : ℂ) = ΛS η * R η := by
    rw [hexp]
    refine (finsum_kpPlaceSetTorusCosets_insert D₀ hH hA hvS hLH
      (fun y => cS' y * Λ' y) ?_).trans ?_
    · intro y hy y' hy' hyy
      let h : kpAdelicLocalProduct D₀ H := ⟨y' * y⁻¹, hyy⟩
      have hy'eq : y' = (h : (D₀).cocycle.Extension) * y := by
        change y' = y' * y⁻¹ * y
        rw [inv_mul_cancel_right]
      have hhS : (h : (D₀).cocycle.Extension) ∈ kpPlaceSetCover D₀ (insert (Sum.inl p) S) :=
        (kpPlaceSetCover D₀ _).mul_mem hy'.2 ((kpPlaceSetCover D₀ _).inv_mem hy.2)
      have hne' : (ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
          ⟨h, hB h.2⟩ : ℂ) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
      show cS' y' * Λ' y' = cS' y * Λ' y
      change cS' y' * kpPlaceSetWhittakerIntegral _ _ _ _ _ y' = _
      rw [hy'eq, hc2 h y hhS hy, kpPlaceSetWhittakerIntegral_mul_left _ _ _ _ hlaw' h y]
      field_simp
      rfl
    · refine (finsum_congr fun (q : KPPlaceSetTorusCosets D₀ H S) =>
        hinner (Quotient.out q).1 (Quotient.out q).2).trans ?_
      rw [finsum_eq_single _ qη (fun q hq => by rw [hzero q hq, zero_mul]), hΛqη, hRη]
      field_simp
  have hR0 : R η = 0 := by
    rcases mul_eq_zero.mp hmain.symm with h | h
    · exact absurd h hΛη
    · exact h
  exact hR0

end NumberField

/-- The separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`
(`KPPlaceSetWhittakerSeparationStatement`) and the vanishing of the residues of pure tensors with a
local factor in the kernel of the long intertwining integral (`KPThetaPlaceKernelSectionsStatement`)
imply the relations `(*)` of Kazhdan and Patterson at an added place
(`KPThetaWhittakerPlaceRelationsStatement`). -/
theorem kpThetaWhittakerPlaceRelationsStatement_of_sections
    (hsep : KPPlaceSetWhittakerSeparationStatement.{u})
    (hker : KPThetaPlaceKernelSectionsStatement.{u}) :
    KPThetaWhittakerPlaceRelationsStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerPlaceRelationsProperties_numberField_of_sections hζ c hc ρ hJ s hs hcoeff
    hTor hOpen hπ ε μ hμ (hsep K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ)
    (hker K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
