import Langlands.Covering.KazhdanPatterson.KPWeylInversionMatrixContinuity
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPStarSectionIntegralMajorant
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy
import Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison
import Langlands.Covering.BorelBruhatCosets
import Langlands.Global.AdelicGindikinKarpelevich

/-! # Proof of the holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families

See `KPPlaceSetWhittakerHolomorphyProof.md`.
-/

noncomputable section

set_option autoImplicit false

universe u v w

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Metric Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Global.PrimitiveAdelicHeight
open Langlands.Analysis.SeveralComplex IsDedekindDomain
open Langlands.Global.IwasawaWeightPlaceFactorization Langlands.Global.FiniteCompletionSphericalWeight
open Langlands.Global.AdelicGindikinKarpelevich Langlands.Global.AdelicVectorIntegrability
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

/-! ### The lifted unipotent elements -/

section Lift

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The lift `ñ(X)` of the upper unitriangular matrix `1 + X⁺` projects to `1 + X⁺`. -/
theorem map_borelUnipotentLift (U : UnipotentLiftFamily p s)
    (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    p (borelUnipotentLift U X) = (borelMatrixUpperUnipotent X).val := by
  have h := map_list_prod (upperUnipotent r (Adeles K)).subtype
    (List.ofFn fun j : Fin r => borelColumnUpperUnipotent X j.rev)
  rw [borelColumn_product X] at h
  change _ = (upperUnipotent r (Adeles K)).subtype (borelMatrixUpperUnipotent X)
  rw [h, borelUnipotentLift, map_list_prod, List.map_ofFn, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun j => U.isUnipotentLift _ _))

theorem continuous_borelUnipotentLift [ContinuousMul E] (U : UnipotentLiftFamily p s) :
    Continuous (borelUnipotentLift U) := by
  have hcol (j : Fin r) :
      Continuous fun X : Matrix (Fin r) (Fin r) (Adeles K) => borelColumnLift U X j := by
    refine (U.continuous_lift _).comp (continuous_ofAdd.comp ?_)
    refine continuous_matrix fun i k => ?_
    by_cases hk : (k : ℕ) = 0
    · simp only [borelColumnBlock, Matrix.of_apply, hk, ↓reduceIte]
      exact continuous_id.matrix_elem _ _
    · simp only [borelColumnBlock, Matrix.of_apply, hk, ↓reduceIte]
      exact continuous_const
  unfold borelUnipotentLift
  simp_rw [List.ofFn_eq_map]
  exact continuous_list_prod _ fun j _ => hcol j.rev

end Lift

/-! ### Integrality outside a finite set of places -/

section Integrality

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

theorem isIntegralOutside_mul {S : Finset (Global.FinitePlace K)} {g h : AdelicGL K (m + 1)}
    (hg : IsIntegralOutside S g) (hh : IsIntegralOutside S h) : IsIntegralOutside S (g * h) :=
  fun v hv => by
    rw [finiteComponent_mul]
    exact mul_mem (hg v hv) (hh v hv)

theorem isIntegralOutside_permutation (S : Finset (Global.FinitePlace K))
    (w : Equiv.Perm (Fin (m + 1))) :
    IsIntegralOutside S (permutation (m + 1) (Adeles K) w) := fun v _ => by
  rw [finiteComponent, Langlands.Automorphic.map_permutation]
  exact permutation_mem_integralGL v w

/-- If `n(Y)` is integral at the finite places outside `S`, so are the coordinates `Y`. -/
theorem mem_integralOutside_of_isIntegralOutside {S : Finset (Global.FinitePlace K)}
    {w : Equiv.Perm (Fin (m + 1))} {Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles K}
    (h : IsIntegralOutside S (inversionUnipotentElement w Y)) :
    Y ∈ AdelicCoordinateExhaustion.integralOutside _ S := by
  intro v hv k
  obtain ⟨⟨i, j⟩, hk⟩ := k
  have hij := ((mem_integralGL_iff v).mp (h v hv)).1 i j
  have hlt : i < j := (Finset.mem_filter.mp hk).2.1
  have he : ((inversionUnipotentElement w Y).val i j : Adeles K) = Y ⟨(i, j), hk⟩ := by
    rw [inversionUnipotentElement, borelMatrixUpperUnipotent_entry]
    simp only [hlt, ↓reduceIte, weylInversionMatrix, Matrix.of_apply, hk, ↓reduceDIte]
  rw [finiteComponent_apply, he] at hij
  exact hij

end Integrality

/-! ### The subgroup `G̃_𝔸(S)` -/

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)

/-- The finite places whose image among all places lies in `S`. -/
def finitePlacesOf (S : Finset (KTheory.NumberFieldPlace K)) : Finset (Global.FinitePlace K) :=
  S.preimage Sum.inl Sum.inl_injective.injOn

omit [NumberField K] in
theorem mem_finitePlacesOf {S : Finset (KTheory.NumberFieldPlace K)} {v : Global.FinitePlace K} :
    v ∈ finitePlacesOf S ↔ Sum.inl v ∈ S :=
  Finset.mem_preimage

/-- The projection of an element of `G̃_𝔸(S)` is integral at the finite places outside `S`. -/
theorem isIntegralOutside_of_mem_kpPlaceSetCover (S : Finset (KTheory.NumberFieldPlace K))
    {x : D.cocycle.Extension} (hx : x ∈ kpPlaceSetCover D S) :
    IsIntegralOutside (finitePlacesOf S) (kpNumberFieldAdelicProjection D x) := by
  classical
  have hent : ∀ y ∈ kpPlaceSetCover D S, ∀ v : Global.FinitePlace K, Sum.inl v ∉ S →
      ∀ i j, (finiteComponent v (kpNumberFieldAdelicProjection D y)).val i j ∈
        v.adicCompletionIntegers K := by
    intro y hy v hv i j
    obtain ⟨z, hz, rfl⟩ := hy
    have hzv : z (Sum.inl v) ∈ D.liftedLevel (Sum.inl v) := by
      have h := hz (Sum.inl v)
      simp only [hv, ↓reduceIte] at h
      exact h
    obtain ⟨_, hlevel⟩ := (D.mem_liftedLevel_iff _ _).mp hzv
    have hgen : ∀ g : GeneralLinear (m + 1) (KTheory.placeCompletion K (Sum.inl v)),
        g ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
          (kpNumberFieldTamePlaces (K := K) n) (m + 1) (Sum.inl v) →
        ∀ a b, g.val a b ∈ kpNumberFieldIntegralRings (Sum.inl v) := by
      intro g hg
      unfold adelicTameLinearLevel at hg
      split_ifs at hg with ht
      · exact ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hg).1
      · rw [Subgroup.mem_bot] at hg
        intro a b
        rw [hg, Units.val_one]
        by_cases hab : a = b
        · rw [hab, Matrix.one_apply_eq]
          exact Subring.one_mem _
        · rw [Matrix.one_apply_ne hab]
          exact Subring.zero_mem _
    have hint := hgen _ hlevel
    change finitePlaceCompletionRingEquiv v ((z (Sum.inl v)).right.val i j) ∈ _
    exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v _).trans
      ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v) _).trans
          (mem_kpNumberFieldIntegralRings_iff_norm v _).symm)).mpr (hint i j)
  intro v hv
  have hv' : Sum.inl v ∉ S := fun h => hv (mem_finitePlacesOf.mpr h)
  refine (mem_integralGL_iff v).mpr ⟨hent x hx v hv', ?_⟩
  have hinv : finiteComponent v (kpNumberFieldAdelicProjection D x⁻¹) =
      (finiteComponent v (kpNumberFieldAdelicProjection D x))⁻¹ := by
    rw [map_inv, finiteComponent, finiteComponent, map_inv]
  intro i j
  rw [← hinv]
  exact hent x⁻¹ (inv_mem hx) v hv' i j

end Cover

/-! ### The Gindikin–Karpelevich exponent -/

/-- If `λ + Re ν` is strictly decreasing, the exponent `s = Re ν + λ + ρ` satisfies
`s_i − s_j > j − i` for all `i < j`. -/
theorem sub_lt_of_dominant {m : ℕ} {l : Fin (m + 1) → ℝ} {ν : Fin (m + 1) → ℂ}
    (hν : ∀ i j : Fin (m + 1), j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re)
    {i j : Fin (m + 1)} (hij : i < j) :
    ((j : ℕ) : ℝ) - (i : ℕ) <
      ((fun k => (ν k).re) + fun k => l k + borelRho (m + 1) k) i -
        ((fun k => (ν k).re) + fun k => l k + borelRho (m + 1) k) j := by
  have hanti : StrictAnti fun k : Fin (m + 1) => l k + (ν k).re :=
    Fin.strictAnti_iff_succ_lt.mpr fun k => hν k.castSucc k.succ (by simp)
  have h := hanti hij
  simp only [Pi.add_apply, borelRho] at h ⊢
  linarith

/-! ### Integrability of the Jacquet integrand -/

section Integrability

local instance adelesMeasurableSpace' (K : Type u) [Field K] [NumberField K] :
    MeasurableSpace (Adeles K) := borel _

local instance adelesBorelSpace' (K : Type u) [Field K] [NumberField K] :
    BorelSpace (Adeles K) := ⟨rfl⟩

local instance adelesSecondCountable' (K : Type u) [Field K] [NumberField K] :
    SecondCountableTopology (Adeles K) :=
  adeles_secondCountableTopology K

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

/-- The projection of the point `η s(P)⁻¹ ñ(Y)` at which the Jacquet integrand is evaluated is
`p(η) P⁻¹ n(Y)`. -/
theorem map_jacquetPoint (η : D.cocycle.Extension) (w : Equiv.Perm (Fin (m + 1)))
    (Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles K) :
    letI := D.adelicTopology
    kpNumberFieldAdelicProjection D (η * (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
        borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
          (weylInversionMatrix w Y)) =
      kpNumberFieldAdelicProjection D η * inversionElement w Y := by
  let := D.adelicTopology
  rw [map_mul, map_mul, map_inv, hσ, map_borelUnipotentLift, AdelicGL.rational,
    GroupScheme.GeneralLinear.map_permGL, permGL_eq_permutation, mul_assoc]
  rfl

/-- The coordinates `Y` with `ñ(Y) ∈ G̃_𝔸(S)` are integral at the finite places outside `S`. -/
theorem mem_integralOutside_of_mem_kpPlaceSetCover (S : Finset (KTheory.NumberFieldPlace K))
    (w : Equiv.Perm (Fin (m + 1))) {Y : ↥(permutationInversions (m + 1) w⁻¹) → Adeles K}
    (hY : letI := D.adelicTopology
      borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
        (weylInversionMatrix w Y) ∈ kpPlaceSetCover D S) :
    Y ∈ AdelicCoordinateExhaustion.integralOutside _ (finitePlacesOf S) := by
  let := D.adelicTopology
  have h := isIntegralOutside_of_mem_kpPlaceSetCover D S hY
  rw [map_borelUnipotentLift] at h
  exact mem_integralOutside_of_isIntegralOutside h

/-- **Convergence of the Jacquet integral over `G̃_𝔸(S)`.** For `f ∈ 𝓕_*(ω')` with real exponent
`λ`, `η ∈ H̃_𝔸(S)` and `ν` with `λ + Re ν` strictly decreasing, the Jacquet integrand of the flat
family at `ν` is integrable on the coordinates `Y` with `ñ(Y) ∈ G̃_𝔸(S)`. -/
theorem integrableOn_kpPlaceSetWhittakerIntegrand (μ : Measure (Adeles K)) [μ.IsAddHaarMeasure]
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    {H : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ H)
    (hB : H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) H hB ω'))
    (S : Finset (KTheory.NumberFieldPlace K)) {η : D.cocycle.Extension}
    (hη : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)
    {ν : Fin (m + 1) → ℂ}
    (hν : ∀ i j : Fin (m + 1), j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re) :
    letI := D.adelicTopology
    IntegrableOn (fun Y => flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
        (η * (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
          borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (weylInversionMatrix Fin.revPerm Y)) *
        ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ))
      {Y | borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
        (weylInversionMatrix Fin.revPerm Y) ∈ (kpPlaceSetCover D S : Set D.cocycle.Extension)}
      (Measure.pi fun _ => μ) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let w₀ : Equiv.Perm (Fin (m + 1)) := Fin.revPerm
  let S' := finitePlacesOf S
  obtain ⟨hfc, -⟩ := (mem_borelInducedFunctions p U _ _ ω' f).mp hf
  obtain ⟨M, -, hbound⟩ :=
    kpStarSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hc hB hl hω' hf S'
  have hηB : p η ∈ upperTriangularSubgroup (m + 1) (Adeles K) := by
    obtain ⟨t, ht⟩ := (Subgroup.mem_inf.mp hη).1
    rw [← ht]
    change ((GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t).val).IsUpperTriangular
    rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact Matrix.blockTriangular_diagonal _
  let s : Fin (m + 1) → ℝ := (fun k => (ν k).re) + fun k => l k + borelRho (m + 1) k
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ g, iwasawaWeight K (m + 1) s (p η * g) =
      C * iwasawaWeight K (m + 1) s g :=
    ⟨_, fun g => iwasawaWeight_mul_left K (m + 1) s ⟨p η, hηB⟩ g⟩
  have hTsub : {Y : ↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K |
      borelUnipotentLift U (weylInversionMatrix w₀ Y) ∈
        (kpPlaceSetCover D S : Set D.cocycle.Extension)} ⊆ AdelicCoordinateExhaustion.integralOutside _ S' := fun Y hY =>
    mem_integralOutside_of_mem_kpPlaceSetCover D hOpen hπ hA σ hσ S w₀ hY
  have hGK := integrableOn_iwasawaWeight μ S' (s := s) (w := w₀)
    fun i j hij _ => sub_lt_of_dominant hν hij
  have hηS : IsIntegralOutside S' (p η) :=
    isIntegralOutside_of_mem_kpPlaceSetCover D S (Subgroup.mem_inf.mp hη).2
  have h1 : Continuous fun Y : ↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K =>
      borelUnipotentLift U (weylInversionMatrix w₀ Y) :=
    (continuous_borelUnipotentLift U).comp (continuous_weylInversionMatrix w₀)
  have h2 : Continuous fun Y : ↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K =>
      (ν, η * (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ *
        borelUnipotentLift U (weylInversionMatrix w₀ Y)) :=
    continuous_const.prodMk (continuous_const.mul h1)
  have h3 : Continuous fun Y : ↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K =>
      ((ψ (-simpleRootEntrySum (weylInversionMatrix w₀ Y)) : Circle) : ℂ) :=
    continuous_subtype_val.comp
      (hψ.comp ((continuous_simpleRootEntrySum.comp (continuous_weylInversionMatrix w₀)).neg))
  have hcont : Continuous fun Y : ↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K =>
      flatBorelFamily p f ν (η * (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ *
          borelUnipotentLift U (weylInversionMatrix w₀ Y)) *
        ((ψ (-simpleRootEntrySum (weylInversionMatrix w₀ Y)) : Circle) : ℂ) :=
    ((continuous_flatBorelFamily (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
      hfc).comp h2).mul h3
  refine IntegrableOn.mono_set (Integrable.mono' (hGK.const_mul (M * C))
    hcont.aestronglyMeasurable ((ae_restrict_iff' (AdelicCoordinateExhaustion.measurableSet_integralOutside _)).mpr
      (Eventually.of_forall fun Y hY => ?_))) hTsub
  let e := η * (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ *
    borelUnipotentLift U (weylInversionMatrix w₀ Y)
  have hpe : p e = p η * inversionElement w₀ Y := map_jacquetPoint D hOpen hπ hA σ hσ η w₀ Y
  have hint : IsIntegralOutside S' (p e) := by
    rw [hpe]
    exact isIntegralOutside_mul hηS (isIntegralOutside_inversionElement hY)
  rw [norm_mul, Circle.norm_coe, mul_one, flatBorelFamily_eq_borelIwasawaHeightCharacter, norm_mul,
    norm_borelIwasawaHeightCharacter]
  calc iwasawaWeight K (m + 1) (fun k => (ν k).re) (p e) * ‖f e‖
      ≤ iwasawaWeight K (m + 1) (fun k => (ν k).re) (p e) *
          (M * iwasawaWeight K (m + 1) (fun k => l k + borelRho (m + 1) k) (p e)) :=
        mul_le_mul_of_nonneg_left (hbound e hint)
          (PrimitiveAdelicHeight.iwasawaWeight_pos K (m + 1) _ _).le
    _ = M * iwasawaWeight K (m + 1) s (p e) := by
        rw [iwasawaWeight_add]
        ring
    _ = M * C * iwasawaWeight K (m + 1) s (inversionElement w₀ Y) := by
        rw [hpe, hC]
        ring

end Integrability

/-- The set of `ν` for which `λ + Re ν` is strictly decreasing is open. -/
theorem isOpen_setOf_strictDecreasing {r : ℕ} (l : Fin r → ℝ) :
    IsOpen {ν : Fin r → ℂ | ∀ i j : Fin r, j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} := by
  have h : {ν : Fin r → ℂ | ∀ i j : Fin r, j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} =
      ⋂ i : Fin r, ⋂ j : Fin r,
        {ν : Fin r → ℂ | j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : j.val = i.val + 1
  · simp only [hij, forall_const]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  · simp only [hij, false_implies, Set.ofPred_true, isOpen_univ]

/-! ### Holomorphy -/

section Holomorphy

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

/-- **Holomorphy of the Jacquet integral over `G̃_𝔸(S)`.** For `f ∈ 𝓕_*(ω')` with real exponent
`λ` and `η ∈ H̃_𝔸(S)`, the function `ν ↦ Λ_S(η, f_ν)` is complex differentiable on the set where
`λ + Re ν` is strictly decreasing. -/
theorem differentiableOn_kpPlaceSetWhittakerIntegral
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    {H : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ H)
    (hB : H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) H hB ω'))
    (S : Finset (KTheory.NumberFieldPlace K)) {η : D.cocycle.Extension}
    (hη : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S) :
    DifferentiableOn ℂ
      (fun ν : Fin (m + 1) → ℂ => letI := D.adelicTopology;
        kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (kpPlaceSetCover D S : Set D.cocycle.Extension)
          (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) η)
      {ν : Fin (m + 1) → ℂ | ∀ i j : Fin (m + 1), j.val = i.val + 1 →
        l j + (ν j).re < l i + (ν i).re} := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : μ.IsAddHaarMeasure := hμ.1
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let p := kpNumberFieldAdelicProjection D
  let w₀ : Equiv.Perm (Fin (m + 1)) := Fin.revPerm
  let T := {Y : ↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K |
    borelUnipotentLift U (weylInversionMatrix w₀ Y) ∈
      (kpPlaceSetCover D S : Set D.cocycle.Extension)}
  let G : (Fin (m + 1) → ℂ) → (↥(permutationInversions (m + 1) w₀⁻¹) → Adeles K) → ℂ :=
    fun ν Y => flatBorelFamily p f ν (η * (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ *
        borelUnipotentLift U (weylInversionMatrix w₀ Y)) *
      ((ψ (-simpleRootEntrySum (weylInversionMatrix w₀ Y)) : Circle) : ℂ)
  let W := {ν : Fin (m + 1) → ℂ | ∀ i j : Fin (m + 1), j.val = i.val + 1 →
    l j + (ν j).re < l i + (ν i).re}
  have hint (ν : Fin (m + 1) → ℂ) (hν : ν ∈ W) :
      Integrable (G ν) ((Measure.pi fun _ => μ).restrict T) :=
    integrableOn_kpPlaceSetWhittakerIntegrand D c hOpen hπ hA σ hσ μ hl hc hB hω' ψ hψ hf S hη hν
  show DifferentiableOn ℂ (fun ν => ∫ Y, G ν Y ∂((Measure.pi fun _ => μ).restrict T)) W
  refine differentiableOn_integral_of_locally_integrable_bound _ G
    (fun Y => ((isFlatBorelFamily_flatBorelFamily _ f).differentiable _).mul_const _) ?_
  intro ν₀ hν₀
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp (isOpen_setOf_strictDecreasing l) ν₀ hν₀
  have hδ : 0 < ε' / 2 := by positivity
  have hvert (x : Fin (m + 1) → Bool) : borelBoxVertex ν₀ (ε' / 2) x ∈ W :=
    hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hδ.le x).trans_lt (by linarith)))
  refine ⟨ε' / 2, hδ, fun Y => ∑ x : Fin (m + 1) → Bool, ‖G (borelBoxVertex ν₀ (ε' / 2) x) Y‖,
    integrable_finsetSum _ fun x _ => (hint _ (hvert x)).norm, fun ν hν => ⟨?_, fun Y => ?_⟩⟩
  · exact (hint ν (hball (ball_subset_ball (by linarith) hν))).aestronglyMeasurable
  · simp only [G, norm_mul, Circle.norm_coe, mul_one]
    exact norm_flatBorelFamily_le_sum_vertices _ f ν₀ (abs_re_sub_le_of_mem_ball hν) _

/-- `KPPlaceSetWhittakerHolomorphyProperties` holds for a cover of `GL_{m+1}` and a Haar measure
of covolume one, with `S₀ = ∅`. -/
theorem kpPlaceSetWhittakerHolomorphyProperties_succ [CompactSpace (AdeleQuotient K)]
    (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ) :
    KPPlaceSetWhittakerHolomorphyProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l _ hl H _ hc hB ω' hω' ψ hψ _ _
  exact ⟨∅, fun S _ f hf η hη => differentiableOn_kpPlaceSetWhittakerIntegral D c hOpen hπ hA σ hσ
    μ hμ hl hc hB hω' ψ hψ hf S hη⟩

end Holomorphy

/-- **The holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families.** -/
theorem kpPlaceSetWhittakerHolomorphyStatement : KPPlaceSetWhittakerHolomorphyStatement := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ _ hμ
  rcases r with _ | m
  · intro ω l _ _ H _ hc' hB ω' _ ψ _ _ _
    exact ⟨∅, fun S _ f _ η _ => differentiable_of_subsingleton.differentiableOn⟩
  · exact kpPlaceSetWhittakerHolomorphyProperties_succ _ c hOpen hπ _ _ _ ε μ hμ

end Langlands.KazhdanPatterson
