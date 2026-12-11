import Langlands.Covering.CentralCoverTorusInducingConjugation
import Langlands.Covering.CentralCoverTorusRightTranslation
import Langlands.Covering.KazhdanPatterson.KPCoverBorelContinuationTransport
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSingularDomain
import Langlands.Covering.KazhdanPatterson.KPUniformSphericalContinuation
import Langlands.Covering.KazhdanPatterson.KPSplitTorusLeviBorelConjugacy
import Langlands.Global.AdelicEisensteinFamilyCompactChange

/-!
# Continuation from a conjugate Borel source

Standard Borel continuation on the complement of scaled diagonal differences
transports to a split torus Levi source at the same Iwasawa compact.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Analysis.Meromorphic Langlands.Covering.CentralCover
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 2048

namespace Langlands.KazhdanPatterson

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "fam" => family K r
local notation "B" => kpBorelIndex K r
local notation "PB" => StandardParabolicFamily.P fam B
local notation "MB" => StandardParabolicFamily.M fam B
local notation "pB" => StandardParabolicFamily.p fam B
local notation "lB" => StandardParabolicFamily.l fam B
local notation "UB" => StandardParabolicFamily.U fam B
local notation "iUB" => StandardParabolicFamily.iU fam B
local notation "rB" => StandardParabolicFamily.rootPresentation fam B
local notation "hAB" => kpBorelSplitComponent_isSplitTorus (K := K) (r := r)
local notation "hTB" => kpBorelDiagonal_isSplitTorus (K := K) (r := r)
local notation "eB" => kpBorelParameterEquiv K r
local notation "Pairs" => {q : Fin r × Fin r // q.1 < q.2}

private local instance : LocallyOfFiniteType (G).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance : IsAffine (UB).X.left :=
  isAffine_left_of_isClosedSubgroup K (iUB ≫ pB) (by unfold IsClosedSubgroup; infer_instance)

private local instance
    (I : StandardIndex K G (fam).i (fam).ν) :
    Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

private local instance : Fintype (relativeWeylGroup (fam).i) :=
  let := (fam).connectedReductive.finite_relativeWeylGroup (fam).i (fam).maximalSplit
  Fintype.ofFinite _

variable {P M U : GroupScheme (Spec (CommRingCat.of K))}
  {p : P ⟶ G} {l : M ⟶ P} {A : CommGroupScheme (Spec (CommRingCat.of K))}
  {a : A.toGrp ⟶ M} (Rpr : ParabolicRootPresentation p l a)
  [Mono Rpr.data.i.hom.hom.left] [Fintype (relativeWeylGroup Rpr.data.i)]
  [Mono (CommGroupScheme.groupHom Rpr.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus Rpr.data.T.toGrp)

private theorem kpBorelSource_regularThreshold
    (s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (G).X)
    (eP : PB ≅ P) (k : MB ≅ M)
    (hp : eP.hom ≫ p ≫ ((G).innerIso s).hom = pB)
    (hl : k.hom ≫ l = lB ≫ eP.hom) (T : ℝ) :
    ∃ R : ℝ, ∀ lam, Rpr.IsRegularParameter hA hT R lam →
      (rB).IsRegularParameter hAB hTB T (parameterRestrictIsoEquiv eP lam) := by
  choose β hβ d hd hform using fun q : Pairs =>
    kpCoverBorelRootComparison K r Rpr hA hT s eP k hp hl q.1.1 q.1.2 q.2
  let bound (q : Pairs) := d q * (T / kpBorelRootScale K r ⟨q.1, q.2.ne⟩)
  obtain ⟨R, hR⟩ := (Set.finite_range bound).bddAbove
  refine ⟨R, ?_⟩
  intro lam
  obtain ⟨ν, rfl⟩ := ((eB).trans (parameterRestrictIsoEquiv eP).symm).surjective lam
  intro hreg
  change (rB).IsRegularParameter hAB hTB T
    (parameterRestrictIsoEquiv eP ((parameterRestrictIsoEquiv eP).symm (eB ν)))
  rw [LinearEquiv.apply_symm_apply, kpBorelParameterEquiv_apply, kpBorel_isRegularParameter_iff]
  intro i j hij
  let q : Pairs := ⟨(i, j), hij⟩
  have hRe (par : ComplexCharacterParameter K P) :
      (Rpr.rootFunctional hA hT (β q) par).re =
        Rpr.realRootFunctional hA hT (β q) (parameterRealPart K P par) := by
    induction par using TensorProduct.inductionOn with
    | tmul z χ =>
      rw [ParabolicRootPresentation.rootFunctional_tmul, parameterRealPart_tmul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [show z.re ⊗ₜ[ℤ] χ = z.re • ((1 : ℝ) ⊗ₜ[ℤ] χ) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    | add x y hx hy => simp only [map_add, Complex.add_re, hx, hy]
  have hgt := hreg (β q) (hβ q)
  change R < Rpr.realRootFunctional hA hT (β q)
    (parameterRealPart K P ((parameterRestrictIsoEquiv eP).symm (eB ν))) at hgt
  rw [← hRe, kpBorelParameterEquiv_apply] at hgt
  change R < (Rpr.rootFunctional hA hT (β q)
    (parameterRestrict eP.inv (kpBorelParameter K r ν))).re at hgt
  rw [hform q ν, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re] at hgt
  have h := (mul_lt_mul_iff_right₀ (hd q)).mp
    (show bound q < d q * ((ν i).re - (ν j).re) from (hR ⟨q, rfl⟩).trans_lt hgt)
  rw [mul_comm]
  exact (div_lt_iff₀ (kpBorelRootScale_pos K r ⟨q.1, q.2.ne⟩)).mp h

variable [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsClosedImmersion p.hom.hom.left]
  (iU : U ⟶ P)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints K G} {σ : rationalSubgroup K G →* E}
  {C : Subgroup (AdelicGroupPoints K G)} (hC : IsIwasawaCompact pB C) (hK : IsIwasawaCompact p C)
  (jB : parabolicUnipotentImage K pB iUB →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  {hsmooth : SmoothOfRelativeDimension d (G).X.hom}
  (hcalc : AdelicDifferentialCommutator K G hsmooth)

local notation "ΓB" => parabolicCoverSubgroup σ iUB lB jB

/-- Continuation at the standard Borel for all inducing characters gives
root hyperplane exceptional sets and continuation at the conjugate split torus
Levi source, with the same Iwasawa compact. -/
def KPCoverBorelSourceContinuationStatement (n : ℕ) [NeZero n] : Prop :=
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jB →
  LeviSubgroup.IsGeometricUnipotentRadical iU →
  ∀ (jU : parabolicUnipotentImage K p iU →* E), IsUnipotentLift π σ _ jU →
  (∀ (H₁ : Subgroup E) (χ₁ : H₁ →* ℂˣ), IsCoverTorusInducingCharacter π pB lB σ H₁ χ₁ →
    ∃ (Z₀ : Pairs → Set ℂ), (∀ q, IsClosed (Z₀ q) ∧ IsNowhereDense (Z₀ q)) ∧
      CoverTorusIntertwiningContinuationOn iUB lB rB hAB hTB π σ hC rho hsmooth hcalc H₁ χ₁
        (coverCompactFiniteTorusSections hsmooth hcalc rho π ΓB hC H₁ χ₁)
        (eB '' kpScaledPositiveRootComplement n Z₀)) →
  ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
    ∃ (roots : Finset (characterLattice A)) (Z : characterLattice A → Set ℂ),
      (roots : Set (characterLattice A)) ⊆ Rpr.unipotentRoots ∧
      (∀ β ∈ roots, Rpr.rootFunctional hA hT β ≠ 0 ∧ interior (closure (Z β)) = ∅) ∧
      CoverTorusIntertwiningContinuationOn iU l Rpr hA hT π σ hK rho hsmooth hcalc H χ
        (coverCompactFiniteTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) hK H χ)
        (rootHyperplaneFamilyComplement Rpr hA hT roots Z)

theorem kpCoverBorelSourceContinuation (n : ℕ) [NeZero n] :
    KPCoverBorelSourceContinuationStatement (π := π) (σ := σ) Rpr hA hT iU hC hK jB rho hcalc n := by
  intro hπ hσ hjB hU jU hjU hBorel H χ hχ
  obtain ⟨s, eP, k, hp, hl, hr⟩ :=
    exists_kpBorelConjugate_of_isSplitTorus K r p iU l Rpr.isCompatible.parabolic
      hU Rpr.isCompatible.levi hχ.1
  have hk : k.hom ≫ (l ≫ p) ≫ ((G).innerIso s).hom = lB ≫ pB := by
    simpa only [Category.assoc, hp] using congrArg (fun f => f ≫ p ≫ ((G).innerIso s).hom) hl
  let : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  let : IsAffine U.X.left := isAffine_left_of_isClosedSubgroup K (iU ≫ p)
    (by
      change IsClosedImmersion (iU.hom.hom.left ≫ p.hom.hom.left)
      infer_instance)
  let b := σ (rationalInnerPoint K G s)
  let α := MulAut.conj b
  let H₁ := H.map α.toMonoidHom
  let χ₁ := χ.comp (α.subgroupMap H).symm.toMonoidHom
  let Γ := parabolicCoverSubgroup σ iU l jU
  have hΓ := coverParabolicSubgroupConjugation (π := π) (σ := σ) jU jB s k hr hk
    hU.1.isUnipotent (show LocallyOfFiniteType U.X.hom from have := hU.1.smooth; inferInstance)
    hπ hσ hjU hjB
  obtain ⟨hχ₁, hTranslate⟩ :=
    coverTorusInducingConjugation hsmooth hcalc rho hK hC s eP k hp hl.symm hσ hχ
  obtain ⟨Z₀, hZ₀, hStd⟩ := hBorel H₁ χ₁ hχ₁
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨roots, Z, hRoots, hZ, hPreimage⟩ :=
    kpCoverBorelSingularDomain K r Rpr hA hT s eP k hp hl (n : ℂ) hn Z₀ (fun q => (hZ₀ q).2)
  let paramEquiv := parameterRestrictIsoEquiv eP
  let D := rootHyperplaneFamilyComplement Rpr hA hT roots Z
  have hD : paramEquiv ⁻¹' (eB '' kpScaledPositiveRootComplement n Z₀) = D := by
    apply Set.ext
    intro lam
    obtain ⟨ν, rfl⟩ := ((eB).trans paramEquiv.symm).surjective lam
    change paramEquiv (paramEquiv.symm (eB ν)) ∈ eB '' kpScaledPositiveRootComplement n Z₀ ↔
      paramEquiv.symm (eB ν) ∈ D
    rw [LinearEquiv.apply_symm_apply, (eB).injective.mem_set_image, kpBorelParameterEquiv_apply]
    change (ν ∈ kpScaledPositiveRootComplement n Z₀) ↔
      ν ∈ (fun ν => parameterRestrict eP.inv (kpBorelParameter K r ν)) ⁻¹' D
    rw [hPreimage]
    change (∀ q : Pairs, (n : ℂ) * (ν q.1.1 - ν q.1.2) ∉ Z₀ q) ↔ _
    simp only [Set.mem_ofPred_eq, fun q => (hZ₀ q).1.closure_eq]
  refine ⟨roots, Z, hRoots, hZ, ?_⟩
  intro Q M' V A' _ _ _ q _ iV l' _ a' r' _ _ _
    hA' hT' pr w c hV hmul hpr hw jV hjV hQ H' χ' hχ' x hH hχrel
  let w₁ := w * s⁻¹
  let c₁ := c ≫ k.inv
  let y := σ (rationalInnerPoint K G w₁)
  have hsInv : rationalInnerPoint K G s⁻¹ = (rationalInnerPoint K G s)⁻¹ :=
    Subtype.ext ((G).constantPoint_inv s _)
  have hy : y = x * b⁻¹ := by
    simp only [y, w₁, x, b, rationalInnerPoint_mul, hsInv, map_mul, map_inv]
  have hConj (t : E) : MulAut.conj y (α t) = x * t * x⁻¹ := by
    rw [hy]
    simp only [α, MulAut.conj_apply]
    group
  have hH₁ : H' = H₁.map (MulAut.conj y).toMonoidHom := by
    rw [hH]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨α t, ⟨t, ht, rfl⟩, hConj t⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (hConj t).symm⟩
  have hχrel₁ (t₁ : H₁) (t' : H') (ht' : (t' : E) = y * t₁ * y⁻¹) : χ' t' = χ₁ t₁ := by
    let t := (α.subgroupMap H).symm t₁
    have ht : α (t : E) = (t₁ : E) := congrArg Subtype.val ((α.subgroupMap H).apply_symm_apply t₁)
    apply hχrel t t'
    exact ht'.trans ((congrArg (MulAut.conj y) ht).symm.trans (hConj t))
  have hOps (φ : E → ℂ) :=
    coverIntertwiningConjugateSource (π := π) (σ := σ)
      iU iUB l lB l' c pr s w eP.hom k hp hl.symm hr hw hσ hK hC hQ jV φ
  have hw₁ : IsWeylConjugation pB lB q l' w₁ c₁ := (hOps 0).1
  obtain ⟨MBorel, hMBorel⟩ := hStd Q M' V A' q iV l' a' r' hA' hT' pr w₁ c₁
    hV hmul hpr hw₁ jV hjV hQ H' χ' hχ' hH₁ hχrel₁
  let translate (φ : E → ℂ) (g : E) := φ (b⁻¹ * g)
  let ℓ : ComplexCharacterParameter K P →ₗ[ℂ] ℂ :=
    (Langlands.Global.complexParameterPairingAt (hC.height (π b))).comp (-paramEquiv.toLinearMap)
  have hFactor (lam : ComplexCharacterParameter K P) :
      Complex.exp (ℓ lam) = hC.heightPower (-(paramEquiv lam)) (π b) := rfl
  refine ⟨fun φ lam g => MBorel (translate φ) (paramEquiv lam) g * Complex.exp (ℓ lam), ?_⟩
  intro φ hφ
  have hφB : translate φ ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π ΓB hC H₁ χ₁ := by
    rw [hΓ]
    exact hTranslate Γ (C.comap (ofInfinite K G).toMonoidHom) φ hφ.1 hφ.2
  obtain ⟨⟨hmer, R₀, hR₀⟩, hSmooth⟩ := hMBorel (translate φ) hφB
  obtain ⟨R, hR⟩ := kpBorelSource_regularThreshold Rpr hA hT s eP k hp hl R₀
  refine ⟨⟨fun g => ?_, R, fun lam hlam => ?_⟩, fun lam hlam => ?_⟩
  · change IsMeromorphicInCoordinatesOn _ D
    rw [← hD]
    exact ((hmer g).comp_linearEquiv paramEquiv).mul_exp ℓ
  · funext g
    have hOp :
        intertwiningOperator hC hQ π σ iUB lB iV jV c₁ pr w₁ (translate φ) (paramEquiv lam) g =
          hC.heightPower (paramEquiv lam) (π b) *
            intertwiningOperator hK hQ π σ iU l iV jV c pr w φ lam g :=
      (hOps φ).2 lam g
    change MBorel (translate φ) (paramEquiv lam) g * Complex.exp (ℓ lam) = _
    rw [hR₀ _ (hR _ hlam)]
    change intertwiningOperator hC hQ π σ iUB lB iV jV c₁ pr w₁ (translate φ) (paramEquiv lam) g *
      Complex.exp (ℓ lam) = _
    rw [hOp, mul_right_comm, hFactor, hC.heightPower_mul_neg, one_mul]
  · have hLamDomain : paramEquiv lam ∈ eB '' kpScaledPositiveRootComplement n Z₀ := by
      change lam ∈ paramEquiv ⁻¹' (eB '' kpScaledPositiveRootComplement n Z₀)
      rw [hD]
      exact hlam
    have hScaled := coverSmoothTorusRightTranslation hcalc hQ hQ (fam).connectedReductive hπ
      (parabolicCoverSubgroup σ iV l' jV) H' χ' hχ'.le_parabolicRange _ (hSmooth _ hLamDomain) 1
      (Complex.exp (ℓ lam))
    convert hScaled using 1
    funext g
    rw [mul_one, mul_comm]

end Langlands.KazhdanPatterson
