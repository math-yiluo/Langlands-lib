import Langlands.Global.AdelicAdjunctionIwasawaUnfold

/-! # Iwasawa integration on the quotient by a discrete subgroup with a smaller Levi part

Let `P = M U` be a parabolic subgroup of `G` over a number field, `K` a compact subgroup of
`G(𝔸)` and `μ_M` a Haar measure of `M(𝔸)` compatible with the Haar measure of `G(𝔸)` for the
Iwasawa decomposition (`IsIwasawaCompatibleMeasure`). The module
`Langlands.Global.AdelicAdjunctionIwasawaMeasure` writes the quotient measure of `Γ \ G(𝔸)` in
Iwasawa coordinates for the discrete subgroups `Γ ⊆ P(F)` containing `M(F)`. This module proves
the same formula for a discrete subgroup `Γ ⊆ P(F)` whose projection to `M` lies in a subgroup
`Γ_M` of `M(F)` contained in `Γ` (`map_iwasawaDiscreteProduct_of_leviSubgroup`), by the same
proof.

The case of interest is `Γ = R(F)` for a parabolic subgroup `R ⊆ P`, with `Γ_M = (R ∩ M)(F)`,
which equals `M(F)` for `R = P`: the factorization of `I_Q` through the Levi integral (Lapid
2011, §7, p.324) integrates over `R(F) \ G(𝔸)¹` in the Iwasawa coordinates of a parabolic
subgroup `Q ⊇ R`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Set
open scoped CategoryTheory.MonObj ENNReal NNReal CompactlySupported

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme EisensteinConstantTerm
open InducedInnerProductIntegrable (parameterPower_mul continuous_parameterPower)

namespace ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
  [IsClosedImmersion (iU ≫ p).hom.hom.left] (l : M ⟶ P)

local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
local notation "iG" => (ContinuousMonoidHom.toMonoidHom (map F P G p))
local notation "inclM" => (ContinuousMonoidHom.toMonoidHom (map F M P l))
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Pₐ" => AdelicGroupPoints F P
local notation "Mₐ" => AdelicGroupPoints F M
local notation "Uₐ" => AdelicGroupPoints F U

variable [IsIso (subgroupMultiplication l iU)]
  (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)

set_option quotPrecheck false in
local notation "proj" => (ContinuousMonoidHom.toMonoidHom (map F P M (leviRetraction l iU hU.1.isNormal)))

/-- The Levi projection is a retraction of the inclusion of the Levi component. (This reproduces
a private lemma of `Langlands.Global.AdelicAdjunctionIwasawaMeasure`.) -/
private theorem proj_inclM' (m : Mₐ) : proj (inclM m) = m := by
  change map F P M (leviRetraction l iU hU.1.isNormal) (map F M P l m) = m
  rw [← map_comp_apply_of_hom l, levi_comp_leviRetraction]
  rfl

/-- The kernel of the Levi projection is the adelic radical. (This reproduces a private lemma of
`Langlands.Global.AdelicAdjunctionIwasawaMeasure`.) -/
private theorem proj_eq_one_iff' (x : Pₐ) :
    proj x = 1 ↔ ∃ n : N, radicalInclusion p iU n = x := by
  refine (comp_leviRetraction_eq_one_iff l iU hU.1.isNormal x).trans ?_
  constructor
  · rintro ⟨u, rfl⟩
    let v := rangeEquiv F (iU ≫ p) (isClosedEmbedding_map F U G (iU ≫ p)).isEmbedding
    refine ⟨v u, ?_⟩
    change map F U P iU (v.symm (v u)) = _
    exact congrArg (map F U P iU) (v.symm_apply_apply (show Uₐ from u))
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩

variable (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]

local notation "dμM" => (Measure.withDensity μM
  (fun m => ENNReal.ofReal (inverseModulus l m)))

/-- Left translation by a rational point of the Levi component preserves the Levi measure with
the Iwasawa density. (This reproduces a private lemma of
`Langlands.Global.AdelicAdjunctionIwasawaMeasure`.) -/
private theorem measurePreserving_inverseModulus_mul_left' (d : RationalGroupPoints F M) :
    MeasurePreserving (fun m => rational F M d * m) dμM dμM := by
  let t := (Homeomorph.mulLeft (rational F M d)).toMeasurableEquiv
  have ht : MeasurePreserving t μM μM := measurePreserving_mul_left μM _
  have hme : Measurable (fun m : Mₐ => ENNReal.ofReal (inverseModulus l m)) :=
    ENNReal.measurable_ofReal.comp (continuous_inverseModulus l).measurable
  refine ⟨ht.measurable, ?_⟩
  ext S hS
  change Measure.map t dμM S = dμM S
  rw [Measure.map_apply ht.measurable hS, withDensity_apply _ (ht.measurable hS), withDensity_apply _ hS,
    ← ht.setLIntegral_comp_preimage_emb t.measurableEmbedding
      (fun m => ENNReal.ofReal (inverseModulus l m)) S]
  exact lintegral_congr (fun m => congrArg ENNReal.ofReal
    (inverseModulus_rational_mul l d m).symm)

local notation "S" => (SubgroupFunctor.range (iU ≫ p))

variable [hN : IsClosed (AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range (iU ≫ p)) : Set (AdelicGroupPoints F G))]

local instance : LocallyCompactSpace N := hN.locallyCompactSpace
local instance : PolishSpace N := hN.polishSpace
local notation "μN" => (AdelicSubgroupPoints.normalizedHaarMeasure F G S)

/-- Conjugation by a rational point of the parabolic subgroup preserves the normalized Haar
measure of the adelic radical. (This reproduces a private lemma of
`Langlands.Global.AdelicAdjunctionIwasawaMeasure`.) -/
private theorem measurePreserving_radicalConj' (d : RationalGroupPoints F P) :
    MeasurePreserving (conjAdelic p iU hU.1.isNormal (rational F P d)) μN μN := by
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G S) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU ≫ p)
      hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G S
  let hΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G S
  let : Countable Γ := LeftCosetSpace.countable_of_isDiscrete Γ hΓ
  let : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure Γ hΓ) :=
    AdelicSubgroupPoints.rationalQuotientHaarMeasure_isFiniteMeasure F G S
  exact measurePreserving_of_preserves Γ (LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ)
    (LeftCosetSpace.fundamentalDomain_unique Γ hΓ) _
    (conjAdelic_mem_rationalSubgroup_iff p iU hU.1.isNormal d) Measure.haar
    (LeftCosetSpace.haar_fundamentalDomain_ne_zero Γ hΓ)
    (LeftCosetSpace.haar_fundamentalDomain_ne_top Γ hΓ) _

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "μK" => (compactHaarProbability F G K hKc)

/-- The measure on the adelic parabolic subgroup in radical and Levi coordinates. -/
private def parabolicMeasure' : Measure Pₐ :=
  Measure.map (coordinates p iU l hU) (Measure.prod μN dμM)

/-- Left translation by a rational point of the parabolic subgroup preserves the measure in
radical and Levi coordinates. (This reproduces a private lemma of
`Langlands.Global.AdelicAdjunctionIwasawaMeasure`.) -/
private theorem measurePreserving_parabolicMeasure_rational_mul' (d : RationalGroupPoints F P) :
    MeasurePreserving (fun x : Pₐ => rational F P d * x)
      (parabolicMeasure' p iU l hU μM) (parabolicMeasure' p iU l hU μM) := by
  let e := coordinates p iU l hU
  let x₀ := e.symm (rational F P d)
  let dM := P.affinePointsTarget (leviRetraction l iU hU.1.isNormal) _ d
  have hm₀ : x₀.2 = rational F M dM := by
    rw [← proj_coordinates p iU l hU x₀, show e x₀ = rational F P d from e.apply_symm_apply _,
      show proj (rational F P d) = rational F M dM from map_rational _ d]
  let α := conjAdelic p iU hU.1.isNormal (map F M P l x₀.2)
  have hα : MeasurePreserving α μN μN := by
    change MeasurePreserving (conjAdelic p iU hU.1.isNormal (map F M P l x₀.2)) μN μN
    rw [hm₀, map_rational]
    exact measurePreserving_radicalConj' p iU hU _
  let : (μN).IsMulLeftInvariant := by unfold AdelicSubgroupPoints.normalizedHaarMeasure; infer_instance
  let : SFinite μN := inferInstanceAs (SFinite (AdelicSubgroupPoints.quotientMassNormalizer F G S •
    (Measure.haar : Measure N)))
  let : SFinite dμM := inferInstanceAs (SFinite (Measure.withDensity μM _))
  have htrans : MeasurePreserving (fun x : N × Mₐ => (x₀.1 * α x.1, x₀.2 * x.2))
      (Measure.prod μN dμM) (Measure.prod μN dμM) := by
    rw [show (fun x : N × Mₐ => (x₀.1 * α x.1, x₀.2 * x.2)) =
      Prod.map (fun n => x₀.1 * α n) (fun m => x₀.2 * m) from rfl]
    apply ((measurePreserving_mul_left μN x₀.1).comp hα).prod
    rw [hm₀]
    exact measurePreserving_inverseModulus_mul_left' l μM dM
  have hcomm (x : N × Mₐ) : rational F P d * e x = e (x₀.1 * α x.1, x₀.2 * x.2) := by
    apply (isClosedEmbedding_map F P G p).injective
    rw [← show e x₀ = rational F P d from e.apply_symm_apply _, map_mul]
    change iG (coordinates p iU l hU x₀) * iG (coordinates p iU l hU x) =
      iG (coordinates p iU l hU (x₀.1 * α x.1, x₀.2 * x.2))
    rw [map_coordinates, map_coordinates, map_coordinates]
    simp only [map_mul inclM, map_mul iG]
    change (x₀.1.val * iG (inclM x₀.2)) * (x.1.val * iG (inclM x.2)) =
      x₀.1.val * (iG (inclM x₀.2) * x.1.val * (iG (inclM x₀.2))⁻¹) *
        (iG (inclM x₀.2) * iG (inclM x.2))
    group
  refine ⟨measurable_const_mul _, ?_⟩
  change Measure.map (fun x : Pₐ => rational F P d * x)
    (Measure.map e (Measure.prod μN dμM)) = Measure.map e (Measure.prod μN dμM)
  rw [Measure.map_map (measurable_const_mul _) e.continuous.measurable,
    show (fun x : Pₐ => rational F P d * x) ∘ e =
      e ∘ (fun x : N × Mₐ => (x₀.1 * α x.1, x₀.2 * x.2)) from funext hcomm,
    ← Measure.map_map e.continuous.measurable htrans.measurable, htrans.map_eq]

include hU in
set_option maxHeartbeats 1000000 in
/-- **The quotient measure of `Γ \ G(𝔸)` in Iwasawa coordinates, for a discrete subgroup with
Levi part `Γ_M`.** Let `μ_M` be compatible with the Haar measure of `G(𝔸)` for the Iwasawa
decomposition, `Γ` a subgroup of `G(F)` contained in the image of `P(𝔸)`, and `Γ_M` a discrete
subgroup of `M(𝔸)` whose image lies in `Γ` and which contains the Levi projections of the
elements of `Γ`; let `Δ` be the intersection of `Γ` with the adelic radical `N`. Then the
quotient of the Haar measure on `Γ \ G(𝔸)` is the image under `(n, m, k) ↦ Γ n m k` of the
product of the normalized Haar measure of `N` on the chosen fundamental domain of `Δ`, the measure
`δ_P(m)⁻¹ dμ_M(m)` on the chosen fundamental domain of `Γ_M` in `M(𝔸)`, and the Haar probability
measure of `K`. For `Γ_M = M(F)` this is `map_iwasawaDiscreteProduct`; the proof is the same. -/
theorem map_iwasawaDiscreteProduct_of_leviSubgroup (hμM : IsIwasawaCompatibleMeasure K hKc p iU l μM)
    (Γ : Subgroup Gₐ) (hΓr : Γ ≤ rationalSubgroup F G) (hΓp : Γ ≤ MonoidHom.range iG)
    (ΓM : Subgroup Mₐ) (hΓM : IsDiscrete (ΓM : Set Mₐ))
    (hLevi : ∀ m ∈ ΓM, iG (inclM m) ∈ Γ) (hproj : ∀ x : Pₐ, iG x ∈ Γ → proj x ∈ ΓM)
    (Δ : Subgroup N) (hΔ : ∀ u : N, u ∈ Δ ↔ u.val ∈ Γ) :
    let hΓ := (isDiscrete_rationalSubgroup F G).mono hΓr
    let hΔd := (isDiscrete_rationalSubgroup F G).preimage continuous_subtype_val.continuousOn
      (Subtype.val_injective : Function.Injective (Subtype.val : N → Gₐ))
    let Dn := LeftCosetSpace.fundamentalDomain Δ (hΔd.mono (fun u hu => hΓr ((hΔ u).1 hu)))
    let Dm := LeftCosetSpace.fundamentalDomain ΓM hΓM
    LeftCosetSpace.discreteQuotientMeasure Γ hΓ (Measure.haar : Measure Gₐ) =
      Measure.map (fun z : (N × Mₐ) × K => LeftCosetSpace.mk Γ (z.1.1.val * iG (inclM z.1.2) * z.2.val))
        ((Measure.prod (Measure.restrict μN Dn) (Measure.restrict dμM Dm)).prod μK) := by
  intro hΓ hΔd Dn Dm
  let ΓP := Γ.comap iG
  let e := coordinates p iU l hU
  let ν := parabolicMeasure' p iU l hU μM
  have hΓmap : ΓP.map iG = Γ := Subgroup.map_comap_eq_self hΓp
  have hΔeq : ΓP.comap (radicalInclusion p iU) = Δ := by
    ext u
    change iG (radicalInclusion p iU u) ∈ Γ ↔ u ∈ Δ
    rw [map_radicalInclusion, hΔ]
  have hn : IsDiscrete (ΓP.comap (radicalInclusion p iU) : Set N) := by
    rw [hΔeq]
    exact hΔd.mono (fun u hu => hΓr ((hΔ u).1 hu))
  have hpr : ∀ x ∈ ΓP, proj x ∈ ΓM := fun x hx => hproj x hx
  let D := e '' (Dn ×ˢ Dm)
  have hE : MeasurableSet (Dn ×ˢ Dm) := (LeftCosetSpace.measurableSet_fundamentalDomain _ _).prod
    (LeftCosetSpace.measurableSet_fundamentalDomain _ _)
  have hD : MeasurableSet D := e.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hE
  have huniq : ∀ x : Pₐ, ∃! d : ΓP, (d : Pₐ) * x ∈ D := by
    intro x
    have h := LeftCosetSpace.Semidirect.productFundamentalDomain_unique
      (radicalInclusion p iU) inclM proj (proj_inclM' iU l hU)
      (fun x hx => (proj_eq_one_iff' p iU l hU x).mp hx)
      (fun u => (proj_eq_one_iff' p iU l hU _).mpr ⟨u, rfl⟩)
      (isEmbedding_radicalInclusion p iU) (map F M P l).continuous
      (map F P M (leviRetraction l iU hU.1.isNormal)).continuous ΓP ΓM
      hΓM hLevi hpr hn x
    have hD' : LeftCosetSpace.fundamentalDomain (ΓP.comap (radicalInclusion p iU)) hn = Dn := by
      unfold Dn
      congr
    simpa only [hD', D, Dm, e, coordinates] using h
  let : SFinite μN := inferInstanceAs (SFinite (AdelicSubgroupPoints.quotientMassNormalizer F G S •
    (Measure.haar : Measure N)))
  let : SFinite dμM := inferInstanceAs (SFinite (Measure.withDensity μM _))
  let : SFinite ν := inferInstanceAs (SFinite (Measure.map e (Measure.prod μN dμM)))
  let : SMulInvariantMeasure ΓP Pₐ ν := ⟨fun d T hT => by
    obtain ⟨x, hx⟩ := mem_rationalSubgroup_of_map p d.val (hΓr d.property)
    have hd := measurePreserving_parabolicMeasure_rational_mul' p iU l hU μM x
    change ν ((fun x : Pₐ => d.val * x) ⁻¹' T) = ν T
    simpa only [hx] using hd.measure_preimage hT.nullMeasurableSet⟩
  let mult := fun z : Pₐ × K => iG z.1 * z.2.val
  have hm : Measurable mult := by
    exact ((map F P G p).continuous.comp continuous_fst |>.mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hprod (ω : Measure (N × Mₐ)) : (Measure.map e ω).prod μK =
      Measure.map (Prod.map e (id : K → K)) (ω.prod μK) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ω μK e.continuous.measurable
      (measurable_id (α := K))
  have hpull : Measure.map mult (ν.prod μK) = (Measure.haar : Measure Gₐ) := by
    change Measure.map mult ((Measure.map e (Measure.prod μN dμM)).prod μK) = _
    rw [hprod, Measure.map_map hm (e.continuous.measurable.prodMap measurable_id)]
    have heq : mult ∘ Prod.map e id = fun z : (N × Mₐ) × K => z.1.1.val * iG (inclM z.1.2) * z.2.val := by
      funext z
      exact congrArg (fun y : Gₐ => y * z.2.val) (map_coordinates p iU l hU z.1)
    rw [heq]
    exact map_iwasawaProduct p iU l hU μM hKc hμM
  have hQ := LeftCosetSpace.discreteQuotientMeasure_map_mul_prod iG
    (isClosedEmbedding_map F P G p).injective (map F P G p).continuous.measurable
    (Subtype.val : K → Gₐ) continuous_subtype_val.measurable ΓP Γ hΓ Measure.haar ν μK hΓmap hpull hD huniq
  have hν : ν.restrict D = Measure.map e (Measure.prod (Measure.restrict μN Dn) (Measure.restrict dμM Dm)) := by
    change (Measure.map e (Measure.prod μN dμM)).restrict D = _
    rw [Measure.restrict_map e.continuous.measurable hD,
      show e ⁻¹' D = Dn ×ˢ Dm from e.preimage_image _, ← Measure.prod_restrict]
  rw [hν, hprod] at hQ
  change _ = Measure.map (LeftCosetSpace.mk Γ ∘ mult) _ at hQ
  rw [Measure.map_map ((LeftCosetSpace.measurable_mk _).comp hm)
      (e.continuous.measurable.prodMap measurable_id)] at hQ
  convert hQ using 2
  funext z
  exact congrArg (fun y : Gₐ => LeftCosetSpace.mk Γ (y * z.2.val)) (map_coordinates p iU l hU z.1).symm

include hU in
set_option maxHeartbeats 800000 in
/-- **Integration over `Γ \ G(𝔸)` in Iwasawa coordinates, for functions invariant under the
adelic radical.** With `Γ`, `Γ_M ⊆ M(F)` and `Δ = Γ ∩ N` as in
`map_iwasawaDiscreteProduct_of_leviSubgroup`, suppose that the chosen fundamental domain of `Δ`
in the adelic radical `N` has mass one. Let `f` be a measurable function on `G(𝔸)`, left
invariant under `Γ` and under `N`. Then `f` is integrable on `Γ \ G(𝔸)` for the quotient of the
Haar measure if and only if `(k, m) ↦ δ_P(m)⁻¹ f(m k)` is integrable on `K × Γ_M \ M(𝔸)` for
the product of the Haar probability measure of `K` and the quotient of `μ_M`, and the two
integrals are equal. -/
theorem integrable_integral_quotient_iff_levi
    (hμM : IsIwasawaCompatibleMeasure K hKc p iU l μM)
    (Γ : Subgroup Gₐ) (hΓr : Γ ≤ rationalSubgroup F G) (hΓp : Γ ≤ MonoidHom.range iG)
    (ΓM : Subgroup Mₐ) (hΓM : IsDiscrete (ΓM : Set Mₐ)) (hΓMr : ΓM ≤ rationalSubgroup F M)
    (hLevi : ∀ m ∈ ΓM, iG (inclM m) ∈ Γ) (hproj : ∀ x : Pₐ, iG x ∈ Γ → proj x ∈ ΓM)
    (Δ : Subgroup N) (hΔd : IsDiscrete (Δ : Set N)) (hΔ : ∀ u : N, u ∈ Δ ↔ u.val ∈ Γ)
    (hprob : IsProbabilityMeasure (Measure.restrict μN (LeftCosetSpace.fundamentalDomain Δ hΔd)))
    (f : Gₐ → ℂ) (hf : Measurable f) (hInv : ∀ d ∈ Γ, ∀ g, f (d * g) = f g)
    (hNinv : ∀ (u : N) (g : Gₐ), f (u.val * g) = f g) :
    (Integrable (fun q : LeftCosetSpace Γ => f q.out)
          (LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
            (Measure.haar : Measure Gₐ)) ↔
        Integrable (fun z : K × LeftCosetSpace ΓM =>
            (inverseModulus l z.2.out : ℂ) * f (iG (inclM z.2.out) * z.1.val))
          (Measure.prod μK (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM))) ∧
      ∫ q : LeftCosetSpace Γ, f q.out
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
            (Measure.haar : Measure Gₐ)) =
        ∫ z : K × LeftCosetSpace ΓM,
          (inverseModulus l z.2.out : ℂ) * f (iG (inclM z.2.out) * z.1.val)
          ∂(Measure.prod μK (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)) := by
  have hΓ := (isDiscrete_rationalSubgroup F G).mono hΓr
  let Dn := LeftCosetSpace.fundamentalDomain Δ hΔd
  let Dm := LeftCosetSpace.fundamentalDomain ΓM hΓM
  let d (m : Mₐ) := ENNReal.ofReal (inverseModulus l m)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (continuous_inverseModulus l).measurable
  let ν := ((Measure.prod (Measure.restrict μN Dn) (μM.restrict Dm)).prod μK)
  let νd := (Measure.prod (Measure.restrict μN Dn) ((μM.withDensity d).restrict Dm)).prod μK
  let : SFinite (Measure.restrict μN Dn) := inferInstanceAs (SFinite (Measure.restrict
    (AdelicSubgroupPoints.quotientMassNormalizer F G S • (Measure.haar : Measure N)) Dn))
  let : SFinite (μM.restrict Dm) := inferInstance
  let : SFinite μK := inferInstance
  have hνd : νd = ν.withDensity (fun z : (N × Mₐ) × K => d z.1.2) := by
    dsimp only [νd, ν]
    have hd2 : Measurable (fun z : N × Mₐ => d z.2) := hd.comp measurable_snd
    rw [restrict_withDensity (LeftCosetSpace.measurableSet_fundamentalDomain _ _),
      prod_withDensity_right hd, prod_withDensity_left hd2]
  let T : (N × Mₐ) × K → Gₐ := fun z => z.1.1.val * iG (inclM z.1.2) * z.2.val
  have hT : Continuous T :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      ((map F P G p).continuous.comp ((map F M P l).continuous.comp
        (continuous_snd.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have : SFinite (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM) := by
    unfold LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  have hQ : Measure.map (LeftCosetSpace.mk Γ ∘ T) νd =
      LeftCosetSpace.discreteQuotientMeasure Γ hΓ (Measure.haar : Measure Gₐ) :=
    (map_iwasawaDiscreteProduct_of_leviSubgroup p iU l hU μM hKc hμM Γ hΓr hΓp ΓM hΓM hLevi hproj
      Δ hΔ).symm
  let b : (N × Mₐ) × K → K × LeftCosetSpace ΓM := fun z => (z.2, LeftCosetSpace.mk ΓM z.1.2)
  have hb : MeasurePreserving b ν (Measure.prod μK (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)) := by
    have h1 : MeasurePreserving (Prod.snd : N × Mₐ → Mₐ)
        (Measure.prod (Measure.restrict μN Dn) (μM.restrict Dm)) (μM.restrict Dm) :=
      measurePreserving_snd
    have h2 : MeasurePreserving (LeftCosetSpace.mk ΓM) (μM.restrict Dm)
        (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM) :=
      ⟨LeftCosetSpace.measurable_mk ΓM, rfl⟩
    have h3 := ((h2.comp h1).prod (MeasurePreserving.id μK))
    exact (Measure.measurePreserving_swap).comp h3
  let wt : (N × Mₐ) × K → ℝ := fun z => inverseModulus l z.1.2
  have hwt : Measurable wt := (continuous_inverseModulus l).measurable.comp
    (measurable_snd.comp measurable_fst)
  have hΓmap : MeasurePreserving (LeftCosetSpace.mk Γ ∘ T)
      (ν.withDensity fun z => ENNReal.ofReal (wt z))
      (LeftCosetSpace.discreteQuotientMeasure Γ hΓ (Measure.haar : Measure Gₐ)) :=
    ⟨(LeftCosetSpace.measurable_mk Γ).comp hT.measurable, hνd ▸ hQ⟩
  let B : LeftCosetSpace Γ → ℂ := fun q => f q.out
  have hB : Measurable B := LeftCosetSpace.measurable_out_of_invariant Γ hf hInv
  let W : K → Mₐ → ℂ := fun k m => (inverseModulus l m : ℂ) * f (iG (inclM m) * k.val)
  have hWm : Measurable fun z : K × Mₐ => W z.1 z.2 := by
    refine Measurable.mul ?_ ?_
    · exact Complex.continuous_ofReal.measurable.comp
        ((continuous_inverseModulus l).measurable.comp measurable_snd)
    · refine hf.comp (Measurable.mul ?_ (measurable_subtype_coe.comp measurable_fst))
      exact ((map F P G p).continuous.measurable.comp
        (map F M P l).continuous.measurable).comp measurable_snd
  have hWinv : ∀ k : K, ∀ g₀ ∈ ΓM, ∀ m, W k (g₀ * m) = W k m := by
    intro k g₀ hg₀ m
    obtain ⟨dM, rfl⟩ := hΓMr hg₀
    simp only [W]
    rw [inverseModulus_rational_mul, map_mul, map_mul, mul_assoc, hInv _ (hLevi _ hg₀)]
  let H : K × LeftCosetSpace ΓM → ℂ := fun z => W z.1 z.2.out
  have hH : Measurable H := LeftCosetSpace.measurable_out_of_invariant_prod hΓM W hWm hWinv
  exact integrable_integral_of_weighted_pushforwards ν _ _ _ b wt hwt
    (fun _ => norm_nonneg _) hΓmap hb B H hB hH (fun z => by
      change (inverseModulus l z.1.2 : ℂ) * f (LeftCosetSpace.mk Γ (T z)).out =
        W z.2 (LeftCosetSpace.mk ΓM z.1.2).out
      rw [LeftCosetSpace.out_mk_of_invariant Γ f hInv,
        LeftCosetSpace.out_mk_of_invariant ΓM (W z.2) (hWinv z.2)]
      change _ * f (z.1.1.val * iG (inclM z.1.2) * z.2.val) = _
      rw [mul_assoc, hNinv])

end ParabolicIwasawaMeasure

end Langlands.Global.AdelicGroupPoints
