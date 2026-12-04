import Langlands.Global.AdelicWavePacketCentreCoordinates
import Langlands.Global.AdelicRelativePositiveLog
import Langlands.Global.AdelicLeviQuotientWeightProportionality
import Langlands.Global.AdelicNormOneHaarRightInvariantProof

/-! # Lebesgue coordinates on the split centre and integration over `Γ \ G(𝔸)`

Let `G` be a connected reductive group over a number field `F`, `i : T → G` a maximal split torus
and `c` a basis of `𝔞_G`, the subspace of `𝔞_0` annihilated by all relative roots. Lapid 2011, §2
(p.311), normalizes the Haar measure of `G(𝔸)¹` by `G(𝔸) = G(𝔸)¹ × A_G` and a Haar measure of
`A_G ≅ 𝔞_G`. In the Library this normalization is expressed by a Haar measure `μ₁` of `G(𝔸)¹` and
a section `s : ℝ^m → G(𝔸)` of `H_G` in the coordinates of `c` such that
`∫_{G(𝔸)} f = ∫_{ℝ^m} ∫_{G(𝔸)¹} f(x s(y)) dμ₁(x) dy` for compactly supported continuous `f`
(for instance in `LocalTruncatedEisensteinInnerProductStatement`).

This module turns this normalization into an integration formula on quotients
(`integrable_integral_quotient_iff_normOne`): if `Φ` is a function on `Γ \ G(𝔸)` which, in the
coordinates `g = n b` (`n ∈ G(𝔸)¹`, `b` a positive point of a split component of `G`), is the
product of a function `F(n)` and a weight `θ` of integral `1` in the coordinates `Y(b) ∈ ℝ^m`,
then `∫_{Γ \ G(𝔸)} Φ = ∫_{Γ' \ G(𝔸)¹} F dμ₁`, where `Γ'` is `Γ` regarded in `G(𝔸)¹`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct NNReal ENNReal CompactlySupported

set_option autoImplicit false

namespace Langlands.Global.SplitCentreCoordinates

open GroupScheme RealTorusSpace AdelicGroupPoints PositiveRealTorus RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T A : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {a : A.toGrp ⟶ G}

/-! ### The chart of the positive points of a split component -/

/-- **Coordinates on the positive points of a split component.** For a split component
`a : A → G` of a connected reductive group, factored as `A → T → G` through the maximal split
torus, and a basis `b` of `𝔞_G`, the isomorphism of topological groups `ℝ^m ≅ A(𝔸)^+` that sends
`y` to the positive point whose logarithm is the functional of `∑_r y_r b_r`
(`chart_log`). (The construction is the one of `Langlands.Global.wavePacketCentreCoordinates`
for the canonical split component.) -/
def chart (hG : IsConnectedReductive G) (ha : IsSplitComponent a) (hT : IsSplitTorus T.toGrp)
    (f : A ⟶ T) [Mono (CommGroupScheme.groupHom f).hom.hom.left]
    (hf : CommGroupScheme.groupHom f ≫ i = a)
    {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
    {I : Type} [Fintype I] (e : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) :
    Multiplicative (Fin m → ℝ) ≃ₜ* intrinsicSubgroup F A := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  let L := b.equivFun.symm.trans
    ((ha.cocharacterEquivCentralDirections rootAnnihilatorCentrality hT f hf).symm.trans
      (cocharacterFunctionalEquiv (F := F) ha.1.1.1))
  let ψ := dualCoordinatesContinuousEquiv F A I e
  let l := (L.trans ψ.toLinearEquiv).toContinuousLinearEquiv.trans ψ.symm
  let lₘ : Multiplicative (Fin m → ℝ) ≃ₜ* Multiplicative (RealCharacterDual F A.toGrp) :=
    { toFun := fun y => Multiplicative.ofAdd (l y.toAdd)
      invFun := fun y => Multiplicative.ofAdd (l.symm y.toAdd)
      left_inv := fun y => l.left_inv y.toAdd
      right_inv := fun y => l.right_inv y.toAdd
      map_mul' := fun y y' => l.map_add y.toAdd y'.toAdd
      continuous_toFun := l.continuous
      continuous_invFun := l.symm.continuous }
  exact lₘ.trans (positiveLogEquiv F A I e).symm

omit [LocallyOfFiniteType G.X.hom] in
/-- The logarithm in the maximal split torus of the point `chart(y)` is the functional of the
real cocharacter `∑_r y_r b_r ∈ 𝔞_G`. -/
theorem chart_log (hG : IsConnectedReductive G) (ha : IsSplitComponent a)
    (hT : IsSplitTorus T.toGrp) (f : A ⟶ T) [Mono (CommGroupScheme.groupHom f).hom.hom.left]
    (hf : CommGroupScheme.groupHom f ≫ i = a)
    {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
    {I : Type} [Fintype I] (e : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (y : Fin m → ℝ) :
    characterLog F T.toGrp (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f)
      (chart hG ha hT f hf b e (Multiplicative.ofAdd y)).val) =
      cocharacterFunctional (∑ r, y r • (b r : V T)) := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  let w := (ha.cocharacterEquivCentralDirections rootAnnihilatorCentrality hT f hf).symm
    (b.equivFun.symm y)
  have hlog : characterLog F A.toGrp (chart hG ha hT f hf b e (Multiplicative.ofAdd y)).val =
      cocharacterFunctional w := by
    rw [← positiveLogEquiv_apply F A I e]
    simp only [chart, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
    let ψ := dualCoordinatesContinuousEquiv F A I e
    change ψ.symm (ψ (cocharacterFunctionalEquiv (F := F) ha.1.1.1 w)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, cocharacterFunctionalEquiv_apply]
  rw [characterLog_map, hlog, ← cocharacterFunctional_cocharacterMapReal]
  congr 1
  calc
    cocharacterMapReal f w = (b.equivFun.symm y : V T) := by
      change (ha.cocharacterEquivCentralDirections rootAnnihilatorCentrality hT f hf w : V T) = _
      rw [show ha.cocharacterEquivCentralDirections rootAnnihilatorCentrality hT f hf w =
        b.equivFun.symm y from LinearEquiv.apply_symm_apply _ _]
    _ = _ := by rw [Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl

/-! ### Central points of `G(𝔸)` in Lebesgue coordinates -/

section CentralPoint

variable (hG : IsConnectedReductive G) (ha : IsSplitComponent a) (hT : IsSplitTorus T.toGrp)
  (f : A ⟶ T) [Mono (CommGroupScheme.groupHom f).hom.hom.left]
  (hf : CommGroupScheme.groupHom f ≫ i = a)
  {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
  {I : Type} [Fintype I] (e : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

/-- The positive point of the split component with coordinates `y ∈ ℝ^m`, as a point of
`G(𝔸)`. -/
def centralPoint (y : Fin m → ℝ) : AdelicGroupPoints F G :=
  positivePointMap F G A a (chart hG ha hT f hf b e (Multiplicative.ofAdd y))

omit [LocallyOfFiniteType G.X.hom] in
theorem continuous_centralPoint : Continuous (centralPoint hG ha hT f hf b e) :=
  (positivePointMap F G A a).continuous.comp
    ((chart hG ha hT f hf b e).continuous.comp continuous_ofAdd)

omit [LocallyOfFiniteType G.X.hom] in
/-- The central points commute with every point of `G(𝔸)`. -/
theorem centralPoint_commute (y : Fin m → ℝ) (g : AdelicGroupPoints F G) :
    Commute (centralPoint hG ha hT f hf b e y) g :=
  positivePointMap_commute F G A a ha.1.2 _ g

omit [LocallyOfFiniteType G.X.hom] in
/-- **The logarithm of a central point.** For a rational character `χ` of `G`,
`log |χ(z(y))| = ⟨χ|_T, ∑_r y_r b_r⟩`. -/
theorem characterLog_centralPoint (y : Fin m → ℝ) (χ : rationalCharacters G) :
    characterLog F G (centralPoint hG ha hT f hf b e y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)) := by
  have hlog := chart_log hG ha hT f hf b e y
  subst hf
  change characterLog F G (map F A.toGrp G (CommGroupScheme.groupHom f ≫ i)
    (chart hG ha hT f rfl b e (Multiplicative.ofAdd y)).val) χ = _
  rw [InducedInnerProductIntegrable.map_comp_apply, characterLog_map, hlog]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
/-- A point of `G(𝔸)` whose logarithm is `χ ↦ ⟨χ|_T, ∑_r y_r b_r⟩` differs from the central point
with coordinates `y` by a point of `G(𝔸)¹`. -/
theorem mul_inv_centralPoint_mem_normOne {g : AdelicGroupPoints F G} {y : Fin m → ℝ}
    (hg : ∀ χ : rationalCharacters G, characterLog F G g χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T))) :
    g * (centralPoint hG ha hT f hf b e y)⁻¹ ∈ normOneSubgroup F G := by
  have hlog : characterLog F G g = characterLog F G (centralPoint hG ha hT f hf b e y) :=
    AddMonoidHom.ext fun χ => (hg χ).trans (characterLog_centralPoint hG ha hT f hf b e y χ).symm
  apply (characterLog_eq_zero_iff F G _).mp
  change characterLogHom F G (g * (centralPoint hG ha hT f hf b e y)⁻¹) = 1
  have h : characterLogHom F G g = characterLogHom F G (centralPoint hG ha hT f hf b e y) :=
    congrArg Multiplicative.ofAdd hlog
  rw [map_mul, map_inv, h, mul_inv_cancel]

end CentralPoint

/-! ### The Haar measure of `G(𝔸)` in the coordinates `G(𝔸)¹ × ℝ^m` -/

section Measure

variable (hG : IsConnectedReductive G) (ha : IsSplitComponent a) (hT : IsSplitTorus T.toGrp)
  (f : A ⟶ T) [Mono (CommGroupScheme.groupHom f).hom.hom.left]
  (hf : CommGroupScheme.groupHom f ≫ i = a)
  {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
  {I : Type} [Fintype I] (e : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hres : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]

/-- The homeomorphism `G(𝔸)¹ × ℝ^m ≅ G(𝔸)`, `(n, y) ↦ n z(y)`. -/
def normOneCentralHomeomorph :
    normOneSubgroup F G × (Fin m → ℝ) ≃ₜ AdelicGroupPoints F G :=
  (Homeomorph.prodComm _ _).trans
    ((((Homeomorph.refl (Fin m → ℝ) : (Fin m → ℝ) ≃ₜ Multiplicative (Fin m → ℝ)).trans
        (chart hG ha hT f hf b e).toHomeomorph).prodCongr (Homeomorph.refl _)).trans
      (normOneDecomposition F G A a hres I e))

omit [LocallyOfFiniteType G.X.hom] in
theorem normOneCentralHomeomorph_apply (z : normOneSubgroup F G × (Fin m → ℝ)) :
    normOneCentralHomeomorph hG ha hT f hf b e hres z =
      (z.1 : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e z.2 :=
  (centralPoint_commute hG ha hT f hf b e z.2 (z.1 : AdelicGroupPoints F G)).eq

/-- The coordinates in `ℝ^m` of the central part of a point of `G(𝔸)`: `Y(n z(y)) = y` for
`n ∈ G(𝔸)¹`. -/
def centralCoordinate (g : AdelicGroupPoints F G) : Fin m → ℝ :=
  ((normOneCentralHomeomorph hG ha hT f hf b e hres).symm g).2

omit [LocallyOfFiniteType G.X.hom] in
theorem continuous_centralCoordinate :
    Continuous (centralCoordinate hG ha hT f hf b e hres) :=
  continuous_snd.comp (normOneCentralHomeomorph hG ha hT f hf b e hres).symm.continuous

omit [LocallyOfFiniteType G.X.hom] in
theorem centralCoordinate_mul_centralPoint (n : normOneSubgroup F G) (y : Fin m → ℝ) :
    centralCoordinate hG ha hT f hf b e hres
      ((n : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e y) = y := by
  unfold centralCoordinate
  rw [← normOneCentralHomeomorph_apply hG ha hT f hf b e hres (n, y),
    Homeomorph.symm_apply_apply]

omit [LocallyOfFiniteType G.X.hom] in
/-- A point of `G(𝔸)` whose logarithm is `χ ↦ ⟨χ|_T, ∑_r y_r b_r⟩` has central coordinates
`y`. -/
theorem centralCoordinate_eq_of_characterLog {g : AdelicGroupPoints F G} {y : Fin m → ℝ}
    (hg : ∀ χ : rationalCharacters G, characterLog F G g χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T))) :
    centralCoordinate hG ha hT f hf b e hres g = y := by
  have hn := mul_inv_centralPoint_mem_normOne hG ha hT f hf b e hg
  have h := centralCoordinate_mul_centralPoint hG ha hT f hf b e hres ⟨_, hn⟩ y
  rwa [inv_mul_cancel_right] at h

include hres in
/-- **The Haar measure of `G(𝔸)` as a product.** Let `μ₁` be a Haar measure of `G(𝔸)¹` and
`s : ℝ^m → G(𝔸)` a function with `log |χ(s(y))| = ⟨χ|_T, ∑_r y_r b_r⟩` for the rational characters
`χ` of `G`, such that `∫_{G(𝔸)} φ = ∫_{ℝ^m} ∫_{G(𝔸)¹} φ(x s(y)) dμ₁(x) dy` for every compactly
supported continuous `φ`. Then the Haar measure of `G(𝔸)` is the image of `μ₁ × dy` under
`(n, y) ↦ n z(y)`, where `z(y)` is the central point with coordinates `y`.

Proof: `s(y) = n_y z(y)` with `n_y ∈ G(𝔸)¹`, and the Haar measure of `G(𝔸)¹` is right invariant,
so the integral formula holds with `z` in place of `s`; the map `(n, y) ↦ n z(y)` is a
homeomorphism, and a measure finite on compact sets is determined by the integrals of the
compactly supported continuous functions. -/
theorem map_normOne_mul_centralPoint (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → AdelicGroupPoints F G)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)))
    (hCc : ∀ φ : C_c(AdelicGroupPoints F G, ℂ),
      ∫ g, φ g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, φ ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ))) :
    Measure.map (fun z : normOneSubgroup F G × (Fin m → ℝ) =>
        (z.1 : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e z.2)
      (μ₁.prod (volume : Measure (Fin m → ℝ))) = Measure.haar := by
  let Ψ := normOneCentralHomeomorph hG ha hT f hf b e hres
  have hΨ : (fun z : normOneSubgroup F G × (Fin m → ℝ) =>
      (z.1 : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e z.2) = Ψ :=
    funext fun z => (normOneCentralHomeomorph_apply hG ha hT f hf b e hres z).symm
  rw [hΨ]
  have : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
    normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have : μ₁.IsMulRightInvariant := by
    have h : μ₁ = ((Measure.haarScalarFactor μ₁ Measure.haar : ℝ≥0) : ℝ≥0∞) •
        (Measure.haar : Measure (normOneSubgroup F G)) := by
      rw [← ENNReal.smul_def]
      exact Measure.isMulLeftInvariant_eq_smul μ₁ Measure.haar
    rw [h]
    infer_instance
  have : IsFiniteMeasureOnCompacts (Measure.map Ψ (μ₁.prod (volume : Measure (Fin m → ℝ)))) :=
    Measure.IsFiniteMeasureOnCompacts.map _ Ψ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hgI : Integrable (g ∘ Ψ) (μ₁.prod (volume : Measure (Fin m → ℝ))) :=
    (g.continuous.comp Ψ.continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.comp_homeomorph Ψ)
  change ∫ x, g x ∂Measure.map Ψ (μ₁.prod (volume : Measure (Fin m → ℝ))) =
    ∫ x, g x ∂(Measure.haar : Measure (AdelicGroupPoints F G))
  rw [integral_map (f := fun x => g x) Ψ.continuous.measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  change ∫ z, (g ∘ Ψ) z ∂(μ₁.prod (volume : Measure (Fin m → ℝ))) = _
  rw [integral_prod_symm _ hgI]
  let gC : C_c(AdelicGroupPoints F G, ℂ) := ⟨⟨fun x => (g x : ℂ),
    Complex.continuous_ofReal.comp g.continuous⟩, g.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hF := hCc gC
  simp only [gC, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
    integral_complex_ofReal] at hF
  have hF' := Complex.ofReal_injective hF
  rw [hF']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hn := mul_inv_centralPoint_mem_normOne hG ha hT f hf b e (hs y)
  let n₀ : normOneSubgroup F G := ⟨_, hn⟩
  have hsy : ∀ x : normOneSubgroup F G, (x : AdelicGroupPoints F G) * s y =
      ((x * n₀ : normOneSubgroup F G) : AdelicGroupPoints F G) *
        centralPoint hG ha hT f hf b e y := by
    intro x
    change _ = (x : AdelicGroupPoints F G) * (s y * (centralPoint hG ha hT f hf b e y)⁻¹) *
      centralPoint hG ha hT f hf b e y
    rw [mul_assoc, inv_mul_cancel_right]
  calc ∫ x, (g ∘ Ψ) (x, y) ∂μ₁
      = ∫ x : normOneSubgroup F G,
          g ((x : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e y) ∂μ₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          congrArg g (normOneCentralHomeomorph_apply hG ha hT f hf b e hres (x, y)))
    _ = ∫ x : normOneSubgroup F G, g (((x * n₀ : normOneSubgroup F G) : AdelicGroupPoints F G) *
          centralPoint hG ha hT f hf b e y) ∂μ₁ :=
        (integral_mul_right_eq_self (fun x : normOneSubgroup F G =>
          g ((x : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e y)) n₀).symm
    _ = ∫ x : normOneSubgroup F G, g ((x : AdelicGroupPoints F G) * s y) ∂μ₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg g (hsy x).symm)

include hres in
/-- **Integration over `Γ \ G(𝔸)` of a function on `G(𝔸)¹` times a central weight.** With `μ₁`
and `s` as in `map_normOne_mul_centralPoint`, let `Γ'` be a discrete subgroup of `G(𝔸)¹`, `Γ` its
image in `G(𝔸)`, and `Φ` a measurable function on `G(𝔸)`, left invariant under `Γ`, such that
`Φ(n z(y)) = F(n) θ(y)` for `n ∈ G(𝔸)¹` and the central points `z(y)`, where `F` is a measurable
function on `G(𝔸)¹`, left invariant under `Γ'`, and `∫ θ = 1`. Then `Φ` is integrable on
`Γ \ G(𝔸)` for the quotient of the Haar measure if and only if `F` is integrable on
`Γ' \ G(𝔸)¹` for the quotient of `μ₁`, and the two integrals are equal. -/
theorem integrable_integral_quotient_iff_normOne (μ₁ : Measure (normOneSubgroup F G))
    [μ₁.IsHaarMeasure] (s : (Fin m → ℝ) → AdelicGroupPoints F G)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)))
    (hCc : ∀ φ : C_c(AdelicGroupPoints F G, ℂ),
      ∫ g, φ g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, φ ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (Γ' : Subgroup (normOneSubgroup F G)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F G)))
    (hΓ : IsDiscrete ((Γ'.map (normOneSubgroup F G).subtype :
      Subgroup (AdelicGroupPoints F G)) : Set (AdelicGroupPoints F G)))
    {Φ : AdelicGroupPoints F G → ℂ} (hΦm : Measurable Φ)
    (hΦinv : ∀ g₀ ∈ Γ'.map (normOneSubgroup F G).subtype, ∀ g, Φ (g₀ * g) = Φ g)
    {Fn : normOneSubgroup F G → ℂ} (hFm : Measurable Fn)
    (hFinv : ∀ g₀ ∈ Γ', ∀ n, Fn (g₀ * n) = Fn n)
    {θ : (Fin m → ℝ) → ℂ} (hθ1 : ∫ y, θ y = 1)
    (hprod : ∀ (n : normOneSubgroup F G) (y : Fin m → ℝ),
      Φ ((n : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e y) = Fn n * θ y) :
    (Integrable (fun q : LeftCosetSpace (Γ'.map (normOneSubgroup F G).subtype) => Φ q.out)
          (LeftCosetSpace.discreteQuotientMeasure _ hΓ
            (Measure.haar : Measure (AdelicGroupPoints F G))) ↔
        Integrable (fun q : LeftCosetSpace Γ' => Fn q.out)
          (LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁)) ∧
      ∫ q : LeftCosetSpace (Γ'.map (normOneSubgroup F G).subtype), Φ q.out
          ∂(LeftCosetSpace.discreteQuotientMeasure _ hΓ
            (Measure.haar : Measure (AdelicGroupPoints F G))) =
        ∫ q : LeftCosetSpace Γ', Fn q.out ∂(LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) := by
  have hMI := map_normOne_mul_centralPoint hG ha hT f hf b e hres μ₁ s hs hCc
  set ζ := μ₁.restrict (LeftCosetSpace.fundamentalDomain Γ' hΓ') with hζdef
  let Ξ : normOneSubgroup F G × (Fin m → ℝ) →
      LeftCosetSpace (Γ'.map (normOneSubgroup F G).subtype) := fun z =>
    LeftCosetSpace.mk (Γ'.map (normOneSubgroup F G).subtype)
      ((z.1 : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e z.2)
  have hΞm : Measurable Ξ :=
    (LeftCosetSpace.measurable_mk (Γ'.map (normOneSubgroup F G).subtype)).comp
      (((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_centralPoint hG ha hT f hf b e).comp continuous_snd)).measurable)
  have hquot : LeftCosetSpace.discreteQuotientMeasure (Γ'.map (normOneSubgroup F G).subtype) hΓ
      (Measure.haar : Measure (AdelicGroupPoints F G)) =
      Measure.map Ξ (ζ.prod (volume : Measure (Fin m → ℝ))) :=
    LeftCosetSpace.discreteQuotientMeasure_map_mul_prod (normOneSubgroup F G).subtype
      Subtype.val_injective measurable_subtype_coe (centralPoint hG ha hT f hf b e)
      (continuous_centralPoint hG ha hT f hf b e).measurable Γ'
      (Γ'.map (normOneSubgroup F G).subtype) hΓ Measure.haar μ₁ volume rfl hMI
      (LeftCosetSpace.measurableSet_fundamentalDomain Γ' hΓ')
      (LeftCosetSpace.fundamentalDomain_unique Γ' hΓ')
  have hBm : Measurable
      (fun q : LeftCosetSpace (Γ'.map (normOneSubgroup F G).subtype) => Φ q.out) :=
    LeftCosetSpace.measurable_out_of_invariant (Γ'.map (normOneSubgroup F G).subtype) hΦm hΦinv
  have hpull : ∀ z : normOneSubgroup F G × (Fin m → ℝ), Φ (Ξ z).out = Fn z.1 * θ z.2 :=
    fun z => by
      change Φ (LeftCosetSpace.mk (Γ'.map (normOneSubgroup F G).subtype) _).out = _
      rw [LeftCosetSpace.out_mk_of_invariant (Γ'.map (normOneSubgroup F G).subtype) Φ hΦinv, hprod]
  have hθi : Integrable θ := by
    by_contra h
    rw [integral_undef h] at hθ1
    exact zero_ne_one hθ1
  have hFq : ∀ n : normOneSubgroup F G, Fn (LeftCosetSpace.mk Γ' n).out = Fn n :=
    fun n => LeftCosetSpace.out_mk_of_invariant Γ' Fn hFinv n
  have hFqm : Measurable (fun q : LeftCosetSpace Γ' => Fn q.out) :=
    LeftCosetSpace.measurable_out_of_invariant Γ' hFm hFinv
  have hmp : MeasurePreserving (LeftCosetSpace.mk Γ') ζ
      (LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) :=
    ⟨LeftCosetSpace.measurable_mk Γ', rfl⟩
  have hζ1 : Integrable (fun q : LeftCosetSpace Γ' => Fn q.out)
      (LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) ↔ Integrable Fn ζ := by
    rw [← hmp.integrable_comp hFqm.aestronglyMeasurable]
    exact integrable_congr (Filter.Eventually.of_forall hFq)
  have hζ2 : ∫ q : LeftCosetSpace Γ', Fn q.out
      ∂(LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) = ∫ n, Fn n ∂ζ := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hFqm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hFq)
  have hprodint : Integrable (fun z : normOneSubgroup F G × (Fin m → ℝ) => Fn z.1 * θ z.2)
      (ζ.prod (volume : Measure (Fin m → ℝ))) ↔ Integrable Fn ζ := by
    constructor
    · intro h
      refine InducedInnerProductIntegrable.integrable_of_integrable_mul_prod ζ volume
        (β := θ) (g := Fn) ?_ (by rw [hθ1]; exact one_ne_zero)
      exact h.congr (Filter.Eventually.of_forall fun z => mul_comm _ _)
    · intro h
      exact h.mul_prod hθi
  constructor
  · rw [hquot, integrable_map_measure hBm.aestronglyMeasurable hΞm.aemeasurable, hζ1,
      ← hprodint]
    exact integrable_congr (Filter.Eventually.of_forall hpull)
  · rw [hquot, integral_map hΞm.aemeasurable hBm.aestronglyMeasurable, hζ2,
      integral_congr_ae (Filter.Eventually.of_forall hpull), integral_prod_mul, hθ1, mul_one]

end Measure

end Langlands.Global.SplitCentreCoordinates
