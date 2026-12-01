import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakDomination
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction

/-! # Integrability of the regularized weak integrand from a Levi domination

This module proves `CommonLeviRegularizedWeakIntegrabilityStatement` (Waldspurger VI.4.1,
proof of (ii), the absolute convergence of the double integrals (7) on printed p. 310) from two
statements: the integrability over the orbit of the weak constant terms
(`OppositeWeakConstantTermIntegrabilityStatement`) and their domination by a Levi weight
(`CommonLeviWeakTermDominationStatement`).

Write `u = m_{P̄'}(u) ū k` with the chosen opposite Iwasawa factorization. The weak term of the
right translate by `u` is `δ_{P̄'}(m_{P̄'}(u))^{1/2}` times the weak term of the section
`ρ(k) v` at `m m_{P̄'}(u)`, and `k` ranges over the compact group `K`, whose translates of `v`
are finitely many. This bounds the regularized integrand by a multiple of
`δ_{P̄'}(m_{P̄'}(u))^{1/2+ε} Φ(m m_{P̄'}(u))`. The weak term is right invariant in `u` under an
open subgroup fixing `v`, which gives measurability on the product from measurability in `ω`.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

section ProductMeasurability

variable {U O : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [MeasurableSpace O] {μU : Measure U} {νO : Measure O}

/-- **Measurability on a product from right invariance.** Let `U` be a separable topological
group and `H` an open subgroup. A function `f` on `U × O` that is invariant under right
translation by `H` in the first variable, and almost everywhere strongly measurable in the
second variable for each value of the first, is almost everywhere strongly measurable for
the product measure. -/
theorem aestronglyMeasurable_prod_of_mul_right_invariant (H : OpenSubgroup U)
    {f : U × O → ℂ} (hinv : ∀ x y, ∀ h ∈ H, f (x * h, y) = f (x, y))
    (hmeas : ∀ x, AEStronglyMeasurable (fun y => f (x, y)) νO) :
    AEStronglyMeasurable f (μU.prod νO) := by
  classical
  have hsep : TopologicalSpace.SeparableSpace (U ⧸ H.toSubgroup) :=
    (QuotientGroup.mk_surjective (s := H.toSubgroup)).denseRange.separableSpace
      QuotientGroup.continuous_mk
  have hcount : Countable (U ⧸ H.toSubgroup) :=
    TopologicalSpace.separableSpace_iff_countable.1 hsep
  let g : U ⧸ H.toSubgroup → O → ℂ := fun c => (hmeas c.out).mk _
  let mU : MeasurableSpace (U ⧸ H.toSubgroup) := ⊤
  have hsingle : @MeasurableSingletonClass (U ⧸ H.toSubgroup) ⊤ :=
    @MeasurableSingletonClass.mk _ ⊤ fun _ => MeasurableSpace.measurableSet_top
  have hG : Measurable fun p : (U ⧸ H.toSubgroup) × O => g p.1 p.2 :=
    measurable_from_prod_countable_right fun c => (hmeas c.out).stronglyMeasurable_mk.measurable
  have hmk : Measurable (QuotientGroup.mk : U → U ⧸ H.toSubgroup) := fun s _ =>
    ((isOpen_discrete s).preimage QuotientGroup.continuous_mk).measurableSet
  have hf' : Measurable fun p : U × O => g (QuotientGroup.mk p.1) p.2 :=
    hG.comp (hmk.prodMap measurable_id)
  refine ⟨fun p : U × O => g (QuotientGroup.mk p.1) p.2, hf'.stronglyMeasurable, ?_⟩
  have hae : ∀ᵐ y ∂νO, ∀ c : U ⧸ H.toSubgroup, f (c.out, y) = g c y :=
    ae_all_iff.2 fun c => (hmeas c.out).ae_eq_mk
  have hsnd : QuasiMeasurePreserving Prod.snd (μU.prod νO) νO :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hsnd.ae hae] with p hp
  obtain ⟨x, y⟩ := p
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H.toSubgroup x
  calc f (x, y) = f (x * h, y) := (hinv x y h h.2).symm
    _ = f ((QuotientGroup.mk x : U ⧸ H.toSubgroup).out, y) := by rw [hh]
    _ = g (QuotientGroup.mk x) y := hp _

end ProductMeasurability

section SmoothTranslates

/-- **Finitely many translates by a compact set.** For a smooth vector `v` of a representation
`σ` of a topological group `G` and a compact subset `K` of `G`, the translates `σ(k) v` with
`k ∈ K` are finitely many: an open subgroup `H` fixes `v`, and `K` meets finitely many cosets
`kH`. -/
theorem finite_image_of_isSmoothVector {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G V) {v : V}
    (hv : IsSmoothVector σ v) {K : Set G} (hK : IsCompact K) :
    ((fun k => σ k v) '' K).Finite := by
  obtain ⟨H, hH⟩ := hv
  have hfix : ∀ h ∈ H.toSubgroup, σ h v = v := fun h hh =>
    (Representation.mem_invariants _ v).1 hH ⟨h, hh⟩
  have hfin : (QuotientGroup.mk '' K : Set (G ⧸ H.toSubgroup)).Finite :=
    (hK.image QuotientGroup.continuous_mk).finite_of_discrete
  refine (hfin.image fun c => σ c.out v).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨QuotientGroup.mk k, ⟨k, hk, rfl⟩, ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H.toSubgroup k
  show σ (QuotientGroup.mk k : G ⧸ H.toSubgroup).out v = σ k v
  rw [hh, map_mul, Module.End.mul_apply, hfix h h.2]

/-- A family of functions, each bounded by a multiple of a nonnegative weight, is bounded by a
single multiple of the weight on a finite set of indices. -/
theorem exists_uniform_bound_of_finite {V I X : Type*} {s : Set V} (hs : s.Finite)
    (B : V → I → X → ℝ) {Φ : X → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    (hB : ∀ Y, ∃ c : ℝ, ∀ ω x, B Y ω x ≤ c * Φ x) :
    ∃ c : ℝ, ∀ Y ∈ s, ∀ ω x, B Y ω x ≤ c * Φ x := by
  classical
  choose c hc using hB
  refine ⟨∑ Y ∈ hs.toFinset, |c Y|, fun Y hY ω x => (hc Y ω x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun Y => |c Y|) (fun _ _ => abs_nonneg _)
      (hs.mem_toFinset.2 hY))) (hΦ x)

end SmoothTranslates

namespace RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

section Iwasawa

variable {q : SemistandardSpectralIndex i} (r : CocharacterPresentation hG q)
  (K : OpenSubgroup (rationalPoints G)) (hFactor : OppositeIwasawaFactorization r K)

/-- The chosen Levi and radical coordinates `(m_{P̄'}(g), ū)` of the parabolic factor of the
opposite Iwasawa factorization `g = m_{P̄'}(g) ū k`. -/
abbrev oppositeIwasawaCoordinates (g : rationalPoints G) :
    (Dynamic.centralizer (Dynamic.inverseCocharacter r.hom)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) ×
      BruhatTits.DynamicUnipotentContainment.unipotentPoints
        (Dynamic.inverseCocharacter r.hom) :=
  sourceIwasawaCoordinates
    (dynamic_isSemidirectDecomposition (Dynamic.inverseCocharacter r.hom)
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (continuous_dynamic_projection F G (Dynamic.inverseCocharacter r.hom)) K hFactor g

/-- The compact factor `k = (m_{P̄'}(g) ū)⁻¹ g` of the opposite Iwasawa factorization. -/
def oppositeIwasawaCompact (g : rationalPoints G) : rationalPoints G :=
  (((oppositeIwasawaCoordinates r K hFactor g).1 : rationalPoints G) *
    ((oppositeIwasawaCoordinates r K hFactor g).2 : rationalPoints G))⁻¹ * g

theorem oppositeIwasawaCompact_mem (g : rationalPoints G) :
    oppositeIwasawaCompact r K hFactor g ∈ K :=
  sourceIwasawaCoordinates_spec _ _ K hFactor g

theorem oppositeIwasawa_eq (g : rationalPoints G) :
    g = ((oppositeIwasawaCoordinates r K hFactor g).1 : rationalPoints G) *
      ((oppositeIwasawaCoordinates r K hFactor g).2 : rationalPoints G) *
        oppositeIwasawaCompact r K hFactor g := by
  rw [oppositeIwasawaCompact, mul_inv_cancel_left]

/-- The half modulus `δ_{Ū'}^{1/2}` at the Levi component of the opposite Iwasawa
factorization is the square root of the opposite Iwasawa modulus. -/
theorem dynamicHalfModulus_oppositeIwasawa (g : rationalPoints G) :
    Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (oppositeIwasawaCoordinates r K hFactor g).1 =
      ((Real.sqrt (oppositeIwasawaModulus r K hFactor g) : ℝ) : ℂ) := by
  unfold Jacquet.dynamicHalfModulus
  rw [Real.coe_sqrt]
  rfl

end Iwasawa

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)

/-- **Invariance of the constant term under the radical**, for the orbit coefficients. For `n`
in the radical `U(χ)(F)` of a dynamic parabolic, the constant term along `P(χ)` of the right
translate of an orbit coefficient by `n` is the constant term of the orbit coefficient. In the
construction of the constant term of a coefficient (Waldspurger, proof of Proposition I.6.2,
printed p. 250) the vector enters only through its image in the Jacquet module, which `n` does
not change. -/
theorem dynamicConstantTerm_componentCoefficient_mul_radical
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta) (Y : Sections t)
    (ω : GlobalForm.OrbitPoint a ha mu t) {n : rationalPoints G}
    (hn : n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints χ) :
    Jacquet.dynamicConstantTerm χ τ (fun x => C.componentCoefficient t Y ω (x * n)) =
      Jacquet.dynamicConstantTerm χ τ (C.componentCoefficient t Y ω) := by
  have := hG.smooth
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have hcover : ∀ g : rationalPoints G, ∃ p ∈ parabolic t.1, ∃ k ∈ ((d t.1).compact : Set _),
      g = p * k := fun g => by
    obtain ⟨p, k, hg⟩ := (d t.1).factorization g
    exact ⟨p, p.property, k, k.property, hg⟩
  let : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact hcover
  obtain ⟨A, rfl⟩ := unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective
    (Model t).normCharacters (rep t) (center t) (central t) (mu t.1) (sq t) ω
  have hX := normalizedInductionFunctor_obj_isAdmissible (decomposition t.1)
    (isClosed_radical t.1) (d t.1).projection_continuous A.val.obj A.val.property.2
  have hrep := congrArg (fun f : LocallyConstant (rationalPoints G) ℂ =>
    (⇑f : rationalPoints G → ℂ))
    (SourcePacket.coefficientMap_representative hG (Model t) (C.presentation t.1) (d t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) Y A)
  refine Jacquet.dynamicConstantTerm_mul_radical χ τ hτ _ hX ?_ hn
  refine (congrArg (fun f : rationalPoints G → ℂ => f ∈ coefficientFunctionSpace
    ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj))
    hrep).mpr ?_
  have hmem := (CompactInduction.range_coefficientMap (decomposition t.1) (isClosed_radical t.1)
    A.val.obj (d t.1).compact (d t.1).isCompact (isClosed_parabolic t.1)
    (d t.1).projection_continuous hcover (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG (Model t) (C.presentation t.1) (d t.1))
    A.val.property.2).le (LinearMap.mem_range_self _ (Y.val A))
  obtain ⟨s, hs⟩ := hmem
  rw [coefficientFunctionSpace_eq_map]
  refine ⟨_, ⟨s, rfl⟩, ?_⟩
  exact (congrArg DFunLike.coe hs).trans rfl

/-- Right translation of an orbit coefficient is the coefficient of the translated section. -/
theorem componentCoefficient_mul_right (t : Theta) (Y : Sections t)
    (ω : GlobalForm.OrbitPoint a ha mu t) (g : rationalPoints G) :
    (⇑(C.componentCoefficient t ((act t) (g, 1) Y) ω) : rationalPoints G → ℂ) =
      fun x => C.componentCoefficient t Y ω (x * g) := by
  funext x
  refine (componentCoefficient_act C t _ Y ω x).trans ?_
  simp only [inv_one, one_mul]

/-- **The weak term of a right translate in coordinates** (Waldspurger VI.4.1, proof of (ii),
p. 310). If `g = m₁ n k` with `m₁` in the Levi `Z(χ⁻¹)(F)` and `n` in the radical
`Ū' = U(χ⁻¹)(F)` of the opposite parabolic `P̄'`, the weak constant term along `P̄'` at `m` of
the right translate by `g` of the orbit coefficient of `v` is `δ_{Ū'}(m₁)^{1/2}` times the weak
constant term of the orbit coefficient of the section `ρ(k) v` at `m m₁`. -/
theorem oppositeWeakConstantTerm_mul_eq_of_eq (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) (v : Sections t) (m : levi q)
    (ω : GlobalForm.OrbitPoint a ha mu t)
    (m₁ : (Dynamic.centralizer (Dynamic.inverseCocharacter (C.presentation q).hom)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    {n : rationalPoints G}
    (hn : n ∈ BruhatTits.DynamicUnipotentContainment.unipotentPoints
      (Dynamic.inverseCocharacter (C.presentation q).hom))
    (k g : rationalPoints G) (hg : g = (m₁ : rationalPoints G) * n * k) :
    oppositeWeakConstantTerm (C.presentation q) τ
        (fun x => C.componentCoefficient t v ω (x * g)) m =
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom) m₁ *
        oppositeWeakConstantTerm (C.presentation q) τ
          (C.componentCoefficient t ((act t) (k, 1) v) ω)
          (m * Subgroup.inclusion (oppositeDynamicLevi_le_levi (C.presentation q)) m₁) := by
  subst hg
  have hP₁ : Jacquet.HasDynamicConstantTerm (Dynamic.inverseCocharacter (C.presentation q).hom) τ
      (fun y => C.componentCoefficient t ((act t) (k, 1) v) ω (y * n)) := by
    have h := hasDynamicConstantTerm_componentCoefficient C
      (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ t
      ((act t) (n, 1) ((act t) (k, 1) v)) ω
    rwa [componentCoefficient_mul_right C t ((act t) (k, 1) v) ω n] at h
  have hfun : (fun x => C.componentCoefficient t v ω (x * ((m₁ : rationalPoints G) * n * k))) =
      fun x => (fun y => C.componentCoefficient t ((act t) (k, 1) v) ω (y * n))
        (((1 : Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter (C.presentation q).hom)) :
            rationalPoints G) * x * (m₁ : rationalPoints G)) := by
    funext x
    show _ = C.componentCoefficient t ((act t) (k, 1) v) ω
      ((((1 : Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter (C.presentation q).hom)) :
          rationalPoints G) * x * (m₁ : rationalPoints G)) * n)
    rw [componentCoefficient_act]
    simp only [inv_one, one_mul, OneMemClass.coe_one, mul_assoc]
  have hrad := dynamicConstantTerm_componentCoefficient_mul_radical C
    (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ t
    ((act t) (k, 1) v) ω hn
  unfold oppositeWeakConstantTerm
  rw [hfun, weakPart_dynamicConstantTerm_translate _ τ hP₁ 1 m₁, hrad,
    dynamicHalfModulus_one, one_mul]
  beta_reduce
  congr 2
  apply Subtype.ext
  simp

/-- **The weak term in Iwasawa coordinates** (Waldspurger VI.4.1, proof of (ii), p. 310).
Write `g = m_{P̄'}(g) ū k` with the chosen opposite Iwasawa factorization. The weak constant
term along `P̄'` at `m` of the right translate by `g` of the orbit coefficient of `v` is
`δ_{Ū'}(m_{P̄'}(g))^{1/2}` times the weak constant term of the orbit coefficient of the section
`ρ(k) v` at `m m_{P̄'}(g)`. -/
theorem oppositeWeakConstantTerm_mul_eq_iwasawa (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) {K : OpenSubgroup (rationalPoints G)}
    (hFactor : OppositeIwasawaFactorization (C.presentation q) K) (v : Sections t)
    (m : levi q) (ω : GlobalForm.OrbitPoint a ha mu t) (g : rationalPoints G) :
    oppositeWeakConstantTerm (C.presentation q) τ
        (fun x => C.componentCoefficient t v ω (x * g)) m =
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          (oppositeIwasawaCoordinates (C.presentation q) K hFactor g).1 *
        oppositeWeakConstantTerm (C.presentation q) τ
          (C.componentCoefficient t
            ((act t) (oppositeIwasawaCompact (C.presentation q) K hFactor g, 1) v) ω)
          (m * oppositeIwasawaLevi (C.presentation q) K hFactor g) :=
  oppositeWeakConstantTerm_mul_eq_of_eq C τ hτ t q v m ω _
    (oppositeIwasawaCoordinates (C.presentation q) K hFactor g).2.2 _ g
    (oppositeIwasawa_eq (C.presentation q) K hFactor g)

/-- The translates `ρ(k) v` of a section by the points `k` of a compact set are finitely
many. -/
theorem finite_translates (t : Theta) (v : Sections t) {K : Set (rationalPoints G)}
    (hK : IsCompact K) : ((fun k => (act t) (k, 1) v) '' K).Finite :=
  finite_image_of_isSmoothVector (componentFirstAction a ha mu d t)
    (componentFirstAction_isSmooth a ha mu d t v) hK

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal] in
/-- **A uniform bound over compact translates.** If every weak term is bounded by a multiple
of a nonnegative weight `Φ` on the Levi, then so are the weak terms of the translates `ρ(k) v`
for `k` in a compact set, with one constant for all of them. -/
theorem exists_translate_bound (t : Theta) (q : SemistandardSpectralIndex i) (τ : Fˣ)
    {K : Set (rationalPoints G)} (hK : IsCompact K) (v : Sections t) {Φ : levi q → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x)
    (hbound : ∀ Y : Sections t, ∃ c : ℝ, ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : levi q),
      ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
          oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x‖ ≤
        c * Φ x) :
    ∃ c : ℝ, ∀ k ∈ K, ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : levi q),
      ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
          oppositeWeakConstantTerm (C.presentation q) τ
            (C.componentCoefficient t ((act t) (k, 1) v) ω) x‖ ≤ c * Φ x := by
  obtain ⟨c, hc⟩ := exists_uniform_bound_of_finite (finite_translates t v hK)
    (fun Y ω x => ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x‖) hΦ hbound
  exact ⟨c, fun k hk => hc _ ⟨k, hk, rfl⟩⟩

/-- **Measurability of the weak part on `U' × O`.** If the functions
`ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(m)` are integrable on the orbit for every section `Y`, then
`(u, ω) ↦ μ(ω) (ρ(u) E^G_P v_ω)^w_{P̄'}(m)` is almost everywhere strongly measurable on
`U' × O` for every measure on `U'`: it is right invariant in `u` under the open subgroup of
`U'` fixing `v`, and its slice at `u` is the function of the section `ρ(u) v`. -/
theorem aestronglyMeasurable_weakTerm (τ : Fˣ) (t : Theta) (q : SemistandardSpectralIndex i)
    (v : Sections t) (m : levi q)
    (hW : ∀ Y : Sections t, Integrable (fun ω =>
        GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
          oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) m)
      (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t))
    (μU : Measure (radical q)) :
    AEStronglyMeasurable (fun x : radical q × GlobalForm.OrbitPoint a ha mu t =>
        GlobalForm.componentDensity hG a ha mu C.presentation Q t x.2 *
          commonLeviWeakTerm C τ t q v m x.2 x.1)
      (μU.prod (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)) := by
  let : SecondCountableTopology (radical q) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨H, hH⟩ := componentFirstAction_isSmooth a ha mu d t v
  have hfix : ∀ h ∈ H.toSubgroup, (act t) (h, 1) v = v := fun h hh =>
    (Representation.mem_invariants _ v).1 hH ⟨h, hh⟩
  have hcoeff : ∀ (x : rationalPoints G) (ω : GlobalForm.OrbitPoint a ha mu t),
      oppositeWeakConstantTerm (C.presentation q) τ
          (C.componentCoefficient t ((act t) (x, 1) v) ω) m =
        oppositeWeakConstantTerm (C.presentation q) τ
          (fun g => C.componentCoefficient t v ω (g * x)) m := fun x ω =>
    congrArg (fun f => oppositeWeakConstantTerm (C.presentation q) τ f m)
      (componentCoefficient_mul_right C t v ω x)
  refine aestronglyMeasurable_prod_of_mul_right_invariant
    (H.comap (radical q).subtype continuous_subtype_val) (fun x ω h hh => ?_) (fun x => ?_)
  · have hh' : (h : rationalPoints G) ∈ H.toSubgroup := hh
    have e : (act t) (((x * h : radical q) : rationalPoints G), 1) v =
        (act t) ((x : rationalPoints G), 1) v := by
      have hp : ((((x * h : radical q) : rationalPoints G)), (1 : rationalPoints G)) =
          ((x : rationalPoints G), 1) * ((h : rationalPoints G), 1) := by simp
      rw [hp, map_mul]
      exact congrArg ((act t) ((x : rationalPoints G), 1)) (hfix _ hh')
    show GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
        oppositeWeakConstantTerm (C.presentation q) τ
          (fun g => C.componentCoefficient t v ω (g * ((x * h : radical q) : rationalPoints G))) m =
      GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
        oppositeWeakConstantTerm (C.presentation q) τ
          (fun g => C.componentCoefficient t v ω (g * (x : rationalPoints G))) m
    rw [← hcoeff, ← hcoeff, e]
  · refine (hW ((act t) ((x : rationalPoints G), 1) v)).aestronglyMeasurable.congr
      (ae_of_all _ fun ω => ?_)
    exact congrArg (fun z => GlobalForm.componentDensity hG a ha mu C.presentation Q t ω * z)
      (hcoeff _ ω)

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Integrability of the regularized weak integrand from the domination by a Levi weight**
(Waldspurger VI.4.1, proof of (ii), the absolute convergence of (7) on printed p. 310). The
integrability of the weak constant terms over the orbit and their domination by a Levi weight
`Φ` imply that the regularized integrand
`δ_{P̄'}(m_{P̄'}(u))^ε μ(ω) (ρ(u) E^G_P ψ_ω)^w_{P̄'}(m)` is integrable on `U' × O` for every
`ε > 0`. -/
theorem commonLeviRegularizedWeakIntegrability_of_domination
    (hweak : OppositeWeakConstantTermIntegrabilityStatement C hindex Q hK hPK ρ hi)
    (hdom : CommonLeviWeakTermDominationStatement C hindex Q hK hPK ρ hi) :
    CommonLeviRegularizedWeakIntegrabilityStatement C hindex Q hK hPK ρ hi := by
  intro hnu hρ hspecial hsource hleviHaar hmem τ hτ t q hlevi hFactor v m ε hε
  obtain ⟨Φ, hΦ, hbound, hint⟩ :=
    hdom hnu hρ hspecial hsource hleviHaar hmem τ hτ t q hlevi hFactor
  obtain ⟨c, hc⟩ := exists_translate_bound C Q t q τ hK v hΦ hbound
  have hB := aestronglyMeasurable_weakTerm C hindex Q τ t q v m
    (fun Y => hweak hnu hρ hspecial hsource hleviHaar hmem τ hτ t q Y m)
    (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))
  have hδ : Continuous fun u : radical q =>
      ((oppositeIwasawaModulus (C.presentation q) K hFactor (u : rationalPoints G) ^ ε : ℝ) :
        ℂ) := by
    have h0 := (RationalDynamicSource.isLocallyConstant_iwasawaModulus
      (Dynamic.inverseCocharacter (C.presentation q).hom) K hK hFactor).continuous
    refine Complex.continuous_ofReal.comp
      ((h0.comp continuous_subtype_val).rpow_const fun u => Or.inl ?_)
    exact (oppositeIwasawaModulus_pos (C.presentation q) K hFactor _).ne'
  have hA : AEStronglyMeasurable (fun z : radical q × GlobalForm.OrbitPoint a ha mu t =>
      ((oppositeIwasawaModulus (C.presentation q) K hFactor (z.1 : rationalPoints G) ^ ε : ℝ) :
        ℂ))
      ((subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)).prod
        (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)) :=
    hδ.aestronglyMeasurable.comp_fst
  refine Integrable.mono' (((hint m ε hε).const_mul c).mul_prod (integrable_const (1 : ℝ)))
    (hA.mul hB) (ae_of_all _ fun z => ?_)
  obtain ⟨u, ω⟩ := z
  have hu := oppositeWeakConstantTerm_mul_eq_iwasawa C τ hτ t q hFactor v m ω
    (u : rationalPoints G)
  rw [dynamicHalfModulus_oppositeIwasawa] at hu
  have hk := hc _ (oppositeIwasawaCompact_mem (C.presentation q) K hFactor (u : rationalPoints G))
    ω (m * oppositeIwasawaLevi (C.presentation q) K hFactor (u : rationalPoints G))
  have hpos := oppositeIwasawaModulus_pos (C.presentation q) K hFactor (u : rationalPoints G)
  have hterm : commonLeviWeakTerm C τ t q v m ω u = _ := hu
  have key : ∀ x : ℝ, 0 < x → ∀ D W : ℂ,
      ‖((x ^ ε : ℝ) : ℂ) * (D * (((Real.sqrt x : ℝ) : ℂ) * W))‖ =
        x ^ ε * (Real.sqrt x * ‖D * W‖) := by
    intro x hx D W
    rw [mul_left_comm D, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [commonLeviRegularizedWeakIntegrand]
  dsimp only
  rw [hterm]
  calc _ = _ := key _ hpos _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hpos.le _)
    _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add hpos]
        ring

end RationalSemistandard.WavePacketPairing

end Langlands.HarishChandraSchwartz
