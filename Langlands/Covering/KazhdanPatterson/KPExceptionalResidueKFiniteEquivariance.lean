import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteLinearity
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueFiniteEquivariance
import Langlands.Global.AdelicGLInverseTranspose

/-! # Finite adelic translations of compact-finite sections and their residues -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold ENat NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

local notation "C" => infiniteCompactPreimage p
local notation "R" => Whittaker.rightTranslation ℂ E

omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
private theorem conjugate_projected_compact (k : C) {a : AdelicGL K r}
    (ha : AdelicGL.infinite K r a = 1) : a⁻¹ * p k.val * a = p k.val := by
  obtain ⟨x, _, hx⟩ := k.property
  change AdelicGL.ofInfinite K r x = p k.val at hx
  rw [← hx]
  apply AdelicGL.ext_infinite_finite K r
  · simp only [map_mul, map_inv, ha, inv_one, one_mul, mul_one]
  · simp only [map_mul, map_inv, AdelicGL.finite_ofInfinite, mul_one, inv_mul_cancel]

/-- Finite adelic translation preserves the archimedean compact-finite section space. -/
theorem rightTranslation_mem_kpArchimedeanFiniteEisensteinSections
    {f : E → ℂ} (hf : f ∈ S) {h : E} (hh : AdelicGL.infinite K r (p h) = 1) : R h f ∈ S := by
  refine ⟨rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf.1 h, ?_⟩
  let ρ : Representation ℂ (infiniteCompactPreimage p) (E → ℂ) :=
    (Whittaker.rightTranslation ℂ E).comp (infiniteCompactPreimage p).subtype
  have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ f) := hf.2
  change Module.Finite ℂ (FiniteVectors.orbitSpan ρ (R h f))
  refine Submodule.finiteDimensional_of_le (S₂ := (FiniteVectors.orbitSpan ρ f).map (R h)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hk : h⁻¹ * k.val * h ∈ C := by
    change p (h⁻¹ * k.val * h) ∈ (standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom
    rw [map_mul, map_mul, map_inv, conjugate_projected_compact D k hh]
    exact k.property
  refine ⟨_, FiniteVectors.action_mem_orbitSpan ρ ⟨_, hk⟩ f, ?_⟩
  funext x
  change f (x * h * (h⁻¹ * k.val * h)) = f (x * k.val * h)
  group

set_option maxHeartbeats 600000 in
/-- A smooth function of a finite translation's height increments acts on compact-finite sections. -/
theorem iwasawaHeightIncrement_mul_mem_kpArchimedeanFiniteEisensteinSections
    {f : E → ℂ} (hf : f ∈ S) {χ : (Fin r → ℝ) → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {a : AdelicGL K r} (ha : AdelicGL.infinite K r a = 1) :
    (fun x => χ (iwasawaHeightIncrement a (p x)) * f x) ∈ S := by
  refine ⟨iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf.1 hχ a, ?_⟩
  let ρ : Representation ℂ (infiniteCompactPreimage p) (E → ℂ) :=
    (Whittaker.rightTranslation ℂ E).comp (infiniteCompactPreimage p).subtype
  let T : ρ.IntertwiningMap ρ :=
    { toFun := fun g x => χ (iwasawaHeightIncrement a (p x)) * g x
      map_add' := by intro g g'; funext x; exact mul_add _ _ _
      map_smul' := by intro z g; funext x; exact mul_left_comm _ _ _
      isIntertwining' := by
        intro k
        have hk : p k.val ∈ standardCompact K r := by
          obtain ⟨y, hy, he⟩ := k.property
          change AdelicGL.ofInfinite K r y = p k.val at he
          rw [← he, mem_standardCompact_iff, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite]
          exact ⟨hy, one_mem _⟩
        have hk' : a⁻¹ * p k.val * a ∈ standardCompact K r := by
          rw [conjugate_projected_compact D k ha]
          exact hk
        apply LinearMap.ext
        intro g
        funext x
        change χ (iwasawaHeightIncrement a (p x)) * g (x * k.val) =
          χ (iwasawaHeightIncrement a (p (x * k.val))) * g (x * k.val)
        rw [map_mul, iwasawaHeightIncrement_mul_right hk hk'] }
  exact FiniteVectors.IsFiniteVector.map T (v := f) hf.2

/-- Finite adelic equivariance for limits of meromorphically continued Eisenstein series. -/
def KPExceptionalResidueKFiniteEquivariance [Finite A] : Prop :=
  ∀ {ε : A →* ℂˣ}, IsKPEisensteinCharacter D c σ ε ω → ∀ {l : Fin r → ℝ},
    IsKPEisensteinExponent D c ω l →
    ∀ {Λ : Fin r → Fin r → ℂ → ℂ} {Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {U : Set (Fin r → ℂ)},
    (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F : (Fin r → ℂ) → E → ℂ,
        IsFlatBorelFamily p f F → Eis ν f = kpEisensteinSeries D σ (F ν)) →
    (∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    NeBot (𝓝[{ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0) →
    ∀ {θ : (E → ℂ) → E → ℂ}, IsKPExceptionalResidue D S Λ Eis U θ →
    ∀ {f : E → ℂ}, f ∈ S → ∀ {h : E}, AdelicGL.infinite K r (p h) = 1 →
      θ (Whittaker.rightTranslation ℂ E h f) = Whittaker.rightTranslation ℂ E h (θ f)

/-- The exceptional Eisenstein residue commutes with right translation by any cover element
whose archimedean projection is the identity. -/
theorem kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one [Finite A] :
    KPExceptionalResidueKFiniteEquivariance D c hOpen hπ hA σ hσ ω := by
  intro ε hω l hl Λ Eis U hchamber hmero hfilter θ hθ f hf h hh
  classical
  let _ := D.adelicTopology
  have hRf : Whittaker.rightTranslation ℂ E h f ∈ S :=
    rightTranslation_mem_kpArchimedeanFiniteEisensteinSections D c hOpen hπ hA σ hσ ω hf hh
  have hfin := finite_range_iwasawaHeightIncrement hh
  let T := hfin.toFinset
  have hmemT (x : E) : iwasawaHeightIncrement (p h) (p x) ∈ T :=
    hfin.mem_toFinset.mpr (Set.mem_range_self _)
  choose χ hχ using fun s : Fin r → ℝ => exists_contDiff_interpolation T s
  let fs (s : Fin r → ℝ) (x : E) :=
    χ s (iwasawaHeightIncrement (p h) (p x)) * Whittaker.rightTranslation ℂ E h f x
  have hfs (s : Fin r → ℝ) : fs s ∈ S :=
    iwasawaHeightIncrement_mul_mem_kpArchimedeanFiniteEisensteinSections D c hOpen hπ hA σ hσ ω
      hRf (hχ s).1 hh
  have hpick (x : E) (s : Fin r → ℝ)
      (hne : s ≠ iwasawaHeightIncrement (p h) (p x)) :
      χ s (iwasawaHeightIncrement (p h) (p x)) = 0 :=
    (hχ s).2.2 _ (hmemT x) (Ne.symm hne)
  let a (s : Fin r → ℝ) (ν : Fin r → ℂ) := Complex.exp (∑ i, (s i : ℂ) * ν i)
  have hflat₁ (ν : Fin r → ℂ) (x : E) : flatBorelFamily p f ν (x * h) =
      ∑ s ∈ T, a s ν * flatBorelFamily p (fs s) ν x := by
    have hexp : ∑ s ∈ T, a s ν * χ s (iwasawaHeightIncrement (p h) (p x)) =
        a (iwasawaHeightIncrement (p h) (p x)) ν := by
      rw [Finset.sum_eq_single (iwasawaHeightIncrement (p h) (p x))
        (fun s _ hne => by rw [hpick x s hne, mul_zero])
        (fun hn => absurd (hmemT x) hn), (hχ _).2.1, mul_one]
    simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul,
      borelIwasawaHeightCharacter_mul_right,
      show Complex.exp (∑ i, (iwasawaHeightIncrement (p h) (p x) i : ℂ) * ν i) =
        ∑ s ∈ T, a s ν * χ s (iwasawaHeightIncrement (p h) (p x)) from hexp.symm,
      Finset.sum_mul, fs]
    refine Finset.sum_congr rfl fun s _ => ?_
    change _ = _ * (_ * (_ * f (x * h)))
    ring
  have hflat₂ (ν : Fin r → ℂ) (x : E) :
      flatBorelFamily p (Whittaker.rightTranslation ℂ E h f) ν x =
        ∑ s ∈ T, (1 : ℂ) * flatBorelFamily p (fs s) ν x := by
    have hone : ∑ s ∈ T, χ s (iwasawaHeightIncrement (p h) (p x)) = 1 := by
      rw [Finset.sum_eq_single (iwasawaHeightIncrement (p h) (p x))
        (fun s _ hne => hpick x s hne) (fun hn => absurd (hmemT x) hn), (hχ _).2.1]
    simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, one_mul, fs, ← Finset.mul_sum,
      ← Finset.sum_mul, hone]
  have hsum (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re))
      (b : (Fin r → ℝ) → ℂ) (g : E) :
      kpEisensteinSeries D σ (fun x => ∑ s ∈ T, b s * flatBorelFamily p (fs s) ν x) g =
        ∑ s ∈ T, b s * Eis ν (fs s) g := by
    change (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      ∑ s ∈ T, b s * flatBorelFamily p (fs s) ν (σ (Quotient.out q) * g)) = _
    rw [Summable.tsum_finsetSum fun s _ =>
      (summable_kpEisenstein_flatBorelFamily D c hOpen hπ hA σ hσ ω hω hl hν (hfs s).1 g).mul_left
        (b s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tsum_mul_left, hchamber ν hν _ (hfs s) _ (isFlatBorelFamily_flatBorelFamily p _)]
    rfl
  funext g
  let W : Set (Fin r → ℂ) := {ν | IsKPEisensteinDominant (fun i => l i + (ν i).re)}
  have hW₁ (ν : Fin r → ℂ) (hν : ν ∈ W) :
      Eis ν f (g * h) = ∑ s ∈ T, a s ν * Eis ν (fs s) g := by
    rw [hchamber ν hν f hf _ (isFlatBorelFamily_flatBorelFamily p f)]
    calc
      kpEisensteinSeries D σ (flatBorelFamily p f ν) (g * h) =
          kpEisensteinSeries D σ (fun x => ∑ s ∈ T, a s ν * flatBorelFamily p (fs s) ν x) g := by
        unfold kpEisensteinSeries genuineEisensteinSeries
        exact tsum_congr fun q => by rw [← mul_assoc, hflat₁]
      _ = _ := hsum ν hν (fun s => a s ν) g
  have hW₂ (ν : Fin r → ℂ) (hν : ν ∈ W) :
      Eis ν (Whittaker.rightTranslation ℂ E h f) g = ∑ s ∈ T, Eis ν (fs s) g := by
    rw [hchamber ν hν _ hRf _ (isFlatBorelFamily_flatBorelFamily p _), funext (hflat₂ ν)]
    simpa only [one_mul] using hsum ν hν (fun _ => 1) g
  have had (s : Fin r → ℝ) : Differentiable ℂ (a s) :=
    Complex.differentiable_exp.comp
      (Differentiable.fun_sum fun i _ => (differentiable_apply i).const_mul _)
  have hUo : IsOpen U := (hmero f hf g).1
  have hUd : Dense U := (hmero f hf g).2.1
  have hU₁ (ν : Fin r → ℂ) (hν : ν ∈ U) :
      Eis ν f (g * h) = ∑ s ∈ T, a s ν * Eis ν (fs s) g :=
    (hmero f hf (g * h)).eq_of_eqOn_isOpen
      (isMeromorphicOn_sum T hUo hUd fun s _ =>
        isMeromorphicOn_differentiable_mul (had s) (hmero _ (hfs s) g))
      (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l)
      (fun z hz _ _ => hW₁ z hz) ν hν hν
  have hU₂ (ν : Fin r → ℂ) (hν : ν ∈ U) :
      Eis ν (Whittaker.rightTranslation ℂ E h f) g = ∑ s ∈ T, Eis ν (fs s) g :=
    (hmero _ hRf g).eq_of_eqOn_isOpen
      (isMeromorphicOn_sum T hUo hUd fun s _ => hmero _ (hfs s) g)
      (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l)
      (fun z hz _ _ => hW₂ z hz) ν hν hν
  let V : Set (Fin r → ℂ) := {ν | ν ∈ U ∧
    ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
  have : NeBot (𝓝[V] 0) := hfilter
  let N (ν : Fin r → ℂ) :=
    (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
      Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹
  have halim (s : Fin r → ℝ) : Tendsto (a s) (𝓝[V] 0) (𝓝 1) := by
    have ha0 : a s 0 = 1 := by simp [a]
    rw [← ha0]
    exact ((had s).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim₁ := tendsto_finsetSum T fun s _ => (halim s).mul (hθ _ (hfs s) g)
  have hlim₂ := tendsto_finsetSum T fun s _ => hθ _ (hfs s) g
  have he₁ : (fun ν => ∑ s ∈ T, a s ν * (N ν * Eis ν (fs s) g)) =ᶠ[𝓝[V] 0]
      fun ν => N ν * Eis ν f (g * h) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [hU₁ ν hν.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have he₂ : (fun ν => ∑ s ∈ T, N ν * Eis ν (fs s) g) =ᶠ[𝓝[V] 0]
      fun ν => N ν * Eis ν (Whittaker.rightTranslation ℂ E h f) g := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [hU₂ ν hν.1, Finset.mul_sum]
  have hfgh := tendsto_nhds_unique (hθ f hf (g * h)) (hlim₁.congr' he₁)
  have hRg := tendsto_nhds_unique (hθ _ hRf g) (hlim₂.congr' he₂)
  change θ (Whittaker.rightTranslation ℂ E h f) g = θ f (g * h)
  rw [hRg, hfgh]
  simp only [one_mul]

end Langlands.KazhdanPatterson
