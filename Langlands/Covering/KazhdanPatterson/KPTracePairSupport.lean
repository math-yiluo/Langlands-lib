import Langlands.Covering.KazhdanPatterson.KPTracePairTransfer
import Langlands.BaseChange.NormalizedParabolicConstantTerm

/-! # Continuity and support under descent to the last two coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

attribute [local instance] realOrbitQuotient_t2 realOrbitQuotient_countable
  realOrbitQuotient_locallyCompact

open scoped CompactlySupported
open KTheory NumberField
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
variable {k : ℕ} [NeZero k] {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k+2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "U" => (B).unipotentRadical ℝ
local notation "O" => Matrix.unitaryGroup (Fin (k+2)) ℝ
local notation "P[" x "]" => twistedOrbitFunction (MonoidHom.id _) x id
local notation "W[" x "]" => Real.sqrt ‖weylDiscriminant x‖
local notation "D[" c "]" => realSpinKPModel (k+2) c
local notation "E[" c "]" => (realSpinKPCocycle (k+2) c).Extension
local notation "Q" => LeftQuotient (glCentralizer y)

variable {X : Type} [TopologicalSpace X] {m : ℕ} (μ : RealOrbitMeasure y)
  (η : Measure ((realPairShape k).unipotentRadical ℝ))

/-- The final block can also be parametrized by a space over the rank two group. -/
def realPairDescent (m : ℕ) (p : X → V) (F : Y → X → U → ℂ) (x : X) : ℂ :=
  (W[y ^ m] * archimedeanLeviHalfModulus B (realPairLevi k (y ^ m,p x))) •
    (∫ q, ∫ n, F (P[y] q) x n ∂η ∂μ.μ)

variable {p : X → GeneralLinear 2 ℝ}
  {F : GeneralLinear k ℝ → X → (realPairShape k).unipotentRadical ℝ → ℂ}
  {K : Set (GeneralLinear (k+2) ℝ)}

theorem proper_realPairCoordinates (hy : IsRegularSemisimple (y ^ m)) :
    IsProperMap (fun z : (Q × V) × U =>
      realPairBlock ((P[y] z.1.1) ^ m) z.1.2 * z.2.val.val) := by
  have hq : IsProperMap (fun q : Q => (P[y] q) ^ m) :=
    (KPArchRadial.proper_orbit_pair y hy).2
  have hv : IsProperMap (id : V → V) := isProperMap_id
  have hu : IsProperMap (id : U → U) := isProperMap_id
  let j : (B).Levi ℝ × U → G := fun a => (B).leviEmbedding ℝ a.1 * a.2.val.val
  have hj : IsClosedEmbedding j :=
    ParabolicConstantTerm.isClosedEmbedding_leviRadical (E := ℝ) B
  have he : IsProperMap (realPairLevi k) := (realPairLevi k).toHomeomorph.isProperMap
  have h₁ := hq.prodMap hv
  have h₂ := he.comp h₁
  have h₃ := h₂.prodMap hu
  have h₄ := hj.isProperMap.comp h₃
  exact h₄

/-- The integration variables stay in fixed compact sets, even for a nonproper
parametrization of the final block. -/
theorem continuous_realPairDescent [η.IsHaarMeasure] [FirstCountableTopology X]
    [LocallyCompactSpace X] (hy : IsRegularSemisimple (y ^ m)) (hp : Continuous p)
    (hF : Continuous fun z : (Y × X) × U => F z.1.1 z.1.2 z.2) (hK : IsCompact K)
    (h : ∀ t x n, F t x n ≠ 0 → realPairBlock (t ^ m) (p x) * n.val.val ∈ K) :
    Continuous (realPairDescent μ η m p F) := by
  let : LocallyCompactSpace U := (B).unipotentRadicalLocallyCompactSpace ℝ
  let j := fun z : (Q × V) × U => realPairBlock ((P[y] z.1.1) ^ m) z.1.2 * z.2.val.val
  let A := Prod.fst '' (Prod.fst '' (j ⁻¹' K))
  let C := Prod.snd '' (j ⁻¹' K)
  have hj : IsCompact (j ⁻¹' K) := (proper_realPairCoordinates hy).isCompact_preimage hK
  have ha : IsCompact A := (hj.image continuous_fst).image continuous_fst
  have hc : IsCompact C := hj.image continuous_snd
  let H := fun z : X × Q => ∫ n, F (P[y] z.2) z.1 n ∂η
  have hh : Continuous H := by
    have he : H = fun z : X × Q => ∫ n in C, F (P[y] z.2) z.1 n ∂η := by
      funext z
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro n hn
      by_contra hne
      exact hn ⟨((z.2,p z.1),n),h _ _ _ hne,rfl⟩
    rw [he]
    exact continuous_parametric_integral_of_continuous
      (f := fun z : X × Q => fun n => F (P[y] z.2) z.1 n)
      (hF.comp ((((continuous_realOrbitPoint y).comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd)) hc
  have he (x : X) : (∫ q, H (x,q) ∂μ.μ) = ∫ q in A, H (x,q) ∂μ.μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hz (n : U) : F (P[y] q) x n = 0 := by
      by_contra hne
      exact hq ⟨(q,p x),⟨((q,p x),n),h _ _ _ hne,rfl⟩,rfl⟩
    simp only [H, hz, integral_zero]
  have hi : Continuous (fun x => ∫ q, H (x,q) ∂μ.μ) := by
    simp_rw [he]
    exact continuous_parametric_integral_of_continuous (f := fun x q => H (x,q)) hh ha
  exact (continuous_const.mul ((continuous_archimedeanLeviHalfModulus B).comp
    ((realPairLevi k).continuous.comp (continuous_const.prodMk hp)))).smul hi

theorem hasCompactSupport_realPairDescent [T2Space X] (hy : IsRegularSemisimple (y ^ m))
    (hp : IsProperMap p) (hK : IsCompact K)
    (h : ∀ t x n, F t x n ≠ 0 → realPairBlock (t ^ m) (p x) * n.val.val ∈ K) :
    HasCompactSupport (realPairDescent μ η m p F) := by
  have hj := (proper_realPairCoordinates hy).isCompact_preimage hK
  apply HasCompactSupport.intro (hp.isCompact_preimage
    ((hj.image continuous_fst).image continuous_snd))
  intro x hx
  have hz (q : Q) (n : U) : F (P[y] q) x n = 0 := by
    by_contra hne
    exact hx ⟨(q,p x),⟨((q,p x),n),h _ _ _ hne,rfl⟩,rfl⟩
  simp only [realPairDescent, hz, integral_zero, smul_zero]

variable [η.IsHaarMeasure]

/-- The normalized linear descent as a test on the final block. -/
def realPairTest (hy : IsRegularSemisimple y) (f : C_c(G,ℂ)) : C_c(V,ℂ) := by
  let F := fun (t : Y) (v : V) (n : U) => f (realPairBlock t v * n.val.val)
  have h : ∀ t v n, F t v n ≠ 0 → realPairBlock (t ^ 1) (id v) * n.val.val ∈ tsupport f := by
    intro t v n hn
    rw [pow_one]
    exact subset_tsupport (⇑f) hn
  have h1 : IsRegularSemisimple (y ^ 1) := by rwa [pow_one]
  have hc := continuous_realPairDescent μ η h1 continuous_id
    (f.continuous.comp ((continuous_realPairBlock.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    f.hasCompactSupport.isCompact h
  have hk := hasCompactSupport_realPairDescent μ η h1 isProperMap_id f.hasCompactSupport.isCompact h
  have he : realPairDescent μ η 1 id F = realPairLinear μ η f := by
    funext v
    simp only [realPairDescent, realPairLinear, realPairTransform, F, id_eq, pow_one]
  rw [he] at hc hk
  exact ⟨⟨realPairLinear μ η f,hc⟩,hk⟩

theorem realPairTest_apply (hy : IsRegularSemisimple y) (f : C_c(G,ℂ)) (v : V) :
    realPairTest μ η hy f v = realPairLinear μ η f v := rfl

theorem continuous_realPairSquare (hy : IsRegularSemisimple (y ^ 2)) (c : ℤ) (s : ℤˣ)
    {u : E[c] → ℂ} (hu : Continuous u) (hk : HasCompactSupport u) :
    Continuous (realPairSquare μ η c s u) := by
  refine continuous_realPairDescent μ η (p := fun v => v ^ 2)
    (F := fun t w n => u (realSignedSquare c s (realPairBlock t w) * (D[c]).radicalLift B n))
    hy (continuous_id.pow 2) ?_ (hk.isCompact.image (D[c]).continuous_proj) ?_
  · exact hu.comp (((continuous_realSignedSquare c s).comp
      (continuous_realPairBlock.comp continuous_fst)).mul
      (((D[c]).continuous_radicalLift B).comp continuous_snd))
  · intro t w n h
    refine ⟨_,subset_tsupport u h,?_⟩
    rw [map_mul, RealSpinCover.proj_radicalLift, realSpinKPModel_proj,
      projection_realSignedSquare, realPairBlock_pow]

end Langlands.KazhdanPatterson
