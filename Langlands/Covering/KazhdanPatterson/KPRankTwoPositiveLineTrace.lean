import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCoordinateLines
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineFourier

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate NNReal
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula KPTraceCoverData

variable {W : Type}
local notation "Words" => List (W × ℕ × ℤ)
local notation "Letters" => List (W × Fin 3 × Bool)

/-- A line trace whose densities take nonnegative real values. -/
def PositiveLineTrace (t : Words → ℂ) : Prop :=
  ∃ (L : Type) (v : L → ℝ → W → Pair) (d : L → ℝ → ℂ),
    (∀ i w, UnitaryLine fun s => v i s w) ∧ (∀ i, Integrable (d i)) ∧
    (∀ i s, ‖d i s‖ = (d i s).re) ∧ ∀ l,
      HasSum (fun i => ∫ s, word l (v i s) * d i s) (t l)

private theorem hasSum_mass {I : Type} {v : I → ℝ → W → Pair} {d : I → ℝ → ℂ} {t : Words → ℂ}
    (hd : ∀ i, Integrable (d i)) (hp : ∀ i s, ‖d i s‖ = (d i s).re)
    (he : ∀ l, HasSum (fun i => ∫ s, word l (v i s) * d i s) (t l)) :
    HasSum (fun i => ∫ s, ‖d i s‖) (t []).re := by
  refine (Complex.hasSum_re (he [])).congr_fun fun i => ?_
  simp only [word,List.map_nil,List.prod_nil,one_mul,hp]
  exact integral_re (hd i)

theorem PositiveLineTrace.lineTrace {t : Words → ℂ} (ht : PositiveLineTrace t) : LineTrace t := by
  obtain ⟨I,v,d,hv,hd,hp,he⟩ := ht
  exact ⟨I,v,d,hv,hd,(hasSum_mass hd hp he).summable,he⟩

theorem PositiveLineTrace.scale {t : Words → ℂ} (ht : PositiveLineTrace t) (a : ℝ≥0) :
    PositiveLineTrace (fun l => (a : ℂ) * t l) := by
  obtain ⟨I,v,d,hv,hd,hp,he⟩ := ht
  refine ⟨I,v,fun i s => (a : ℂ) * d i s,hv,fun i => (hd i).const_mul _,?_,fun l => ?_⟩
  · intro i s
    simp [hp,Complex.mul_re]
  · refine ((he l).mul_left _).congr_fun fun i => ?_
    simp_rw [mul_left_comm (word l _) (a : ℂ),integral_const_mul]

/-- The empty word controls the combined mass even when the index types vary. -/
theorem positiveLineTrace_hasSum {I : Type} {t : I → Words → ℂ} {T : Words → ℂ}
    (ht : ∀ i, PositiveLineTrace (t i)) (h : ∀ l, HasSum (fun i => t i l) (T l)) :
    PositiveLineTrace T := by
  unfold PositiveLineTrace at ht
  choose L v d hv hd hp he using ht
  let A := Σ i, L i
  let V (a : A) := v a.1 a.2
  let D (a : A) := d a.1 a.2
  have hV : ∀ a w, UnitaryLine fun s => V a s w := fun a => hv a.1 a.2
  have hD : ∀ a, Integrable (D a) := fun a => hd a.1 a.2
  have hm (i : I) := hasSum_mass (hd i) (hp i) (he i)
  have hs : Summable (fun a => ∫ s, ‖D a s‖) := by
    refine (summable_sigma_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _)).mpr
      ⟨fun i => (hm i).summable,?_⟩
    exact ((Complex.hasSum_re (h [])).congr_fun fun i => (hm i).tsum_eq).summable
  refine ⟨A,V,D,hV,hD,fun a => hp a.1 a.2,fun l => ?_⟩
  refine (h l).sigma_of_hasSum (fun i => he i l) ?_
  exact (unitaryLine_word_integrable hV hD hs l).2.of_norm_bounded
    (fun a => norm_integral_le_integral_norm _)

section Cylinder
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ]
    {q : W → ℕ} {r : W → ℝ} {a b : W → G} {f : List (W × Fin 3 × Bool) → C_c(ℝ × G, ℂ)}

theorem SplitCylinderAction.positiveLineTrace (h : SplitCylinderAction q r a b f) (hr : ∀ w, r w ≠ 0) :
    PositiveLineTrace (fun l => tameScale q l *
      ∫ t, ∫ x, f (tameLetters l) (t,x) * conj (f [] (t,x)) ∂μ) := by
  let v := fun (χ : PontryaginDual G) (s : ℝ) w => splitCylinderPair (r w) (a w) (b w) χ s
  let d := fun (χ : PontryaginDual G) (s : ℝ) =>
    splitCylinderFourier μ (f []) χ s * conj (splitCylinderFourier μ (f []) χ s)
  refine ⟨PontryaginDual G,v,d,fun χ w => unitaryLine_splitCylinderPair (hr w) _ _ χ,
    splitCylinderFourier_integrable μ (f []).continuous (f []).hasCompactSupport
      (f []).continuous (f []).hasCompactSupport,?_,fun l => ?_⟩
  · intro χ s
    dsimp only [d]
    rw [Complex.mul_conj,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.ofReal_re]
  · refine ((hasSum_splitCylinderFourier μ (f (tameLetters l)).continuous
      (f (tameLetters l)).hasCompactSupport (f []).continuous (f []).hasCompactSupport).mul_left
        (tameScale q l)).congr_fun fun χ => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    dsimp only [d,v]
    rw [← mul_assoc,← h.fourier μ χ s l,mul_assoc]
    rfl
end Cylinder

variable {H : Type} [Group H]
variable [TopologicalSpace H] [IsTopologicalGroup H]
    {Λ : Subgroup H} {D : LeftQuotient Λ → ℝ}
    {q : W → ℕ} {x y : W → H} {f : List (W × Fin 3 × Bool) → C_c(LeftQuotient Λ, ℂ)}
local notation "p" => leftQuotientMap Λ
local notation "Q" => LeftQuotient Λ
local notation "R" => fun (u : H) z => rightTranslate Λ u z

variable [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
theorem SplitTranslationAction.positiveLineTrace (h : SplitTranslationAction (R) q x y (fun l => ⇑(f l)))
    (S : SplitCoordinates Λ D) (hx : ∀ w, D (p (x w)) ≠ 0) (hy : ∀ w, D (p (y w)) = -D (p (x w)))
    {ν : Measure (Q)} [ν.Regular] (hinv : ∀ u, MeasurePreserving (rightTranslate Λ u) ν ν)
    {c : ℝ≥0} (hD : ∀ u : ℝ → ℂ, Integrable u → (∫ z, u (D z) ∂ν) = (c : ℂ) * ∫ t, u t)
    : PositiveLineTrace (splitQuotientCorrelation ν q f (f [])) := by
  let g := f []
  let : MeasurableSpace S.A := borel _
  let : BorelSpace S.A := ⟨rfl⟩
  let μ := Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts S.A)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have ht := ((h.pull S hy).positiveLineTrace μ hx).scale c
  convert ht using 1
  funext l
  have he := S.integral_pull μ hinv hD (f (tameLetters l) * star g)
  change (∫ z, f (tameLetters l) z * conj (g z) ∂ν) = (c : ℂ) *
    ∫ t, ∫ a, S.pull (f (tameLetters l)) (t,a) * conj (S.pull g (t,a)) ∂μ at he
  rw [splitQuotientCorrelation,he,mul_left_comm]

section Diagonal
variable (F : Type) [Field F] [NumberField F]
local notation "Z" => ordinaryDiagonal F
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Γ" => Subgroup.subgroupOf Δ Z
local notation "Y" => LeftQuotient Γ

/-- The marginal for a compatible diagonal measure supplies the line normalization. -/
theorem positiveLineTrace_diagonalCorrelation [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure (Z)} {ν : Measure (Y)}
    (hν : IsCompatible Γ μ Measure.count ν) {u v : W → Z} {k : Letters → C_c(Y, ℂ)}
    (h : SplitTranslationAction (fun a => ⇑(rightTranslate Γ a)) q u v (fun l => ⇑(k l)))
    (hu : ∀ w, diagonalDegree F (u w) ≠ 0)
    (hv : ∀ w, diagonalDegree F (v w) = -diagonalDegree F (u w)) :
    PositiveLineTrace (splitQuotientCorrelation ν q k (k [])) := by
  obtain ⟨S⟩ := nonempty_diagonalSplitCoordinates F
  have := hν.regular
  exact h.positiveLineTrace (c := splitDegreeFactor F ν) S hu hv hν.right_invariant
    (fun _ hi => (integral_diagonalQuotientDegree F hν hi).2)

end Diagonal
end Langlands.KazhdanPatterson.RankTwoMoments
