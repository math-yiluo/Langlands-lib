import Langlands.Covering.KazhdanPatterson.KPRankTwoCylinderWord
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCoordinateIntegral
import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula KPTraceCoverData

variable {W H : Type} [Group H]
local notation "Letters" => List (W × Fin 3 × Bool)

/-- Pointwise translation identities for the three tame letters on a family of functions. -/
structure SplitTranslationAction {X : Type} (R : H → X → X) (q : W → ℕ) (x y : W → H)
    (f : Letters → X → ℂ) : Prop where
  trace : ∀ w l z, (Real.sqrt (q w) : ℂ)⁻¹ * f ((w,1,false) :: l) z =
    f l (R (x w) z) + f l (R (y w) z)
  det : ∀ w l z, f ((w,2,false) :: l) z = f l (R (x w*y w) z)
  invDet : ∀ w l z, f ((w,2,true) :: l) z = f l (R (x w*y w)⁻¹ z)

variable [TopologicalSpace H] [IsTopologicalGroup H]
    {Λ : Subgroup H} {D : LeftQuotient Λ → ℝ}
    {q : W → ℕ} {x y : W → H} {f : List (W × Fin 3 × Bool) → C_c(LeftQuotient Λ, ℂ)}
local notation "p" => leftQuotientMap Λ
local notation "Q" => LeftQuotient Λ
local notation "R" => fun (u : H) z => rightTranslate Λ u z

/-- Pulling the translation identities through the quotient coordinates gives
opposite height shifts and compact determinant translations. -/
theorem SplitTranslationAction.pull (h : SplitTranslationAction (R) q x y (fun l => ⇑(f l)))
    (S : SplitCoordinates Λ D) (hy : ∀ w, D (p (y w)) = -D (p (x w))) :
    SplitCylinderAction q (fun w => D (p (x w))) (fun w => S.part (x w))
      (fun w => S.part (y w)) (fun l => S.pull (f l)) := by
  have hd (a b : H) : D (p (a*b)) = D (p a) + D (p b) := by
    rw [← S.fst (p (a*b)),S.mul]
  have hz (w : W) : D (p (x w*y w)) = 0 := by rw [hd,hy,add_neg_cancel]
  have hi (w : W) : D (p (x w*y w)⁻¹) = 0 := by
    have h₁ : D (p 1) = 0 := by simpa using (hd 1 1).symm
    have he := hd (x w*y w) (x w*y w)⁻¹
    rwa [mul_inv_cancel,h₁,hz,zero_add,eq_comm] at he
  constructor
  · intro w l
    ext1 ⟨t,a⟩
    have he := h.trace w l (S.e.symm (t,a))
    rw [S.translate,S.translate,hy] at he
    exact he
  · intro w l
    ext1 ⟨t,a⟩
    have he := h.det w l (S.e.symm (t,a))
    rw [S.translate,hz,map_mul] at he
    exact he
  · intro w l
    ext1 ⟨t,a⟩
    have he := h.invDet w l (S.e.symm (t,a))
    rw [S.translate,hi,map_inv,map_mul] at he
    exact he

variable [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]

/-- The quotient correlation with the residue factors of the trace letters removed. -/
def splitQuotientCorrelation (ν : Measure (Q)) (q : W → ℕ) (f : Letters → C_c(Q, ℂ))
    (g : C_c(Q, ℂ)) (l : List (W × ℕ × ℤ)) : ℂ :=
  tameScale q l * ∫ z, f (tameLetters l) z * conj (g z) ∂ν

theorem SplitTranslationAction.lineTrace (h : SplitTranslationAction (R) q x y (fun l => ⇑(f l)))
    (S : SplitCoordinates Λ D) (hx : ∀ w, D (p (x w)) ≠ 0) (hy : ∀ w, D (p (y w)) = -D (p (x w)))
    {ν : Measure (Q)} [ν.Regular] (hinv : ∀ u, MeasurePreserving (rightTranslate Λ u) ν ν)
    {c : ℂ} (hD : ∀ u : ℝ → ℂ, Integrable u → (∫ z, u (D z) ∂ν) = c * ∫ t, u t)
    (g : C_c(Q, ℂ)) : LineTrace (splitQuotientCorrelation ν q f g) := by
  let : MeasurableSpace S.A := borel _
  let : BorelSpace S.A := ⟨rfl⟩
  let μ := Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts S.A)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have ht := ((h.pull S hy).lineTrace μ hx (S.pull g)).scale c
  convert ht using 1
  funext l
  have he := S.integral_pull μ hinv hD (f (tameLetters l) * star g)
  change (∫ z, f (tameLetters l) z * conj (g z) ∂ν) = c *
    ∫ t, ∫ a, S.pull (f (tameLetters l)) (t,a) * conj (S.pull g (t,a)) ∂μ at he
  rw [splitQuotientCorrelation,he,mul_left_comm]

section Diagonal
variable (F : Type) [Field F] [NumberField F]
local notation "Z" => ordinaryDiagonal F
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Γ" => Subgroup.subgroupOf Δ Z
local notation "Y" => LeftQuotient Γ

/-- The marginal for a compatible diagonal measure supplies the line normalization. -/
theorem lineTrace_diagonalCorrelation [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure (Z)} {ν : Measure (Y)}
    (hν : IsCompatible Γ μ Measure.count ν) {u v : W → Z} {k : Letters → C_c(Y, ℂ)}
    (h : SplitTranslationAction (fun a => ⇑(rightTranslate Γ a)) q u v (fun l => ⇑(k l)))
    (hu : ∀ w, diagonalDegree F (u w) ≠ 0)
    (hv : ∀ w, diagonalDegree F (v w) = -diagonalDegree F (u w)) (g : C_c(Y, ℂ)) :
    LineTrace (splitQuotientCorrelation ν q k g) := by
  obtain ⟨S⟩ := nonempty_diagonalSplitCoordinates F
  have := hν.regular
  exact h.lineTrace S hu hv hν.right_invariant
    (fun _ hi => (integral_diagonalQuotientDegree F hν hi).2) g

end Diagonal
end Langlands.KazhdanPatterson.RankTwoMoments
