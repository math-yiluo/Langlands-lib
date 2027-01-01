import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPeriodizedLines

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped CompactlySupported ComplexConjugate
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula KPTraceCoverData
open Langlands.Global.GeneralLinearGroupPoints

section TestAction
variable {W H : Type} [Group H] {q : W → ℕ} {x y : W → H}
local notation "Letters" => List (W × Fin 3 × Bool)
local notation "Words" => List (W × ℕ × ℤ)

/-- Equality at the empty list propagates through the three allowed letters. -/
theorem SplitTranslationAction.eq_tame {X : Type} {R : H → X → X} {f g : Letters → X → ℂ}
    (h : SplitTranslationAction R q x y f) (h' : SplitTranslationAction R q x y g)
    (hq : ∀ w, 0 < q w) (he : ∀ z, f [] z = g [] z) (l : Words) (z : X) :
    f (tameLetters l) z = g (tameLetters l) z := by
  have aux (u : Letters) (hu : ∀ a ∈ u, a.2 = (1,false) ∨ a.2.1 = 2) (t : X) : f u t = g u t := by
    induction u generalizing t with
    | nil => exact he t
    | cons a u ih =>
      have hi := ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))
      obtain ⟨w,i,b⟩ := a
      rcases hu _ List.mem_cons_self with h1 | h2
      · change (i,b) = (1,false) at h1
        cases h1
        have hp : (Real.sqrt (q w) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hq w)).ne'
        apply mul_left_cancel₀ (inv_ne_zero hp)
        rw [h.trace,h'.trace,hi,hi]
      · change i = 2 at h2
        subst i
        cases b
        · rw [h.det,h'.det,hi]
        · rw [h.invDet,h'.invDet,hi]
  apply aux
  intro a ha
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp hb with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]
    exact Or.inl rfl
  · rw [(List.mem_replicate.mp h2).2]
    exact Or.inr rfl

variable [TopologicalSpace H] [IsTopologicalGroup H]
local notation "Test" => C_c(H, ℂ)
local notation "R" => fun (a z : H) => z*a

private def splitShift (a : H) : Test →ₗ[ℂ] Test :=
  CompactlySupportedContinuousMap.compLinearMap (Homeomorph.mulRight a).toCocompactMap

/-- Right translations for the trace and the two determinant letters, extended
by the identity on unused letters. -/
def splitTranslationLetter (q : W → ℕ) (x y : W → H) (a : W × Fin 3 × Bool) : Test →ₗ[ℂ] Test :=
  if a.2 = (1,false) then (Real.sqrt (q a.1) : ℂ) • (splitShift (x a.1) + splitShift (y a.1))
  else if a.2.1 = 2 then splitShift (if a.2.2 then (x a.1 * y a.1)⁻¹ else x a.1 * y a.1)
  else LinearMap.id

/-- The linear operator obtained by reading a list of letters from the right. -/
def splitTranslationWord (q : W → ℕ) (x y : W → H) (l : Letters) : Test →ₗ[ℂ] Test :=
  l.foldr (fun a T => (splitTranslationLetter q x y a).comp T) LinearMap.id

theorem splitTranslationWord_action (hq : ∀ w, 0 < q w) (x y : W → H) (u : Test) :
    SplitTranslationAction R q x y (fun l z => splitTranslationWord q x y l u z) := by
  constructor
  · intro w l z
    have hp : (Real.sqrt (q w) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hq w)).ne'
    change _ * ((Real.sqrt (q w) : ℂ) * (splitTranslationWord q x y l u (z*x w) +
      splitTranslationWord q x y l u (z*y w))) = _
    exact inv_mul_cancel_left₀ hp _
  · intro w l z
    rfl
  · intro w l z
    rfl

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsLocallyFiniteMeasure μ]

/-- In an abelian group each letter can act on the first factor of a correlation. -/
theorem SplitTranslationAction.correlation (hc : ∀ a b : H, a*b = b*a) {f : Letters → Test}
    (h : SplitTranslationAction R q x y (fun l z => f l z)) (g : Test) :
    SplitTranslationAction R q x y (fun l z => splitGroupCorrelation μ (f l) g z) := by
  have hi (l : Letters) (a : H) : Integrable (fun z => f l (a*z) * conj (g z)) μ := by
    have ht : Continuous (fun z => f l (a*z) * conj (g z)) :=
      ((f l).continuous.comp (continuous_const.mul continuous_id)).mul (Complex.continuous_conj.comp g.continuous)
    exact ht.integrable_of_hasCompactSupport ((star g).hasCompactSupport.mul_left (f := fun z => f l (a*z)))
  have he (a b z : H) : a*z*b = a*b*z := by rw [mul_assoc,hc z,mul_assoc]
  constructor
  · intro w l a
    simp only [splitGroupCorrelation_apply,← integral_const_mul,← integral_add (hi l _) (hi l _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc,h.trace,he a (x w) z,he a (y w) z,add_mul]
  · intro w l a
    simp only [splitGroupCorrelation_apply,h.det,he a _ (x w*y w)]
  · intro w l a
    simp only [splitGroupCorrelation_apply,h.invDet,he a _ (x w*y w)⁻¹]

/-- Finite linear combinations of correlations for a fixed measure. -/
def splitCorrelationSpan : Submodule ℂ Test :=
  Submodule.span ℂ {u | ∃ f g : Test, u = splitGroupCorrelation μ f g}

end TestAction

variable (F : Type) [Field F] [NumberField F] {W : Type}
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π" => leftQuotientMap Λ
local notation "D" => rationalDiagonal F
local notation "P" => splitPeriodization F
local notation "Letters" => List (W × Fin 3 × Bool)
variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace

variable [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
private local instance : SecondCountableTopology (Z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (Z) := inferInstanceAs (BorelSpace {x : N // x ∈ Z})
variable [MeasurableSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  [BorelSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  {μ : Measure (↥(ordinaryDiagonal F))} [IsLocallyFiniteMeasure μ]
  {ν : Measure (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))}
  {q : W → ℕ} {x y : W → ↥(ordinaryDiagonal F)}
local notation "T" => C_c(↥Z, ℂ)

/-- The period needs a correlation decomposition only for the initial test. -/
theorem lineTrace_splitWordPeriod_of_span (hν : IsCompatible Λ μ Measure.count ν)
    (hq : ∀ w, 0 < q w) (hx : ∀ w, diagonalDegree F (x w) ≠ 0)
    (hy : ∀ w, diagonalDegree F (y w) = -diagonalDegree F (x w))
    (k : Letters → T)
    (hk : SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => k l z))
    (h0 : k [] ∈ splitCorrelationSpan μ) : LineTrace (splitWordPeriod F q k) := by
  let A (f : T) (l : Letters) := splitTranslationWord q x y l f
  suffices hs : ∀ f ∈ splitCorrelationSpan μ, LineTrace (splitWordPeriod F q (A f)) by
    convert hs _ h0 using 1
    funext l
    have e : k (tameLetters l) = A (k []) (tameLetters l) := by
      ext z
      exact hk.eq_tame (splitTranslationWord_action hq x y (k [])) hq (fun _ => rfl) l z
    rw [splitWordPeriod,splitWordPeriod,e]
  intro f hf
  unfold splitCorrelationSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u,g,rfl⟩ := hf
    have ha := splitTranslationWord_action hq x y u
    refine lineTrace_splitWordPeriod F hν ha hx hy g _ fun l s => ?_
    exact (splitTranslationWord_action hq x y (splitGroupCorrelation μ u g)).eq_tame
      (ha.correlation μ (ordinaryDiagonal_commute F) g) hq (fun _ => rfl) l (D s)
  | zero =>
    convert LineTrace.zero (A := W) using 1
    funext l
    rw [splitWordPeriod,splitPeriodization_mk]
    simp [A]
  | add f g _ _ hf hg =>
    convert hf.sub (hg.scale (-1)) using 1
    funext l
    simp only [splitWordPeriod,splitPeriodization_mk,A,map_add,
      CompactlySupportedContinuousMap.add_apply,neg_one_mul,sub_neg_eq_add]
    rw [Summable.tsum_add (summable_of_hasFiniteSupport (finite_rationalDiagonal_support F (A f (tameLetters l)) 1))
      (summable_of_hasFiniteSupport (finite_rationalDiagonal_support F (A g (tameLetters l)) 1)),mul_add]
  | smul a f _ hf =>
    convert hf.scale a using 1
    funext l
    simp only [splitWordPeriod,splitPeriodization_mk,A,map_smul,
      CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,tsum_mul_left]
    rw [mul_left_comm]

end Langlands.KazhdanPatterson.RankTwoMoments
