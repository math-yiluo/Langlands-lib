import Langlands.Covering.KazhdanPatterson.KPSectionAuxiliaryPair
import Langlands.Covering.KazhdanPatterson.KPSectionFiniteCut
import Langlands.Covering.KazhdanPatterson.KPSectionTensorSupport
import Langlands.Covering.KazhdanPatterson.KPTraceDeterminantCut

/-! # Finite factors for detecting and isolating a power orbit -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000
namespace Langlands.KazhdanPatterson
open Global TraceFormula BaseChange JacquetLanglands Filter KTheory
open GeneralLinear (determinant)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private eventually_integral from Langlands.Covering.KazhdanPatterson.KPTraceDeterminantCut

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => Global.FinitePlace K
local notation "W" => KTheory.NumberFieldPlace K
local notation "D" => C.datum
local notation "X" => RationalGL K (r+1)
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "B" => fun i => baseChange K (KTheory.placeCompletion K (.inl i)) (r+1)
local notation "I" => fun i => GeneralLinearGroup.integralSubgroup (Fin (r+1))
  (kpNumberFieldIntegralRings (K := K) (.inl i))
local notation "τ" => (D).localCocycle
local notation "f₁" => fun i => kpTraceLinearTailUnit (K := K) (r := r+1) (.inl i)
local notation "u₁" => fun i => kpTraceTailUnit D C.ε.val (.inl i)

/-- A family of matching finite tests detecting the orbit of `x`, with a
cuspidal pair at `w`. The determinant conditions leave `v` free for replacement. -/
structure KPSectionAuxiliaries (v w : V) (x : X) where
  f : ∀ i : V, (L) (.inl i) → ℂ
  u : ∀ i : V, (τ (.inl i)).Extension → ℂ
  pair : ∀ i, KPSectionFinitePair C i (f i) (u i)
  detects : ∀ i, KPSectionDetectsAt ((B) i x) (f i)
  cusp : KPSectionAuxiliaryPair C w (f w) (u w)
  tail : ∀ᶠ i in cofinite, f i = (f₁) i ∧ u i = (u₁) i
  S : Finset V
  T : Finset V
  mem : v ∈ S
  away : ∀ i ∈ T, i ∉ S
  detector : IsKPSectionPowerDetector n S T
  integral : ∀ i ∉ S, ∀ z, u i z ≠ 0 → z.right ∈ (I) i
  power : ∀ i ∈ T, ∀ z, u i z ≠ 0 → ∃ a, a ^ n = determinant z.right

variable {v w : Global.FinitePlace K} {x : RationalGL K (r+1)}

/-- Choose the exceptional set after fixing the orbit. Only the covering
unit needs restriction at the places detecting powers. -/
theorem exists_kpSectionAuxiliaries (v : V) (hx : IsRegularSemisimple (x ^ n))
    {l : (L) (.inl w) → ℂ} {t : (τ (.inl w)).Extension → ℂ}
    (ha : KPSectionAuxiliaryPair C w l t) (hl : l ((B) w x) ≠ 0) :
    Nonempty (KPSectionAuxiliaries C v w x) := by
  have he : ∀ᶠ i : V in cofinite, Sum.inl i ∈ kpNumberFieldTamePlaces (K := K) n ∧
      (B) i x ∈ (I) i := by
    filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually (eventually_kpNumberFieldTamePlaces (K := K) n),
      Sum.inl_injective.tendsto_cofinite.eventually (eventually_integral (AdelicGL.rational K (r+1) x))]
      with i hi hj
    rw [kpAdelicGLEval_rational] at hj
    exact ⟨hi,hj⟩
  let S := insert w (insert v (eventually_cofinite.mp he).toFinset)
  have hw : w ∈ S := Finset.mem_insert_self _ _
  have hv : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨T,hT,hd⟩ := exists_kpSectionPowerDetector hζ S
    (show ∀ᶠ i in cofinite, i ∉ S from S.finite_toSet.compl_mem_cofinite)
  have hp (i : V) : ∃ (f : (L) (.inl i) → ℂ) (u : (τ (.inl i)).Extension → ℂ),
      KPSectionFinitePair C i f u ∧ KPSectionDetectsAt ((B) i x) f ∧
      (i = w → KPSectionAuxiliaryPair C i f u) ∧
      (i ∉ S → i ∉ T → f = (f₁) i ∧ u = (u₁) i) ∧
      (i ∉ S → ∀ z, u z ≠ 0 → z.right ∈ (I) i) ∧
      (i ∈ T → ∀ z, u z ≠ 0 → ∃ a, a ^ n = determinant z.right) := by
    by_cases hi : i ∈ S
    · have ht : i ∉ T := fun h => hT i h hi
      by_cases hw' : i = w
      · subst i
        exact ⟨l,t,ha.pair,ha.detects _ hl,fun _ => ha, fun h => (h hi).elim,
          fun h => (h hi).elim, fun h => (ht h).elim⟩
      have hr : IsRegularSemisimple (((B) i x) ^ n) := by
        rw [← map_pow]
        exact BaseChange.isRegularSemisimple_baseChange hx
      obtain ⟨f,u,hf,hx'⟩ := exists_kpSectionFinitePair C i hr
      exact ⟨f,u,hf,hx',fun h => (hw' h).elim,fun h => (h hi).elim,
        fun h => (h hi).elim, fun h => (ht h).elim⟩
    have hi' : Sum.inl i ∈ kpNumberFieldTamePlaces (K := K) n ∧ (B) i x ∈ (I) i := by
      by_contra hn
      exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((Set.Finite.mem_toFinset _).mpr hn)))
    have hunit := KPSectionFinitePair.unit C i hi'.1
    have hdet := KPSectionFinitePair.unit_detects i hi'.2
    have hint (z : (τ (.inl i)).Extension) (hz : (u₁) i z ≠ 0) : z.right ∈ (I) i := by
      by_contra hn
      exact hz (ite_eq_right hn)
    have hne : i ≠ w := fun h => hi (h.symm ▸ hw)
    by_cases ht : i ∈ T
    · let A := kpSectionDeterminantCut n r i
      have hu := hunit.cut C i A
      rw [show A.linear n ((f₁) i) = (f₁) i from kpSectionDeterminantCut_linear i _] at hu
      exact ⟨_,_,hu,hdet,fun h => (hne h).elim,fun _ h => (h ht).elim,
        fun _ z hz => hint z (A.cover_ne hz).2, fun _ _ hz => (A.cover_ne hz).1⟩
    exact ⟨_,_,hunit,hdet,fun h => (hne h).elim,fun _ _ => ⟨rfl,rfl⟩,
      fun _ => hint,fun h => (ht h).elim⟩
  choose f u hf hdet haux htail hint hpow using hp
  refine ⟨f,u,hf,hdet,haux w rfl,?_,S,T,hv,hT,hd,hint,hpow⟩
  filter_upwards [S.finite_toSet.compl_mem_cofinite,T.finite_toSet.compl_mem_cofinite] with i hi hj
  exact htail i hi hj

namespace KPSectionAuxiliaries
variable {C} (P : KPSectionAuxiliaries C v w x)

/-- Every choice of factors at the distinguished and infinite places retains
the finite support hypotheses. -/
theorem support (hw : w ≠ v) {f : ∀ i : W, (L) i → ℂ} {u : ∀ i : W, (τ i).Extension → ℂ}
    (h : ∀ i ≠ v, f (.inl i) = P.f i ∧ u (.inl i) = P.u i) :
    KPSectionTensorSupport C f u := by
  refine ⟨⟨w, ?_, ?_⟩, P.S, P.T, P.detector, ?_, ?_⟩
  · rw [(h w hw).1]; exact P.cusp.powered
  · rw [(h w hw).2]; exact P.cusp.projected
  · intro i hi
    rw [(h i (fun he => hi (he.symm ▸ P.mem))).2]
    exact P.integral i hi
  · intro i hi
    rw [(h i (fun he => P.away _ hi (he.symm ▸ P.mem))).2]
    exact P.power i hi

/-- A further cut away from the cuspidal factor preserves all properties,
provided the cut retains the chosen power. -/
theorem cut (i : V) (hi : i ≠ w) (A : KPSectionCut ((L) (.inl i)))
    (hx : (B) i (x ^ n) ∈ A.carrier) :
    ∃ P' : KPSectionAuxiliaries C v w x,
      (∀ j ≠ i, P'.f j = P.f j ∧ P'.u j = P.u j) ∧
      P'.f i = A.linear n (P.f i) ∧ P'.u i = A.cover (τ (.inl i)) (P.u i) := by
  let f := Function.update P.f i (A.linear n (P.f i))
  let u := Function.update P.u i (A.cover (τ (.inl i)) (P.u i))
  have hf : f i = A.linear n (P.f i) := Function.update_self ..
  have hu : u i = A.cover (τ (.inl i)) (P.u i) := Function.update_self ..
  have he (j : V) (hj : j ≠ i) : f j = P.f j ∧ u j = P.u j :=
    ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩
  have hn (j : V) (z : (τ (.inl j)).Extension) (hz : u j z ≠ 0) : P.u j z ≠ 0 := by
    by_cases hj : j = i
    · subst j; rw [hu] at hz; exact (A.cover_ne hz).2
    rwa [← (he j hj).2]
  refine ⟨⟨f,u,?_,?_,?_,?_,P.S,P.T,P.mem,P.away,P.detector,
    fun j h z hz => P.integral j h z (hn _ _ hz),
    fun j h z hz => P.power j h z (hn _ _ hz)⟩,he,hf,hu⟩
  · intro j
    by_cases hj : j = i
    · subst j; rw [hf,hu]; exact (P.pair i).cut C i A
    rw [(he j hj).1,(he j hj).2]; exact P.pair j
  · intro j
    by_cases hj : j = i
    · subst j; rw [hf]; rw [map_pow] at hx; exact A.detects (P.detects i) hx
    rw [(he j hj).1]; exact P.detects j
  · rw [(he w hi.symm).1,(he w hi.symm).2]; exact P.cusp
  · filter_upwards [P.tail, (Set.finite_singleton i).compl_mem_cofinite] with j hj hne
    rw [(he j hne).1,(he j hne).2]; exact hj

end KPSectionAuxiliaries
end Langlands.KazhdanPatterson
