import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantInterpolation

/-! # The simultaneous stable and signed image on elliptic SL₂ traces -/

noncomputable section
open scoped CategoryTheory.MonObj QuadraticAlgebra
open Langlands.Global Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

local instance (E : Quadratics K) : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩

open scoped Classical in
/-- The sign in trace coordinates, independent of the point above the trace. -/
def traceSign (T : TraceIndex p) (t : EllipticTrace K)
    (a : AdelicClasses K (group K) (T.cl t)) : ℂ :=
  if a ∈ Set.range (Langlands.Stabilization.Elliptic.localize K (group K) (T.cl t))
    then 1 else -1

theorem weight_fibre (E : Quadratics K) (z : RegularPoints (p E).d)
    (a : AdelicClasses K (group K) (T.cl (T.tr ⟨E,z⟩))) :
    weight true (fibre T E z a) = traceSign T (T.tr ⟨E,z⟩) a := by
  classical
  let L := Classical.choice (labels_nonempty adelicTrace z.val z.property)
  change SL2.sign (p E).d (L.adelic (T.atPoint E z a)) = _
  rw [sign_adelic_eq z.val z.property L]
  exact if_congr (mem_range_localize_cast (T.cl_spec E z) a) rfl rfl

theorem traceSign_both (T : TraceIndex p) (t : EllipticTrace K) :
    (∃ a, traceSign T t a = 1) ∧ (∃ b, traceSign T t b = -1) := by
  obtain ⟨⟨E,z⟩, rfl⟩ := T.above t
  obtain ⟨q, hq⟩ := exists_sign_eq_neg_one (p E).d
  refine ⟨⟨(fibre T E z).symm 1, ?_⟩, ⟨(fibre T E z).symm q, ?_⟩⟩
  · rw [← weight_fibre, Equiv.apply_symm_apply]
    exact map_one (SL2.sign (p E).d)
  · rw [← weight_fibre, Equiv.apply_symm_apply]
    exact hq

variable (M : OrbitalData T dg) (f : AdelicGroupPoints K (group K) → ℂ)

def signed (t : EllipticTrace K) : ℂ :=
  ∑' a, traceSign T t a * M.value f t a

theorem total_true (E : Quadratics K) (z : RegularPoints (p E).d) :
    total M f true E z = signed M f (T.tr ⟨E,z⟩) :=
  tsum_congr fun a => congrArg (· * M.value f _ a) (weight_fibre E z a)

theorem pair_support_finite (hf : HasCompactSupport f) :
    (Function.support (M.stable f)).Finite ∧ (Function.support (signed M f)).Finite := by
  have h := (M.value_support_finite strongIndex regularOrbitFiniteness f hf).image Sigma.fst
  have hzero : ∀ t ∉ Sigma.fst '' Function.support (fun i : AdelicOrbit.Index T =>
      M.value f i.1 i.2), M.value f t = 0 := by
    intro t ht
    funext a
    exact Classical.byContradiction fun ha => ht ⟨⟨t,a⟩, ha, rfl⟩
  constructor
  · refine h.subset fun t ht => ?_
    by_contra hn
    exact ht (by simp [OrbitalData.stable, hzero t hn])
  · refine h.subset fun t ht => ?_
    by_contra hn
    exact ht (by simp [signed, hzero t hn])

open scoped Classical in
private def twoClasses {X : Type*} (a b : X) (s y : ℂ) (x : X) : ℂ :=
  if x = a then (s + y) / 2 else if x = b then (s - y) / 2 else 0

private theorem sum_twoClasses {X : Type*} (e : X → ℂ) {a b : X} (ha : e a = 1)
    (hb : e b = -1) (s y : ℂ) :
    (∑' x, twoClasses a b s y x) = s ∧ (∑' x, e x * twoClasses a b s y x) = y := by
  classical
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    norm_num at ha
  have hz : ∀ x ∉ ({a,b} : Finset X), twoClasses a b s y x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [twoClasses, hx.1, hx.2]
  rw [tsum_eq_sum hz, tsum_eq_sum (s := {a,b}) (fun x hx => by rw [hz x hx, mul_zero])]
  simp only [Finset.sum_pair hab, twoClasses, ite_true, ite_eq_right hab.symm, ha, hb]
  constructor <;> ring

/-- Stable and signed traces can be prescribed independently, with one group test. -/
theorem exists_pair_iff (s y : EllipticTrace K → ℂ) :
    (∃ g : AdelicGroupPoints K (group K) → ℂ, Continuous g ∧ HasCompactSupport g ∧
      M.stable g = s ∧ signed M g = y) ↔
      (Function.support s).Finite ∧ (Function.support y).Finite := by
  classical
  constructor
  · rintro ⟨g, -, hg, rfl, rfl⟩
    exact pair_support_finite M g hg
  rintro ⟨hs, hy⟩
  choose a ha using fun t => (traceSign_both T t).1
  choose b hb using fun t => (traceSign_both T t).2
  let w : AdelicOrbit.Index T → ℂ :=
    fun i => twoClasses (a i.1) (b i.1) (s i.1) (y i.1) i.2
  have hw : (Function.support w).Finite := by
    have h := hs.union hy
    refine ((h.image (fun t => (⟨t,a t⟩ : AdelicOrbit.Index T))).union
      (h.image (fun t => (⟨t,b t⟩ : AdelicOrbit.Index T)))).subset ?_
    rintro ⟨t,x⟩ hx
    have ht : t ∈ Function.support s ∪ Function.support y := by
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      exact hx (by simp [w, twoClasses, hn.1, hn.2])
    by_cases hxa : x = a t
    · exact Or.inl ⟨t, ht, by rw [hxa]⟩
    by_cases hxb : x = b t
    · exact Or.inr ⟨t, ht, by rw [hxb]⟩
    exact (hx (by simp [w, twoClasses, hxa, hxb])).elim
  obtain ⟨g, hc, hg, he⟩ := AdelicOrbit.exists_test M w hw
  have hv : ∀ t, M.value g t = twoClasses (a t) (b t) (s t) (y t) :=
    fun t => funext fun x => he ⟨t,x⟩
  refine ⟨g, hc, hg, funext fun t => ?_, funext fun t => ?_⟩
  · rw [OrbitalData.stable, hv]
    exact (sum_twoClasses _ (ha t) (hb t) (s t) (y t)).1
  · rw [signed, hv]
    exact (sum_twoClasses _ (ha t) (hb t) (s t) (y t)).2

variable (h : TorusFunctions p)

/-- Restriction to the regular rational points on all tori at once. -/
def restriction (u : TorusPoints p) : ℂ := SL2.torusValue h u.1 u.2

/-- Compatibility required of a family of regular rational evaluations. -/
def Invariant (h : TorusFunctions p) : Prop :=
  ∀ (E : Quadratics K) (z w : RegularPoints (p E).d), w.val = z.val⁻¹ →
    SL2.torusValue h E w = SL2.torusValue h E z

theorem invariant_iff (T : TraceIndex p) :
    Invariant h ↔ ∀ u v : TorusPoints p, T.tr u = T.tr v → restriction h u = restriction h v := by
  constructor
  · rintro hi u ⟨E,z⟩ hu
    obtain ⟨w, hw, -, he⟩ := T.fibre E z
    rcases (he u).mp hu with rfl | rfl
    · rfl
    · exact hi E z w hw
  · intro hi E z w hw
    obtain ⟨v, hv, -, he⟩ := T.fibre E z
    have h' : w = v := Subtype.ext (hw.trans hv.symm)
    exact hi ⟨E,w⟩ ⟨E,z⟩ ((he _).mpr (Or.inr (by rw [h'])))

theorem matchesTori_iff_signed :
    M.MatchesTori f h ↔ restriction h = signed M f ∘ T.tr := by
  rw [matchesTori_iff]
  constructor
  · intro hm
    funext u
    exact (hm u.1 u.2).trans (total_true M f u.1 u.2)
  · intro hm E z
    exact (congrFun hm ⟨E,z⟩).trans (total_true M f E z).symm

/-- Exact joint image with the stable table fixed and all torus tests prescribed. -/
theorem exists_matchesTori_iff (s : EllipticTrace K → ℂ) :
    (∃ g : AdelicGroupPoints K (group K) → ℂ, Continuous g ∧ HasCompactSupport g ∧
      M.stable g = s ∧ M.MatchesTori g h) ↔
    (Function.support s).Finite ∧ (Function.support (restriction h)).Finite ∧ Invariant h := by
  constructor
  · rintro ⟨g, -, hg, rfl, hm⟩
    have he := (matchesTori_iff_signed M g h).mp hm
    refine ⟨(pair_support_finite M g hg).1, ?_, (invariant_iff h T).mpr ?_⟩
    · have ht : restriction h = fun u => total M g true u.1 u.2 :=
        funext fun u => (matchesTori_iff M g h).mp hm u.1 u.2
      rw [ht]
      exact total_support_finite M g hg true
    · intro u v huv
      rw [he, Function.comp_apply, Function.comp_apply, huv]
  · rintro ⟨hs, hh, hi⟩
    let y := fun t => restriction h (T.above t).val
    have hy : (Function.support y).Finite :=
      (hh.image T.tr).subset fun t ht => ⟨(T.above t).val, ht, (T.above t).property⟩
    obtain ⟨g, hc, hg, he, hv⟩ := (exists_pair_iff M s y).mpr ⟨hs, hy⟩
    refine ⟨g, hc, hg, he, (matchesTori_iff_signed M g h).mpr ?_⟩
    rw [hv]
    exact funext fun u => (invariant_iff h T).mp hi u _ (T.above (T.tr u)).property.symm

/-- With a compact stable test, the only constraints on the torus values are
finite support across all regular rational points and inversion symmetry. -/
theorem exists_obstruction_iff (R : Representatives T) (χ : Characters R)
    (hχ : IsObstructionFamily R χ) (hf : HasCompactSupport f) :
    (∃ g : AdelicGroupPoints K (group K) → ℂ, Continuous g ∧ HasCompactSupport g ∧
      MatchesByObstruction R χ M g f h) ↔
    (Function.support (restriction h)).Finite ∧ Invariant h := by
  refine Iff.trans ?_ ((exists_matchesTori_iff M h (M.stable f)).trans
    (and_iff_right (pair_support_finite M f hf).1))
  refine exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [((matching globalTorusTateNakayama K p T).2 R).2.2 χ hχ |>.2 dg M g f h]
  exact and_congr (by rw [eq_comm (a := M.stable g), funext_iff]) Iff.rfl

theorem restriction_finite (hh : FiniteTests h) : (Function.support (restriction h)).Finite := by
  have he := (AdelicTorus.exists_tests_iff (p := p) (SL2.torusValue h)).mp
    ⟨h, hh.1, fun _ _ => rfl⟩
  let s : Quadratics K → Set (TorusPoints p) :=
    fun E => Sigma.mk E '' Function.support (SL2.torusValue h E)
  refine (hh.2.biUnion (t := s) fun E _ => (he E).image (Sigma.mk E)).subset ?_
  rintro ⟨E,z⟩ hz
  have hn : h E ≠ 0 := by
    intro h0
    apply Function.mem_support.mp hz
    change SL2.torusValue h E z = 0
    rw [SL2.torusValue, h0]
    rfl
  exact Set.mem_iUnion₂.mpr ⟨E, hn, z, hz, rfl⟩

/-- One test works simultaneously in all obstruction coordinates. -/
theorem exists_simultaneous_iff (hf : HasCompactSupport f) (hh : FiniteTests h) :
    (∃ g : AdelicGroupPoints K (group K) → ℂ, Continuous g ∧ HasCompactSupport g ∧
      ∀ (R : Representatives T) (χ : Characters R), IsObstructionFamily R χ →
        MatchesByObstruction R χ M g f h) ↔ Invariant h := by
  obtain ⟨⟨R⟩, hm⟩ := matching globalTorusTateNakayama K p T
  constructor
  · rintro ⟨g, hc, hg, he⟩
    obtain ⟨χ, hχ, -⟩ := (hm R).2.1
    exact ((exists_obstruction_iff M f h R χ hχ hf).mp ⟨g, hc, hg, he R χ hχ⟩).2
  · intro hi
    obtain ⟨g, hc, hg, hs, he⟩ := (exists_matchesTori_iff M h (M.stable f)).mpr
      ⟨(pair_support_finite M f hf).1, restriction_finite h hh, hi⟩
    refine ⟨g, hc, hg, fun R' χ hχ => ?_⟩
    exact ((hm R').2.2 χ hχ |>.2 dg M g f h).mpr ⟨congrFun hs.symm, he⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
