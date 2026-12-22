import Langlands.Endoscopy.CoTempered.ReflectionSpecialization
import Langlands.Endoscopy.CoTempered.MaximalValuesProof
import Langlands.Endoscopy.CoTempered.ReflectionInverseOnProof
import Langlands.Endoscopy.CoTempered.CompactSpecializationProof
import Langlands.Endoscopy.CoTempered.MaximalReflectionProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Filter _root_.Topology MeasureTheory
open MaximalReflection ReflectionInverseOn

universe g v

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K)
  (w : Lift A.D A.D)

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] (β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ)

set_option maxHeartbeats 1600000 in
omit [BorelSpace G] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] in
private theorem both_isometries
    {b c : Lift A.D A.D} (q : LiftProduct w b c) (hc : c.rep = 1)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind ((w).act (A.family s))))
    (T : ∀ s, (A.D.ind ((w).act (A.family s))).IntertwiningMap
      (A.D.ind (b.act ((w).act (A.family s)))))
    (hinv : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, returnOperator q hc A.family T s ((1 : ℂ) • R s f) = f) ∧
      ∀ g, (1 : ℂ) • R s (returnOperator q hc A.family T s g) = g)
    (hadj : ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K.toSubgroup ν β _ ((1 : ℂ) • R s f) g =
      pairing K.toSubgroup ν β _ f (returnOperator q hc A.family T s g)) :
    (∀ᶠ s in imaginaryAxis, ∀ f, pairing K.toSubgroup ν β _ (R s f) (R s f) =
      pairing K.toSubgroup ν β _ f f) ∧
    (∀ᶠ s in imaginaryAxis, ∀ g, pairing K.toSubgroup ν β _ (T s g) (T s g) =
      pairing K.toSubgroup ν β _ g g) := by
  simp only [one_smul] at hinv hadj
  constructor
  · filter_upwards [imaginaryAxis_le hinv, hadj] with s hi ha f
    rw [ha, hi.1]
  · filter_upwards [imaginaryAxis_le hinv, hadj] with s hi ha g
    have h := ha (returnOperator q hc A.family T s g) g
    rw [hi.2] at h
    exact h.symm

set_option maxHeartbeats 2500000 in
private theorem specializeWeyl (x : Lift A.D A.D) [MeasurableSpace x.domain] (ρ : Measure x.domain)
    (a : A.D.M → ℝ) (mult : ℂ → ℂ) (U : Set ℂ)
    (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate x).induced s).act)
    (hline : IsLine A.family a) (hb : IsInner β)
    (ha : IsAdmissible (A.induced 0).act) (ht : IsAdmissible ((A.translate x).induced 0).act)
    (hR : A.ClearedValues (A.translate x) R)
    (hu : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U)
    (hJ : ∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (x.act (A.family s))),
      x.Realizes (A.family s) ρ J ∧ ∀ f, R s f = mult s • J f)
    (hi : ∀ᶠ s in imaginaryAxis, ∀ f, pairing K.toSubgroup ν β (x.act (A.family s)) (R s f) (R s f) =
      pairing K.toSubgroup ν β (A.family s) f f) :
    ∃ S : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate x).induced s).act,
      (∀ s, s ≠ 0 → S s = R s) ∧ A.ClearedValues (A.translate x) S ∧
      Normalized K.toSubgroup x A.family ρ (fun s => (mult s)⁻¹) S Set.univ U ∧
      Charts.Holomorphic A.induced (A.translate x).induced (A.chart 0) ((A.translate x).chart 0) S := by
  let B := A.translate x
  let P := core (D := A.D) (K := K.toSubgroup) (σ₀ := A.family 0) A.iwasawa A.compact
    K.isOpen ν β hb (LinearEquiv.refl ℂ _)
  let Q := core (D := A.D) (K := K.toSubgroup) (σ₀ := x.act (A.family 0)) A.iwasawa A.compact
    K.isOpen ν β hb (LinearEquiv.refl ℂ _)
  have hB : IsLine B.family (a ∘ x.levi.symm) := fun s m => hline s (x.levi.symm m)
  have hfreq : ∀ f, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
      Q.inner (A.inChart B R s f) (A.inChart B R s f) = P.inner f f := by
    intro f
    apply UnitaryGerm.frequent_of_axis
    filter_upwards [axis_le_imaginaryAxis hi] with s hs
    let v := A.chart 0 s f
    let y := R s v
    change pairing K.toSubgroup ν β (x.act (A.family 0)) (B.chart s 0 y) (B.chart s 0 y) =
      pairing K.toSubgroup ν β (A.family 0) f f
    refine Eq.trans ?_ ((hs v).trans ?_)
    · exact pairing_congr β K.isOpen ν (fun k => B.chart_eval s 0 y k)
        (fun k => B.chart_eval s 0 y k)
    · exact pairing_congr β K.isOpen ν (fun k => A.chart_eval 0 s f k)
        (fun k => A.chart_eval 0 s f k)
  obtain ⟨S,hS,hc,hv,hh⟩ := (compactSpecialization A B R hR).2 a _ P Q hline hB ha ht hfreq
  refine ⟨S,hS,hc,?_,hh⟩
  have hj : ∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (x.act (A.family s))),
      x.Realizes (A.family s) ρ J ∧ ∀ f, S s f = mult s • J f := by
    intro s hs
    rw [hS s (fun h => h₀ (h ▸ hs))]
    exact hJ s hs
  exact (maximalValues A x ρ a mult Set.univ U S hline hc isOpen_univ
    isPreconnected_univ trivial (Set.subset_univ _) hu hne hj).mpr hv

set_option maxHeartbeats 3800000 in
private theorem specialize_cleared (x : Lift A.D A.D) [MeasurableSpace x.domain] (ρ : Measure x.domain)
    (a : A.D.M → ℝ) (mult : ℂ → ℂ) (U : Set ℂ)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (x.act (A.family s))))
    (hline : IsLine A.family a) (hb : IsInner β)
    (ha : IsAdmissible (A.D.ind (A.family 0))) (ht : IsAdmissible (A.D.ind (x.act (A.family 0))))
    (h : ClearedIntegral A x ρ mult U R)
    (hi : ∀ᶠ s in imaginaryAxis, ∀ f, pairing K.toSubgroup ν β (x.act (A.family s)) (R s f) (R s f) =
      pairing K.toSubgroup ν β (A.family s) f f) :
    ∃ S, RegularWeyl A x ρ mult U R S := by
  obtain ⟨hr,ho,hne,h₀,hJ⟩ := h
  exact specializeWeyl A ν β x ρ a mult U R hline hb ha ht hr ho hne h₀ hJ hi

omit [MeasurableSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] in
private theorem doubleAdmissible {b c : Lift A.D A.D} (q : LiftProduct w b c) (hc : c.rep = 1)
    (ha : IsAdmissible (A.D.ind (A.family 0))) :
    IsAdmissible (A.D.ind (b.act ((w).act (A.family 0)))) := by
  rw [← q.act, act_of_rep_eq_one hc]
  exact ha

set_option maxHeartbeats 2500000 in
omit [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] in
private theorem specialized_pair
    {b c : Lift A.D A.D} (q : LiftProduct w b c) (hc : c.rep = 1)
    [MeasurableSpace (w).domain]
    (ρ : Measure (w).domain) (hν : ν.IsHaarMeasure)
    (a : A.D.M → ℝ) (r : ℂ → ℂ) (U : Set ℂ)
    (R S : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind ((w).act (A.family s))))
    (T V : ∀ s, (A.D.ind ((w).act (A.family s))).IntertwiningMap
      (A.D.ind (b.act ((w).act (A.family s)))))
    (hline : IsLine A.family a) (hca : Continuous a) (hma : ∀ m n, a (m * n) = a m + a n)
    (hb : IsInner β) (ha : IsAdmissible (A.D.ind (A.family 0)))
    (ht : IsAdmissible (A.D.ind ((w).act (A.family 0))))
    (hS : ∀ s, s ≠ 0 → S s = R s) (hV : ∀ s, s ≠ 0 → V s = T s)
    (hn : Normalized K.toSubgroup w A.family ρ r S Set.univ U) (hn' : Continued K.toSubgroup V)
    (hinv : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, returnOperator q hc A.family T s ((1 : ℂ) • R s f) = f) ∧
      ∀ g, (1 : ℂ) • R s (returnOperator q hc A.family T s g) = g)
    (hadj : ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K.toSubgroup ν β _ ((1 : ℂ) • R s f) g =
      pairing K.toSubgroup ν β _ f (returnOperator q hc A.family T s g)) :
    SpecializedPair S (returnOperator q hc A.family V) K.toSubgroup ν β := by
  obtain ⟨ls,ε,hw,rfl⟩ : ∃ (ls ε : G) (hw : ∀ g : G, g ∈ A.D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ A.D.M),
      w = titsLift A.D ls ε hw := by
    refine ⟨w.rep, 1, by simpa using w.carries, ?_⟩
    cases w
    simp [titsLift]
  let L := returnOperator q hc A.family V
  have hl : Continued K.toSubgroup L := ⟨hn'.meromorphic,hn'.value⟩
  have he : ∀ᶠ s in 𝓝[≠] (0 : ℂ), S s = R s ∧ L s = returnOperator q hc A.family T s := by
    filter_upwards [self_mem_nhdsWithin] with s h
    refine ⟨hS s h, ?_⟩
    unfold L returnOperator
    erw [hV s h]
  have hj := maximalReflectionGeneral A.D K.toSubgroup ν ls ε hw A.family a β ρ r
    (fun _ => 1) Set.univ U S L A.compact K.isOpen A.iwasawa hν hline hca hma ha ht hb
    A.exists_flat (A.exists_flat_translate _) hn analyticAt_const one_ne_zero hl
  have hx := hj (by
    filter_upwards [he, hinv] with s hs' hi
    erw [hs'.1,hs'.2]
    exact hi) (by
    filter_upwards [imaginaryAxis_le he, hadj] with s hs' hi
    erw [hs'.1,hs'.2]
    exact hi)
  obtain ⟨hbij,hleft,hright,hiso⟩ := hx.2.2
  simp only [one_smul] at hleft hright hiso
  refine ⟨hbij,⟨Function.LeftInverse.injective hright,Function.RightInverse.surjective hleft⟩,
    hleft,hright,?_,hiso⟩
  intro f g
  have h := hiso f (L 0 g)
  rw [hright] at h
  exact h

end

set_option maxHeartbeats 5200000 in
theorem reflectionSpecialization : ReflectionSpecializationStatement.{g,v} := by
  intro G _ _ _ _ _ _ K A w b c q hc mw mb ρ ρ' m m' U U' ν hν a β R T
    hline hca hma hb ha ht hR hT hi hj
  unfold PuncturedInverse at hi
  unfold AxisAdjoint at hj
  have hinv : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, returnOperator q hc A.family T s ((1 : ℂ) • R s f) = f) ∧
      ∀ g, (1 : ℂ) • R s (returnOperator q hc A.family T s g) = g := by
    simpa only [one_smul] using hi
  have hadj : ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K.toSubgroup ν β _ ((1 : ℂ) • R s f) g =
      pairing K.toSubgroup ν β _ f (returnOperator q hc A.family T s g) := by
    simpa only [one_smul] using hj
  obtain ⟨hf,hg⟩ := both_isometries A w ν β q hc R T hinv hadj
  obtain ⟨S,hS⟩ := specialize_cleared A ν β w ρ a m U R hline hb ha ht hR hf
  have h₂ := doubleAdmissible A w q hc ha
  obtain ⟨V,hV⟩ := @specialize_cleared G _ _ _ _ K (A.translate w) _ _ ν _ _ β b mb ρ'
    (a ∘ w.levi.symm) m' U' T (fun s z => hline s (w.levi.symm z)) hb ht h₂ hT hg
  have hv : Continued K.toSubgroup V := by
    have h := hV.2.2.1
    cases h
    assumption
  exact ⟨S,V,hS,hV,specialized_pair A w ν β q hc ρ hν a _ U R S T V hline hca hma hb ha ht
    hS.1 hV.1 hS.2.2.1 hv hinv hadj⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
