import Langlands.Endoscopy.CoTempered.CompactCoefficients
import Langlands.Endoscopy.CoTempered.CompactTests
import Langlands.Representation.Compact.Definitions

/-! # Finite compact orbits and meromorphy of the two composites -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology
universe g r t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

section
variable {S : Type t} (Y Z : Series.{g,r,t} S K) (o : S)

private theorem expansion (f : (Y.induced o).Sec) :
    ∃ (n : ℕ) (k : Fin n → K), ∀ l : Module.Dual ℂ (Z.induced o).Sec,
    ∃ ω : Fin n → Module.Dual ℂ Z.A, ∀ (s : S)
      (T : (Y.induced s).act.IntertwiningMap (Z.induced s).act),
      l (Z.chart s o (T (Y.chart o s f))) =
        ∑ i, ω i ((T (Y.chart o s f)).1.1 (k i).val) := by
  classical
  let a := fun k : K => (Y.induced o).act k.val f
  have hs : IsSmooth (Y.induced o).act := Induction.smoothInduced_smooth _ _
  let : Finite (Set.range a) :=
    Compact.finite_orbit_of_smooth (Y.induced o).act hs K Y.compact f
  let := Fintype.ofFinite (Set.range a)
  let n := Fintype.card (Set.range a)
  let e := Fintype.equivFin (Set.range a)
  let k : Fin n → K := fun i => (e.symm i).property.choose
  let q : K → Fin n := fun x => e ⟨a x, x, rfl⟩
  have hk (x : K) : a (k (q x)) = a x := by
    have hh : a (k (q x)) = (e.symm (q x)).val := (e.symm (q x)).property.choose_spec
    rw [hh]
    simp [q]
  let pull : (Fin n → Z.A) →ₗ[ℂ] (K → Z.A) :=
    { toFun := fun u x => u (q x), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  refine ⟨n, k, fun l => ?_⟩
  let L := (Z.extendDual o l).comp pull
  refine ⟨fun i => L.comp (LinearMap.single ℂ (fun _ : Fin n => Z.A) i), fun s T => ?_⟩
  let v := T (Y.chart o s f)
  let u : Fin n → Z.A := fun i => v.1.1 (k i).val
  have he (x : K) : v.1.1 x.val = (T (Y.chart o s (a x))).1.1 1 := by
    dsimp only [a]
    rw [Y.chart_act o s x f, Representation.IntertwiningMap.isIntertwining]
    change v.1.1 x.val = v.1.1 (1 * x.val)
    rw [one_mul]
  have hu : pull u = Z.restrict s v := by
    funext x
    change v.1.1 (k (q x)).val = v.1.1 x.val
    rw [he (k (q x)), hk, he x]
  change l (Z.chart s o v) = ∑ i, L (LinearMap.single ℂ (fun _ : Fin n => Z.A) i (u i))
  rw [← map_sum]
  have hi : (∑ i, LinearMap.single ℂ (fun _ : Fin n => Z.A) i (u i)) = u :=
    Finset.univ_sum_single u
  rw [hi]
  change l (Z.chart s o v) = Z.extendDual o l (pull u)
  rw [hu, Z.extendDual_restrict]
end

private theorem punctured {d : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : ∃ s, d s ≠ 0) (t : ℂ) : ∀ᶠ s in 𝓝[≠] t, d s ≠ 0 := by
  obtain ⟨x, hx⟩ := hn
  by_contra h
  have hz : ∃ᶠ s in 𝓝[≠] t, d s = 0 := h
  exact hx (hd.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ t) hz (Set.mem_univ x))

private theorem quotient {d h c : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : ∃ s, d s ≠ 0) (hh : AnalyticOnNhd ℂ h Set.univ)
    (he : ∀ s, d s ≠ 0 → d s * c s = h s) :
    MeromorphicOn c Set.univ ∧ ∀ t, d t ≠ 0 → ContinuousAt c t := by
  have eq (s : ℂ) (hs : d s ≠ 0) : (h / d) s = c s := by
    rw [Pi.div_apply, ← he s hs, mul_div_cancel_left₀ _ hs]
  constructor
  · intro t ht
    exact ((hh t ht).meromorphicAt.div (hd t ht).meromorphicAt).congr
      ((punctured hd hn t).mono eq)
  · intro t ht
    have hc := (hd t (Set.mem_univ _)).continuousAt
    exact ((hh t (Set.mem_univ _)).continuousAt.div hc ht).congr
      ((hc.eventually_ne ht).mono eq)

private theorem regular_values {Y Z : Series.{g,r,0} ℂ K}
    {T : ∀ s, (Y.induced s).act.IntertwiningMap (Z.induced s).act}
    (h : Y.ClearedValues Z T) :
    let c := fun (f : (Y.induced 0).Sec) (l : Module.Dual ℂ (Z.induced 0).Sec) (s : ℂ) =>
      l (Z.chart s 0 (T s (Y.chart 0 s f)))
    (∀ f l, MeromorphicOn (c f l) Set.univ) ∧
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ f l, ContinuousAt (c f l) s := by
  intro c
  obtain ⟨d, hd, hn, hc⟩ := h
  have hh (f l) : MeromorphicOn (c f l) Set.univ ∧
      ∀ t, d t ≠ 0 → ContinuousAt (c f l) t := by
    obtain ⟨n, k, hk⟩ := expansion Y Z 0 f
    obtain ⟨ω, he⟩ := hk l
    choose a ha hval using fun i => hc f (k i) (ω i)
    refine quotient hd hn (Finset.analyticOnNhd_sum Finset.univ (fun i _ => ha i)) ?_
    intro s hs
    unfold c
    rw [he s (T s), Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hval i s hs
  exact ⟨fun f l => (hh f l).1, (punctured hd hn 0).mono fun s hs f l => (hh f l).2 s hs⟩

/-- Uniform finite evaluation and the meromorphy criterion in the compact diagram. -/
theorem compactCoefficients : CompactCoefficientsStatement.{g,r,t} := by
  intro G _ _ _ _ K
  refine ⟨fun Y Z o f => expansion Y Z o f, ?_⟩
  intro D B hm hb
  have h := regular_values hm
  have h₀ := regular_values hb
  let J : ∀ s, Raw (D.fiber s) := fun s => ⟨D.maximal s, B s⟩
  have he (f l) : D.charts.afterInclusion J f l = fun s =>
      l (D.right.P₀.chart s 0 (B s (D.left.P₀.chart 0 s (D.left.includeImage 0 f)))) := by
    funext s
    unfold Charts.afterInclusion
    rw [D.intermediate.left]
    rfl
  let ℓ := fun l : Module.Dual ℂ (D.fiber 0).right.P₀.Sec =>
    l.comp (D.right.includeImage 0).toLinearMap
  have he' (f l) : D.charts.beforeInclusion J f l = fun s =>
      ℓ l (D.wI.chart s 0 (D.maximal s (D.I.chart 0 s f))) := by
    funext s
    unfold Charts.beforeInclusion
    rw [D.intermediate.right]
    rfl
  change D.charts.RawRegular J
  constructor
  · intro f l
    rw [he, he']
    exact ⟨h₀.1 (D.left.includeImage 0 f) l, h.1 f (ℓ l)⟩
  · filter_upwards [h.2, h₀.2] with s hs hs₀
    intro f l
    rw [he, he']
    exact ⟨hs₀ (D.left.includeImage 0 f) l, hs f (ℓ l)⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
