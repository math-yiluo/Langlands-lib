import Langlands.Stabilization.Local.CompactThetaExtension
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Proof of the extension on almost compact classes -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.LeviChart
open HarmonicAnalysis HarishChandraSchwartz HeightChart Endoscopy.SimultaneousTransfer

universe u v w t r s k

variable (M : LeviChart.{u,v,w}) (G : LeviChart.{t,r,s}) (p : M.A → G.A)
    (T : G.orb.compact.Q →ₗ[ℂ] M.orb.almost.Q)

private theorem assemble_theta (hl : M.UniformAlmostLevel G (T.comp G.orb.compact.classOf))
    (x : G.orb.almost.Q) : ∃ y : M.orb.almost.Q, ∀ i : M.Index,
      M.orb.almost.eval i y = M.orb.almost.eval i (T (G.orb.component (p (M.orb.ht i)) x)) := by
  obtain ⟨f, rfl⟩ := G.orb.almost.kernel.mkQ_surjective x
  obtain ⟨K, hK⟩ := G.height.uniform_cut f
  obtain ⟨L, hL⟩ := hl K
  choose g hg he using fun y : M.A =>
    hL (G.height.slice (p y) f) (hK (point (p y))).2
  let N : CompactOpenSubgroup M.G :=
    ⟨L.1 ⊓ M.height.kernel, L.2.inter_right M.height.kernel.isClosed⟩
  let F := fun y => M.height.slice y (g y)
  have hF (y : M.A) : IsBiInvariant N.toSubgroup (F y) := by
    intro k hk l hl z
    simp only [F, slice_apply, M.height.height_bi hk.2 hl.2, hg y k hk.1 l hl.1]
  obtain ⟨u, hu, -⟩ := M.height.glue F ⟨N, hF⟩
  refine ⟨M.orb.almost.classOf u, fun i => ?_⟩
  change M.orb.value i (M.height.slice (M.orb.ht i) u) =
    M.orb.almost.eval i ((T.comp G.orb.compact.classOf) (G.height.slice (p (M.orb.ht i)) f))
  rw [hu, M.orb.atHeight, ← he]
  simp only [point, ↓reduceIte, one_mul]
  rfl

private def extendedTheta (hl : M.UniformAlmostLevel G (T.comp G.orb.compact.classOf)) :
    G.orb.almost.Q →ₗ[ℂ] M.orb.almost.Q where
  toFun x := (M.assemble_theta G p T hl x).choose
  map_add' x y := by
    apply (orbitalQuotient M.orb.almost).2
    intro i
    rw [map_add, (M.assemble_theta G p T hl _).choose_spec,
      (M.assemble_theta G p T hl x).choose_spec, (M.assemble_theta G p T hl y).choose_spec]
    simp only [map_add]
  map_smul' c x := by
    apply (orbitalQuotient M.orb.almost).2
    intro i
    rw [RingHom.id_apply, map_smul, (M.assemble_theta G p T hl _).choose_spec,
      (M.assemble_theta G p T hl x).choose_spec]
    simp only [map_smul]

private theorem eval_extended (hl : M.UniformAlmostLevel G (T.comp G.orb.compact.classOf))
    (x : G.orb.almost.Q) (i : M.Index) : M.orb.almost.eval i (M.extendedTheta G p T hl x) =
      M.orb.almost.eval i (T (G.orb.component (p (M.orb.ht i)) x)) :=
  (M.assemble_theta G p T hl x).choose_spec i

private theorem extended_spec (hl : M.UniformAlmostLevel G (T.comp G.orb.compact.classOf))
    (hh : M.AlmostHeight G p (T.comp G.orb.compact.classOf)) :
    M.ExtendsTheta G p T (M.extendedTheta G p T hl) := by
  constructor
  · intro x
    obtain ⟨f, rfl⟩ := G.orb.compact.kernel.mkQ_surjective x
    apply (orbitalQuotient M.orb.almost).2
    intro i
    rw [M.eval_extended]
    exact (hh f (point (p (M.orb.ht i))) i).trans (by simp [point, Tests.classOf])
  intro f b g hg i
  have he (a : G.A) : G.height.slice a g = b a • G.height.slice a f := by
    apply Subtype.ext
    change G.height.cut (point a) g.val = b a • G.height.cut (point a) f.val
    rw [hg, G.height.cut_point]
  rw [M.eval_extended, M.eval_extended]
  change M.orb.almost.eval i (T (G.orb.compact.classOf (G.height.slice (p (M.orb.ht i)) g))) =
    _ * M.orb.almost.eval i (T (G.orb.compact.classOf (G.height.slice (p (M.orb.ht i)) f)))
  rw [he, map_smul, map_smul, map_smul, smul_eq_mul]

private theorem eval_any_extension (U : G.orb.almost.Q →ₗ[ℂ] M.orb.almost.Q)
    (hu : M.ExtendsTheta G p T U) (x : G.orb.almost.Q) (i : M.Index) :
    M.orb.almost.eval i (U x) = M.orb.almost.eval i (T (G.orb.component (p (M.orb.ht i)) x)) := by
  obtain ⟨f, rfl⟩ := G.orb.almost.kernel.mkQ_surjective x
  let a := p (M.orb.ht i)
  have he := hu.2 f (point a) (G.height.includeTest (G.height.slice a f)) rfl i
  change M.orb.almost.eval i (U (G.orb.ofCompact (G.orb.compact.classOf (G.height.slice a f)))) =
    _ at he
  rw [hu.1, show point a (p (M.orb.ht i)) = 1 by simp [point, a], one_mul] at he
  exact he.symm

private theorem extension : ExtensionStatement.{u,v,w,t,r,s} := by
  intro M G p T hl hh
  refine ⟨⟨M.extendedTheta G p T hl, M.extended_spec G p T hl hh, ?_⟩, M.eval_any_extension G p T⟩
  intro U hu
  apply LinearMap.ext
  intro x
  apply (orbitalQuotient M.orb.almost).2
  intro i
  rw [M.eval_extended, M.eval_any_extension G p T U hu]

private def Control (F : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  M.UniformAlmostLevel G F ∧ M.AlmostHeight G p F

private theorem control_sub {F F' : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q}
    (h : M.Control G p F) (h' : M.Control G p F') : M.Control G p (F - F') := by
  constructor
  · intro K
    obtain ⟨L, hL⟩ := h.1 K
    obtain ⟨L', hL'⟩ := h'.1 K
    refine ⟨L.inf L', fun f hf => ?_⟩
    obtain ⟨g, hg, eg⟩ := hL f hf
    obtain ⟨g', hg', eg'⟩ := hL' f hf
    refine ⟨g - g', ?_, by rw [map_sub, eg, eg', LinearMap.sub_apply]⟩
    intro k hk l hl x
    change g.val (k * x * l) - g'.val (k * x * l) = g.val x - g'.val x
    rw [hg k hk.1 l hl.1, hg' k hk.2 l hl.2]
  · intro f b i
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, h.2, h'.2, mul_sub]

private theorem control_sum {ι : Type k} (s : Finset ι)
    (F : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q)
    (U : ι → SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q)
    (h : M.Control G p F) (hU : ∀ i ∈ s, M.Control G p (U i)) :
    M.Control G p (F - ∑ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty, sub_zero] using h
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm, ← sub_sub]
    exact M.control_sub G p (ih (fun j hj => hU j (mem_insert_of_mem hj)))
      (hU i (mem_insert_self ..))

private theorem control_comp (L : LeviChart.{t,r,s}) (pL : M.A → L.A) (q : L.A → G.A)
    (hproj : ∀ y, q (pL y) = p y)
    (θ : L.orb.compact.Q →ₗ[ℂ] M.orb.almost.Q) (c : SchwartzBruhat G.G →ₗ[ℂ] L.orb.compact.Q)
    (hθ : M.Control L pL (θ.comp L.orb.compact.classOf))
    (hc : L.orb.UniformLevel c ∧ L.orb.RespectsHeight G.height q c) :
    M.Control G p (θ.comp c) := by
  constructor
  · intro K
    obtain ⟨N, hN⟩ := hc.1 K
    obtain ⟨J, hJ⟩ := hθ.1 N
    refine ⟨J, fun f hf => ?_⟩
    obtain ⟨g, hg, eg⟩ := hN f hf
    rw [LinearMap.comp_apply, ← eg]
    exact hJ g hg
  · intro f b i
    obtain ⟨g, eg⟩ := L.orb.compact.kernel.mkQ_surjective (c f)
    change L.orb.compact.classOf g = c f at eg
    have hcut : c (G.height.compactCut b f) =
        L.orb.compact.classOf (L.height.compactCut (b ∘ q) g) := by
      apply (orbitalQuotient L.orb.compact).2
      intro j
      rw [hc.2, ← eg]
      exact (L.orb.atHeight j (b ∘ q) g).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hcut, ← eg, ← hproj]
    exact hθ.2 g (b ∘ q) i

private theorem recursion_extension : RecursionExtensionStatement.{u,v,w,t,r,s,k} := by
  intro M ι _ _ P C φ θ hr p q hq hφ hc
  have aux (j : ι) : M.Control (P j) (p j) ((θ j).comp (P j).orb.compact.classOf) := by
    induction j using (wellFounded_lt (α := ι)).induction with
    | h j ih =>
      let U := fun i => (θ i).comp (C.cφ i j)
      have e : (θ j).comp (P j).orb.compact.classOf =
          φ j - ∑ i ∈ univ.filter (· < j), U i := by
        apply LinearMap.ext
        intro f
        simp only [U, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply]
        exact hr j f
      rw [e]
      refine M.control_sum (P j) (p j) _ _ U (hφ j) fun i hi => ?_
      have hij := (mem_filter.mp hi).2
      exact M.control_comp (P j) (p j) (P i) (p i) (q i j) (hq i j hij)
        (θ i) (C.cφ i j) (ih i hij) (hc i j hij)
  intro j
  exact ⟨(aux j).1, (aux j).2, (extension M (P j) (p j) (θ j) (aux j).1 (aux j).2).1⟩

theorem compactThetaExtension : CompactThetaExtensionStatement.{u,v,w,t,r,s,k} :=
  ⟨extension, recursion_extension⟩

end Langlands.Stabilization.Local.LeviChart
