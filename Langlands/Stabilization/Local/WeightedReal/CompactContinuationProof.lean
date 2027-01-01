import Langlands.Stabilization.Local.WeightedReal.CompactContinuation
import Langlands.Stabilization.Local.WeightedReal.UnitaryContinuationProof
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Proof of strong continuation from compact types -/

noncomputable section

open Set Filter Langlands Langlands.Archimedean Langlands.RealReductive Langlands.GMFamily
open Langlands.Analysis.IsotypicBlockTrace Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

namespace CompactContinuation

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {X : Type*} [NormedAddCommGroup X]
  {U : Set X} {F : Submodule ℂ V}

private theorem strong (hF : Dense (F : Set V)) (B : X → V →ₗᵢ[ℂ] V)
    (h : ∀ v : F, Continuous (fun x => B x v)) (v : V) : Continuous (fun x => B x v) := by
  have hd : DenseRange F.subtype := hF.denseRange_val
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hd v (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hh⟩ := (Metric.continuousAt_iff (a := x)).mp (h u).continuousAt (ε / 3)
    (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  refine lt_of_le_of_lt (dist_triangle4 (B y v) (B y u) (B x u) (B x v)) ?_
  rw [(B y).isometry.dist_eq, (B x).isometry.dist_eq, dist_comm (u : V) v]
  change dist v (u : V) < ε / 3 at hu
  linarith [show dist (B y u) (B x u) < ε / 3 from hh hy]

private theorem inverse (B : X → V ≃ₗᵢ[ℂ] V) (hc : ∀ v, Continuous (fun x => B x v))
    (v : V) : Continuous (fun x => (B x).symm v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := (Metric.continuousAt_iff (a := x)).mp
    (hc ((B x).symm v)).continuousAt ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have h : dist (B y ((B x).symm v)) (B x ((B x).symm v)) < ε := hh hy
  change dist ((B y).symm v) ((B x).symm v) < ε
  rw [← (B y).isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply, dist_comm]
  rwa [LinearIsometryEquiv.apply_symm_apply] at h

variable [NormedSpace ℝ X]

private theorem extend [CompleteSpace V] (hd : Dense U) (hF : Dense (F : Set V))
    (T : X → V ≃ₗᵢ[ℂ] V)
    (h : ∀ v : F, ∃ g : X → V, AnalyticOnNhd ℝ g univ ∧ ∀ x ∈ U, g x = T x v) :
    ∃ B : X → V →ₗᵢ[ℂ] V, (∀ x ∈ U, ∀ v, B x v = T x v) ∧
      (∀ v, Continuous (fun x => B x v)) ∧ ∀ v : F, AnalyticOnNhd ℝ (fun x => B x v) univ := by
  choose g hg he using h
  have hc (v : F) : Continuous (g v) := (hg v).continuous
  let L (x : X) : F →ₗ[ℂ] V :=
    { toFun := fun v => g v x
      map_add' := by
        intro u v
        refine congrFun (Continuous.ext_on hd (hc (u + v)) ((hc u).add (hc v)) ?_) x
        intro y hy
        simp only [Pi.add_apply, he _ y hy, Submodule.coe_add, map_add]
      map_smul' := by
        intro c v
        refine congrFun (Continuous.ext_on hd (hc (c • v)) (continuous_const.smul (hc v)) ?_) x
        intro y hy
        change g (c • v) y = c • g v y
        simp only [he _ y hy, Submodule.coe_smul_of_tower, map_smul] }
  have dn : DenseRange F.subtype := hF.denseRange_val
  have hn (x : X) (v : F) : ‖L x v‖ = ‖F.subtype v‖ := by
    have hh : (fun y => ‖g v y‖) = fun _ => ‖(v : V)‖ := by
      apply Continuous.ext_on hd (hc v).norm continuous_const
      intro y hy
      simp only [he v y hy, LinearIsometryEquiv.norm_map]
    exact congrFun hh x
  let B (x : X) := (L x).extendOfIsometry dn (hn x)
  have heq (v : F) : (fun x => B x v) = g v := by
    funext x
    exact LinearMap.extendOfIsometry_eq (L x) dn (hn x) v
  refine ⟨B, ?_, strong hF B (fun v => (heq v).symm ▸ hc v), fun v => (heq v).symm ▸ hg v⟩
  intro x hx
  have hh : ⇑(B x) = ⇑(T x) := by
    apply Continuous.ext_on hF (B x).continuous (T x).continuous
    intro v hv
    exact (congrFun (heq ⟨v, hv⟩) x).trans (he _ x hx)
  exact congrFun hh

section Assembly

variable {I : Type*} (p : I → F →ₗ[ℂ] F)

private theorem assemble [CompleteSpace V] (hd : Dense U) (hF : Dense (F : Set V))
    (hs : ∀ v : F, ∃ s : Finset I, v = ∑ i ∈ s, p i v)
    (T : X → V ≃ₗᵢ[ℂ] V) (N : ∀ i, X → (p i).range ≃ₗᵢ[ℂ] (p i).range)
    (ha : ∀ i v, AnalyticOnNhd ℝ (fun x => N i x v) univ)
    (he : ∀ i, ∀ x ∈ U, ∀ v : (p i).range, (N i x v).val.val = T x v.val.val) :
    ∃ W : X → V ≃ₗᵢ[ℂ] V, EqOn W T U ∧
      (∀ v, Continuous (fun x => W x v) ∧ Continuous (fun x => (W x).symm v)) ∧
      (∀ v : F, AnalyticOnNhd ℝ (fun x => W x v) univ) ∧
      ∀ i x (v : (p i).range), (N i x v).val.val = W x v.val.val := by
  let j (i : I) := F.subtypeL.comp (p i).range.subtypeL
  have hag (i : I) (v : (p i).range) : AnalyticOnNhd ℝ (fun x => j i (N i x v)) univ := by
    intro x hx
    exact (((j i).restrictScalars ℝ).analyticAt _).comp (ha i v x hx)
  have ht (v : F) : ∃ g : X → V, AnalyticOnNhd ℝ g univ ∧ ∀ x ∈ U, g x = T x v := by
    obtain ⟨s, h⟩ := hs v
    let f (i : I) (x : X) := j i (N i x ((p i).rangeRestrict v))
    refine ⟨∑ i ∈ s, f i, fun x hx => s.analyticAt_sum (fun i _ => hag i _ x hx), ?_⟩
    intro x hx
    rw [Finset.sum_apply]
    have htv := congrArg ((T x).toLinearEquiv.toLinearMap.comp F.subtype) h
    rw [map_sum] at htv
    refine Eq.trans ?_ htv.symm
    apply Finset.sum_congr rfl
    exact fun i _ => he i x hx ((p i).rangeRestrict v)
  obtain ⟨B, hB, hc, hb⟩ := extend hd hF T ht
  have heq (i : I) (x : X) (v : (p i).range) : (N i x v).val.val = B x v.val.val := by
    refine congrFun (Continuous.ext_on hd (hag i v).continuous (hc v.val.val) ?_) x
    intro y hy
    exact (he i y hy v).trans (hB y hy _).symm
  have surj (x : X) : Function.Surjective (B x) := by
    intro v
    change v ∈ Set.range (B x)
    apply closure_minimal _ (B x).isometry.isClosedEmbedding.isClosed_range (hF v)
    intro u hu
    obtain ⟨s, hs'⟩ := hs ⟨u, hu⟩
    refine ⟨∑ i ∈ s, j i ((N i x).symm ((p i).rangeRestrict ⟨u, hu⟩)), ?_⟩
    rw [map_sum]
    have hsu := congrArg F.subtype hs'
    rw [map_sum] at hsu
    refine Eq.trans ?_ hsu.symm
    apply Finset.sum_congr rfl
    intro i _
    have hh := heq i x ((N i x).symm ((p i).rangeRestrict ⟨u, hu⟩))
    rw [LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh.symm
  let W (x : X) := LinearIsometryEquiv.ofSurjective (B x) (surj x)
  refine ⟨W, ?_, fun v => ⟨hc v, inverse W hc v⟩, hb, heq⟩
  intro x hx
  exact LinearIsometryEquiv.ext (hB x hx)

end Assembly

variable {K : Type u} [Group K]

private theorem restrictUnitary (τ : Representation ℂ K V)
    (hd : Dense ((FiniteVectors.subrepresentation τ).toSubmodule : Set V))
    [IsSemisimpleModule (MonoidAlgebra ℂ K) (FiniteVectors.representation τ).asModule]
    (i : KFiniteDual.Block (FiniteVectors.representation τ))
    [FiniteDimensional ℂ (KFiniteDual.proj i).range]
    (ℓ : V →L[ℂ] (KFiniteDual.proj i).range)
    (hℓ : ∀ v : (FiniteVectors.subrepresentation τ).toSubmodule, (ℓ v).val = KFiniteDual.proj i v)
    (T : V ≃ₗᵢ[ℂ] V) (ht : ∀ k v, T (τ k v) = τ k (T v)) :
    ∃ M : (KFiniteDual.proj i).range ≃ₗᵢ[ℂ] (KFiniteDual.proj i).range,
      (∀ v, ℓ (T v) = M (ℓ v)) ∧ ∀ v, (M v).val.val = T v.val.val := by
  let F := (FiniteVectors.subrepresentation τ).toSubmodule
  let ρ := FiniteVectors.representation τ
  let p : F →ₗ[ℂ] F := KFiniteDual.proj i
  let A : τ.IntertwiningMap τ :=
    { toLinearMap := T.toLinearEquiv.toLinearMap
      isIntertwining' := by intro k; exact LinearMap.ext (ht k) }
  let B := FiniteVectors.map A
  have hcomm (v : F) : p (B v) = B (p v) :=
    KFiniteDual.blockProj_comm i
      (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ B) v
  let j := F.subtypeL.comp p.range.subtypeL
  have eq : (fun v => j (ℓ (T v))) = (fun v => T (j (ℓ v))) := by
    apply Continuous.ext_on hd (j.continuous.comp (ℓ.continuous.comp T.continuous))
      (T.continuous.comp (j.continuous.comp ℓ.continuous))
    intro v hv
    let w : F := ⟨v, hv⟩
    change ((ℓ (B w)).val : V) = T (ℓ w).val.val
    rw [hℓ, hℓ]
    exact congrArg F.subtype (hcomm w)
  have hself (v : p.range) : ℓ (j v) = v := by
    apply Subtype.ext
    change (ℓ v.val).val = v.val
    rw [hℓ]
    obtain ⟨_, u, rfl⟩ := v
    exact KFiniteDual.proj_proj_self i u
  let L := ℓ.comp (T.toLinearIsometry.toContinuousLinearMap.comp j)
  have hj (v : p.range) : j (L v) = T (j v) := by
    have h := congrFun eq (j v)
    rwa [hself] at h
  have hn (v : p.range) : ‖L v‖ = ‖v‖ := by
    change ‖j (L v)‖ = ‖j v‖
    rw [hj, T.norm_map]
  let M : p.range →ₗᵢ[ℂ] p.range := ⟨L.toLinearMap, hn⟩
  have hs : Function.Surjective M :=
    LinearMap.surjective_of_injective (f := M.toLinearMap) M.injective
  refine ⟨LinearIsometryEquiv.ofSurjective M hs, ?_, hj⟩
  intro v
  apply Subtype.ext
  apply Subtype.ext
  exact (congrFun eq v).trans (hj (ℓ v)).symm

private theorem transitions {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E} {D : Set (StrongDual ℝ a)}
    {T : Finset E → StrongDual ℝ a → V ≃ₗᵢ[ℂ] V}
    (h : TransitionsOn (K := fun _ => V) Φ a T D)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : H → V) (hj : Function.Injective j) (M : Finset E → StrongDual ℝ a → H ≃ₗᵢ[ℂ] H)
    (he : ∀ S ∈ parabolics Φ a, ∀ x ∈ D, ∀ v, j (M S x v) = T S x (j v)) :
    TransitionsOn (K := fun _ => H) Φ a M D := by
  intro S hS R hR v hv x hx y hy hxy
  apply LinearIsometryEquiv.ext
  intro u
  have hi (z) (hz : z ∈ D) : j ((M R z).symm u) = (T R z).symm (j u) := by
    apply (T R z).injective
    rw [← he R hR z hz, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  apply hj
  change j (M S x ((M R x).symm u)) = j (M S y ((M R y).symm u))
  rw [he S hS x hx, he S hS y hy, hi x hx, hi y hy]
  exact DFunLike.congr_fun (h S hS R hR v hv x hx y hy hxy) (j u)

end CompactContinuation

open CompactContinuation in
set_option maxHeartbeats 1200000 in
/-- Continue the restrictions and assemble their common Hilbert space extension. -/
theorem compactContinuation : CompactContinuationStatement.{u,v,w,z} := by
  intro K _ V _ _ _ τ F ρ hF ss I p hp ℓ hℓ E _ _ _ Φ a n e ι l hr hn D ho hd hi
    T G j U ht hT hG
  classical
  let := hp.fin
  have hU : Dense U := hi.preimage e.toHomeomorph.isOpenMap
  have blocks (i : I) :
      ∃ N : Finset E → StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] (p i).range,
        RankOneTransitions (H := ↥(p i).range) (K := fun _ => ↥(p i).range) Φ a N ∧
        ∀ S ∈ parabolics Φ a, (∀ v, AnalyticOnNhd ℝ (fun x => N S x v) univ) ∧
          ∀ x ∈ U, (∀ v, ℓ i (T S x v) = N S x (ℓ i v)) ∧
            ∀ v : (p i).range, (N S x v).val.val = T S x v.val.val := by
    have hh (S) (hS : S ∈ parabolics Φ a) (x) (hx : x ∈ U) :=
      restrictUnitary τ hF i (ℓ i) (hℓ i) (T S x) (ht S hS x hx)
    let : Nonempty ((p i).range ≃ₗᵢ[ℂ] (p i).range) := ⟨LinearIsometryEquiv.refl ℂ _⟩
    choose! M hM using hh
    have hm := transitions hT (fun v : (p i).range => v.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) M (fun S hS x hx => (hM S hS x hx).2)
    have hg (S) (hS : S ∈ parabolics Φ a) (x) (hx : x ∈ U) :
        G i S (j x) = (M S x).toLinearIsometry.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      rw [(hG i S hS).2.2 x hx v, (hM S hS x hx).1]
      change M S x (ℓ i v.val.val) = M S x v
      congr 1
      apply Subtype.ext
      rw [hℓ]
      obtain ⟨_, t, rfl⟩ := v
      exact hp.idem i t
    obtain ⟨N, hN, he⟩ := unitaryContinuation (H := ↥(p i).range) (K := fun _ => ↥(p i).range)
      Φ a e l hr hn D ho hd hi (G i) M
      (fun S hS => ⟨(hG i S hS).1, (hG i S hS).2.1, hg S hS⟩) hm
    refine ⟨N, hN, fun S hS => ⟨(he S hS).2.2, ?_⟩⟩
    intro x hx
    rw [(he S hS).1 hx]
    exact hM S hS x hx
  choose N hN using blocks
  have full (S) (hS : S ∈ parabolics Φ a) :=
    assemble p hU hF hp.sum (T S) (fun i => N i S)
      (fun i => ((hN i).2 S hS).1) (fun i x hx => (((hN i).2 S hS).2 x hx).2)
  let : Nonempty (StrongDual ℝ a → V ≃ₗᵢ[ℂ] V) := ⟨fun _ => LinearIsometryEquiv.refl ℂ V⟩
  choose! W hW using full
  refine ⟨N, W, fun i => (hN i).1, ?_⟩
  intro S hS
  obtain ⟨he, hc, ha, hw⟩ := hW S hS
  refine ⟨he, hc, ha, ?_⟩
  intro i
  obtain ⟨han, hm⟩ := (hN i).2 S hS
  have hproj (x : StrongDual ℝ a) (v : V) : ℓ i (W S x v) = N i S x (ℓ i v) := by
    refine congrFun (Continuous.ext_on hU ((ℓ i).continuous.comp (hc v).1)
      (han (ℓ i v)).continuous ?_) x
    intro y hy
    exact (congrArg (fun B : V ≃ₗᵢ[ℂ] V => ℓ i (B v)) (he hy)).trans ((hm y hy).1 v)
  refine ⟨han, hproj, ?_, hw i⟩
  intro x v
  apply (N i S x).injective
  rw [← hproj, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

end Langlands.Stabilization.Local.WeightedReal
