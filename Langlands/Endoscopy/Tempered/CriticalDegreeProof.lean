import Langlands.Endoscopy.Tempered.CriticalDegreeStatement
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Degree descent and the kernel test on each lift -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Real.RestrictedTrace Parameter Parameter.GlobalGL
open Langlands.Endoscopy.Classification

universe u v w i g r o a j k b t

namespace TablePlace
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} {ι : Type j} [Fintype ι]
  {L : LocalData ι P.x.G.Weil}

private theorem assemble_dim (R : P.StandardRow L) {U : Setting.{k,b}} (A : L.Simple U.C)
    (m : ι → ℕ) : degree (assemble A.entry m) = P.B.C.dimension (assemble R.block m) := by
  simp only [degree, ECR.Catalog.dimension, assemble, Multiset.map_bind,
    Multiset.map_replicate, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul,
    Block.degree, LocalData.Simple.entry, show ((1 : ℕ+) : ℕ) = 1 from rfl, mul_one, R.dim]

private theorem gl_pos {U : Setting.{k,b}} (A : L.Simple U.C) : 0 < degree A.glPart := by
  obtain ⟨j, hj⟩ := L.repeated
  have h : 0 < L.gl j := by
    have := L.split j
    have := L.discrete j
    omega
  simp only [degree, LocalData.Simple.glPart, assemble, Multiset.map_bind,
    Multiset.map_replicate, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul,
    Block.degree, LocalData.Simple.entry, show ((1 : ℕ+) : ℕ) = 1 from rfl, mul_one]
  change 0 < ∑ i, L.gl i * (L.rank i : ℕ)
  exact (Nat.mul_pos h (L.rank j).pos).trans_le
    (Finset.single_le_sum (f := fun i => L.gl i * (L.rank i : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

private theorem key_kind (P : TablePlace.{u,v,w,i,g,r,o,a}) (x : Key _) :
    (P.B.C.kind (P.B.P x).group).index = x.G.kind.index := by
  rw [P.B.kind, P.B.group_eq]

private theorem key_components (P : TablePlace.{u,v,w,i,g,r,o,a}) (x : Key _)
    (hx : 0 < x.G.degree) : (P.B.group x).identity.toSubgroup.index = x.G.kind.index := by
  exact (P.B.components (P.B.P x).group (by rw [P.B.group_eq]; exact hx)).trans (P.key_kind x)

end TablePlace

theorem criticalDegree : CriticalDegreeStatement.{u,v,w,i,g,r,o,a,j,k,b,t} := by
  intro P ι _ L R U _ A H hseed hA htests
  have hlocal : L.N = P.x.G.degree := by
    rw [← hA.degree_eq, LocalData.Simple.param, TablePlace.assemble_dim R (U := U),
      ← R.full, P.B.degree]
  have hgl : degree A.glPart = (List.ofFn (fun l => P.B.C.dim (P.p.gl l))).sum := by
    rw [LocalData.Simple.glPart, TablePlace.assemble_dim R (U := U), ← R.inducing,
      ECR.Catalog.dimension, Multiset.map_map, List.sum_ofFn, Finset.sum_eq_multiset_sum]
    rfl
  have hres : degree A.residual = P.p.residual.G.degree := by
    rw [LocalData.Simple.residual, TablePlace.assemble_dim R (U := U), ← R.residual, P.B.degree]
  have hpos := TablePlace.gl_pos (P := P) (U := U) A
  have hbal := P.p.balance
  have hlt : degree A.glPart < P.x.G.degree := by omega
  have hsm : P.p.residual.G.degree < P.x.G.degree := by omega
  have hn : ¬ Elliptic U.C U.seed := by
    rw [hseed]
    intro he
    obtain ⟨j, hj⟩ := L.repeated
    have hc := Multiset.nodup_iff_count_le_one.mp he.1 (A.entry j)
    rw [hA.mult] at hc
    exact hj.not_ge hc
  refine ⟨hlocal, H.degree.trans hlocal, hseed ▸ ?_, ?_, hgl, hres, ?_, ⟨hpos, hlt⟩,
    ?_, hsm, ?_, ?_, ?_, hn, ?_⟩
  · exact hA.degree_eq.trans hlocal
  · intro s hs e he
    have he' := hs e he
    rw [hseed] at he'
    obtain ⟨l, rfl⟩ := (hA.support e).mp he'
    simpa only [← hlocal, Block.degree, LocalData.Simple.entry,
      show ((1 : ℕ+) : ℕ) = 1 from rfl, mul_one] using L.smaller l
  · apply Nat.pos_of_ne_zero
    intro ht
    rw [P.p.empty ht] at hsm
    exact (lt_irrefl _ hsm)
  · intro l
    rw [hgl] at hlt
    exact (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨l, rfl⟩)).trans_lt hlt
  · rw [hseed]
    exact ⟨(hA.generated _).mpr ⟨L.gl, rfl⟩, (hA.generated _).mpr ⟨L.rem, rfl⟩⟩
  · exact ⟨P.B.components (P.B.P P.x).group (by rw [P.B.group_eq]; omega), P.key_kind P.x⟩
  · let d := P.D.choice P.x (P.p.component P.z)
    let y := d.pos.key
    let z := d.neg.key
    have h := (localFactors P.B).2.2 P.D P.x (P.p.component P.z)
    have hadd : y.G.degree + z.G.degree = P.x.G.degree := h.1
    have hi : P.targetIndex = y.G.kind.index * z.G.kind.index := by
      change (P.B.C.kind d.pos.factor.param.group).index *
        (P.B.C.kind d.neg.factor.param.group).index = _
      rw [← d.pos.eq, ← d.neg.eq, P.key_kind, P.key_kind]
    refine ⟨hadd, ?_, ?_, h.2.1, hi, ?_⟩
    · change y.G.degree < P.x.G.degree ↔ 0 < z.G.degree
      omega
    · change z.G.degree < P.x.G.degree ↔ 0 < y.G.degree
      omega
    · intro hy hz
      exact hi.trans (congrArg₂ Nat.mul (P.key_components y hy).symm (P.key_components z hz).symm)
  · intro p hp
    have hf : U.InFamily p := by
      unfold Setting.InFamily
      rw [hp, hseed, hA.degree_eq, H.degree]
      exact ⟨fun _ he => he, rfl⟩
    refine ⟨hf, fun hfin => ?_⟩
    have he : ¬ Elliptic U.C (U.standard p) := hp.symm ▸ hn
    exact ⟨htests.c p hf hfin he, fun hm => htests.mokC (H.series.trans hm) p hf hfin he⟩

end Langlands.Endoscopy.Tempered
