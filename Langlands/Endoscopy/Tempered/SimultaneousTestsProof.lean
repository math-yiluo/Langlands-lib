import Langlands.Endoscopy.Tempered.SimultaneousTestsStatement

/-! # Factorization on simultaneous pure tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
universe x c g v f h s a w y k r d b e
namespace Simultaneous

variable {X : Type x} {L : Lifts.{x,c} X} {F : Type f}

/-- Both lifts reach the localization of the same component. -/
theorem Localization.common (P : Localization L) (i : X) :
    P.fromN (P.normalizer (L.u i)) = P.fromS (P.semisimple (L.s i)) := by
  rw [P.operatorSquare, P.stableSquare, L.operatorClass, L.stableClass]

/-- In the finite trace coordinates, the integrated entries are those of
`R ∘ action f` on the subspace containing its image. -/
theorem Model.entry {H : Space F} (M : Model H) (f : F) (i j : Fin (M.size f)) :
    (M.block f).matrix i j = M.dual f i (M.R (M.action f (M.basis f j))) :=
  (M.integrated f i (M.basis f j)).symm

theorem trace_tensor {I : Type*} [Fintype I] [DecidableEq I] (B : I → Block) :
    (tensor B).trace = ∏ i, (B i).matrix.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensor, Matrix.of_apply]
  exact (Fintype.prod_sum (fun i j => (B i).matrix j j)).symm

/-- Equality on the regular orbital sums suffices, with no uniqueness of
representatives in the target test space. -/
theorem Transfer.replace {H : Space F} {T : Transfer H} {f : F} {p q : T.Y}
    (hp : T.Matches f p) (hq : T.Matches f q) : T.value p = T.value q :=
  T.descends p q fun γ => (hp γ).symm.trans (hq γ)

namespace Family
variable (D : Family L F)

theorem products : D.Products := by
  constructor
  · intro i m T
    rw [operator, trace_tensor (D.blocks i m T), Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_option, ← Finset.prod_coe_sort T]
    rfl
  · intro i n T
    rw [endoscopic, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_option, ← Finset.prod_coe_sort T]
    rfl

/-- The value at a fixed level is insensitive to matching choices everywhere. -/
theorem replace (i : X) {m : D.Source} {n n' : D.Target i}
    (hn : D.Matches i m n) (hn' : D.Matches i m n') (T : Finset D.W) :
    D.endoscopic i n T = D.endoscopic i n' T := by
  apply Finset.prod_congr rfl
  rintro (((_ | v) | v) | v) _
  · exact Transfer.replace hn.distinguished hn'.distinguished
  · exact Transfer.replace (hn.aux v) (hn'.aux v)
  · exact Transfer.replace (hn.arch v) (hn'.arch v)
  · exact Transfer.replace (hn.away v.val) (hn'.away v.val)

theorem compatible (H : D.Inputs) : D.Compatible := by
  have enlarge : ∀ (z : D.Test) i T, z.extra ⊆ T →
      D.operator i z.src T = D.operator i z.src z.extra ∧
      D.endoscopic i (z.tgt i) T = D.endoscopic i (z.tgt i) z.extra := by
    intro z i T h
    constructor
    · rw [D.products.1, D.products.1]
      congr 1
      symm
      apply Finset.prod_subset h
      intro v _ hv
      rw [z.offSource v hv]
      exact H.unitOp v i
    · rw [D.products.2, D.products.2]
      congr 1
      symm
      apply Finset.prod_subset h
      intro v _ hv
      rw [z.offTarget v hv i]
      exact H.unitStable v i
  refine ⟨enlarge, ?_⟩
  intro z z' heq i
  let T := z.extra ∪ z'.extra
  obtain ⟨ho, hs⟩ := enlarge z i T Finset.subset_union_left
  obtain ⟨ho', hs'⟩ := enlarge z' i T Finset.subset_union_right
  exact ⟨ho.symm.trans ((congrArg (fun m => D.operator i m T) heq).trans ho'),
    hs.symm.trans ((D.replace i (z.matchAt i) (heq.symm ▸ z'.matchAt i) T).trans hs')⟩

theorem realizes (H : D.Inputs) : D.Realizes := by
  intro f g hg p q hq t
  choose h hh using fun v i => H.transferArch v i (t v)
  let z : D.Test := {
    src := ⟨f, p, t, D.basic⟩
    tgt := fun i => ⟨g i, fun v => q v i, fun v => h v i, fun v => D.partner v i⟩
    matchAt := fun i => ⟨hg i, fun v => hq v i, fun v => hh v i, fun v => H.fundamental v i⟩
    extra := ∅
    offSource := fun _ _ => rfl
    offTarget := fun _ _ _ => rfl }
  exact ⟨z, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem factors (H : D.Inputs) : D.comparison.Factors := by
  intro f g hg p q hq t
  obtain ⟨z, hf, hp, ht, he, h⟩ := D.realizes H f g hg p q hq t
  refine ⟨z, fun i => ?_⟩
  obtain ⟨hg', hq'⟩ := h i
  have ha : (∏ v, ((D.arch v).pair i).stable ((z.tgt i).h v)) = D.atInfinity i z.src.t :=
    Finset.prod_congr rfl fun v _ => H.compareArch v i _ _ ((z.matchAt i).arch v)
  change D.operator i z.src z.extra = _ ∧ D.endoscopic i (z.tgt i) z.extra = _
  rw [D.products.1, D.products.2, ha, hf, hp, ht, hg', hq', he, Finset.prod_empty,
    Finset.prod_empty, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

theorem transfers (H : D.Inputs) : D.comparison.Transfers :=
  ⟨H.transfer, H.transferAux⟩

/-- Fix the tests on `B` for this component alone. Use stability to compare
any choices off `B`, where the local intertwining relation is not assumed. -/
theorem removable (H : D.Inputs) : D.Removable := by
  intro i B hn he
  choose r hr using hn
  let c := ∏ v : ↥B, ((D.aux v.val).pair i).op (r v.val v.property)
  refine ⟨c, Finset.prod_ne_zero_iff.mpr (fun v _ => hr v.val v.property), ?_⟩
  intro f g hg p q hq t
  let p' (v : D.S) := if hv : v ∈ B then r v hv else p v
  choose gs hgs using fun j => H.transfer j f
  let g' : ∀ j, (D.distinguished.target j).Y := Function.update gs i g
  have hg' : ∀ j, (D.distinguished.target j).Matches f (g' j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [g', Function.update_self] using hg
    · simpa only [g', Function.update_of_ne hj] using hgs j
  choose q' hq' using fun v j => H.transferAux v j (p' v)
  obtain ⟨z, hz⟩ := D.factors H f g' hg' p' q' hq' t
  refine ⟨z, ?_⟩
  have hop : (∏ v ∈ B, ((D.aux v).pair i).op (p' v)) = c := by
    rw [← Finset.prod_coe_sort B]
    exact Finset.prod_congr rfl fun v _ => by rw [show p' v.val = r v.val v.property from
      dite_eq_left v.property]
  have hst : (∏ v ∈ B, ((D.aux v).pair i).stable (q' v i)) = c :=
    (Finset.prod_congr rfl fun v hv => he v hv _ _ (hq' v i)).trans hop
  have hpo : (∏ v ∈ Bᶜ, ((D.aux v).pair i).op (p' v)) =
      ∏ v ∈ Bᶜ, ((D.aux v).pair i).op (p v) := by
    apply Finset.prod_congr rfl
    intro v hv
    rw [show p' v = p v from dite_eq_right (Finset.mem_compl.mp hv)]
  have hps : (∏ v ∈ Bᶜ, ((D.aux v).pair i).stable (q' v i)) =
      ∏ v ∈ Bᶜ, ((D.aux v).pair i).stable (q v) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hd := Finset.mem_compl.mp hv
    have hmatch := hq' v i
    rw [show p' v = p v from dite_eq_right hd] at hmatch
    exact Transfer.replace hmatch (hq v hd)
  obtain ⟨ho, hs⟩ := hz i
  constructor
  · rw [ho]
    change (D.distinguished.pair i).op f * (∏ v, ((D.aux v).pair i).op (p' v)) *
      D.atInfinity i t = _
    rw [← Finset.prod_compl_mul_prod B, hpo, hop]
    ac_rfl
  · rw [hs]
    change (D.distinguished.pair i).stable (g' i) *
      (∏ v, ((D.aux v).pair i).stable (q' v i)) * D.atInfinity i t = _
    rw [show g' i = g from Function.update_self .., ← Finset.prod_compl_mul_prod B,
      hps, hst]
    ac_rfl

end Family
end Simultaneous

/-- The two global evaluations factor before any component is isolated. -/
theorem simultaneousTests : SimultaneousTestsStatement.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} := by
  intro X L F D H
  exact ⟨D.products, D.compatible H, D.realizes H, D.removable H, D.factors H, D.transfers H⟩

end Langlands.Endoscopy.Tempered
