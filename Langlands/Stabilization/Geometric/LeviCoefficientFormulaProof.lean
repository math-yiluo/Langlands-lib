import Langlands.Stabilization.Geometric.LeviCoefficientFormula
import Langlands.Stabilization.Geometric.OrbitalSeparationProof
import Langlands.Stabilization.Geometric.LeviLevelComparisonProof
import Langlands.Stabilization.Geometric.TransferRowsProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-!
# The coefficient formulas (10.10) and (10.11) of Proposition 10.3

The two level differences of Arthur, *A stable trace formula I*, §10, are evaluated on a test
that separates a single coordinate of the extended orbital domain, which reads off one
coefficient of (10.10), respectively (10.11).
-/

noncomputable section

open Langlands.Global Filter
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A}

private theorem read_sum {ι : Type*} [DecidableEq ι] {E : Set ι} {x : ι} (hx : x ∈ E)
    (c v : ι → ℂ) (hv : ∀ y ∈ E, v y = if y = x then 1 else 0) :
    ∑ᶠ y ∈ E, c y * v y = c x := by
  rw [finsum_mem_def, finsum_eq_single _ x, Set.indicator_of_mem hx, hv x hx, ite_eq_left rfl,
    mul_one]
  intro y hy
  by_cases h : y ∈ E
  · rw [Set.indicator_of_mem h, hv y h, ite_eq_right hy, mul_zero]
  · exact Set.indicator_of_notMem h _

private theorem read_block {J : A.ζ.Part A.V → Type u}
    (B : ∀ p, Module.Basis (J p) ℂ (A.D.U p)) (E : Set (Σ p, J p))
    (x : Σ p, J p) (hx : x ∈ E) (f : A.T.space)
    (hf : ∀ y ∈ E, (B y.1 y.2).val f = if y = x then 1 else 0)
    (d : A.D.Blocks) (hd : {p | d p ≠ 0}.Finite)
    (hs : ∀ y : Σ p, J p, (B y.1).repr (d y.1) y.2 ≠ 0 → y ∈ E) :
    A.D.blockSum d f = (B x.1).repr (d x.1) x.2 := by
  have h : A.D.FiniteOnSupports d := fun _ _ => hd.subset fun _ hy => hy.1
  rw [(((localization A.D).2.1 d h f).2 B).2, finsum_eq_single _ x]
  · rw [DistributionBasis.summand, hf x hx, ite_eq_left rfl, mul_one]
  intro y hy
  unfold DistributionBasis.summand
  by_cases hz : (B y.1).repr (d y.1) y.2 = 0
  · rw [hz, zero_mul]
  rw [hf y (hs y hz), ite_eq_right hy, mul_zero]

namespace LeviInduction

private theorem endoscopic_constant (I : LeviInduction A) (ν : I.M.D.ΔE)
    (f : A.T.space) (g : I.M.T.space) (hg : I.constantTerm f g) :
    {p | I.indΔ ν p ≠ 0}.Finite ∧ A.D.blockSum (I.indΔ ν) f = I.M.D.endoscopic ν g := by
  let c := I.M.D.transfer ν
  let t := c.support.biUnion fun μ => (I.finite μ).toFinset
  have cover (μ) (hμ : μ ∈ c.support) (p) (hp : p ∉ t) : I.indΓ μ p = 0 := by
    by_contra hn
    exact hp (Finset.mem_biUnion.mpr ⟨μ, hμ, (I.finite μ).mem_toFinset.mpr hn⟩)
  have cover' (p) (hp : p ∉ t) : I.indΔ ν p = 0 := by
    apply Finset.sum_eq_zero
    intro μ hμ
    rw [cover μ hμ p hp, smul_zero]
  have bound (d : A.D.Blocks) (h : ∀ p, p ∉ t → d p = 0) :
      A.D.blockSum d f = ∑ p ∈ t, (d p).val f := by
    apply finsum_eq_sum_of_support_subset
    intro p hn
    by_contra hp
    exact hn (by change (d p).val f = 0; rw [h p hp]; rfl)
  refine ⟨t.finite_toSet.subset fun p h => Classical.byContradiction fun hp => h (cover' p hp), ?_⟩
  rw [bound _ cover', (transferRows I.M.D).2.2.1 ν g]
  simp only [indΔ, Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [← Finset.mul_sum, ← bound _ (cover μ hμ), DistributionBasis.blockSum, I.evaluates f g hg μ]

end LeviInduction

namespace OrbitalLevis.Level.CoefficientInputs

variable [DecidableEq (Place F)] {S : Finset (Place F)} {X : L.Level S} {W : L.WeylOrders}
    {f : A.T.space} {sM : ∀ j, (X.sub j).I.Stable → ℂ}
    (H : X.CoefficientInputs.{u,v,w,r,s} W f sM)

private theorem invariant_value (γ : A.D.Γ) (hγ : γ ∈ L.ΓE)
    (hf : ∀ y ∈ L.ΓE, A.D.invariant y f = if y = γ then 1 else 0)
    (j : L.Index) (μ : (L.levi j).M.D.Γ) (hμ : μ ∈ (L.levi j).M.C.ΓEell) :
    (L.levi j).M.D.invariant μ (H.t j) = (L.levi j).resΓ γ μ := by
  rw [← (L.levi j).evaluates f _ (H.gap.constant j) μ]
  exact read_block (A := A) A.D.A _ γ hγ f hf _ ((L.levi j).finite μ)
    fun _ hr => Or.inr ⟨j, μ, hμ, hr⟩

private theorem endoscopic_value (δ : A.D.ΔE) (hδ : δ ∈ L.ΔE)
    (hf : ∀ y ∈ L.ΔE, A.D.endoscopic y f = if y = δ then 1 else 0)
    (j : L.Index) (ν : (L.levi j).M.D.ΔE) (hν : ν ∈ (L.levi j).M.C.ΔEell) :
    (L.levi j).M.D.endoscopic ν (H.t j) = (L.levi j).resΔ δ ν := by
  obtain ⟨hd, he⟩ := (L.levi j).endoscopic_constant ν f _ (H.gap.constant j)
  rw [← he]
  exact read_block (A := A) A.D.B _ δ hδ f hf _ hd fun _ hr => Or.inr ⟨j, ν, hν, hr⟩

private theorem proper_endoscopic (γ : A.D.Γ) (hγ : γ ∈ L.ΓE)
    (hf : ∀ y ∈ L.ΓE, A.D.invariant y f = if y = γ then 1 else 0) :
    X.endoscopicProper W H.t = X.properEndoscopicRow W γ := by
  refine finsum_congr fun j => congrArg (W.ratio j * ·) ?_
  refine finsum_congr fun μ => ?_
  by_cases hc : (X.sub j).I.leviEndoscopicCoefficient (X.sub j).C (X.r j) μ = 0
  · rw [hc, zero_mul, mul_zero]
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.leviEndoscopicCoefficient at hc
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_finsum_mem_ne_zero hc
  have he := ((coefficientRecursion (X.sub j).C).2.2.2.2.2.2 (H.gap.localData j).elliptic).2
    ((X.sub j).I.product μ k) (left_ne_zero_of_mul hk)
  rw [H.invariant_value γ hγ hf j μ (H.subΓ j ⟨k, he⟩), mul_comm]

private theorem stable_support (h : A.G.toMultipleGroup.IsQuasiSplit) (j : L.Index)
    (h' : (L.levi j).M.G.toMultipleGroup.IsQuasiSplit) (ν : (L.levi j).M.D.ΔE)
    (hc : (X.sub j).I.leviStableCoefficient (X.sub j).C h' (sM j) ν ≠ 0) :
    ν ∈ (L.levi j).M.C.ΔEell ∧
      ((L.levi j).M.D.endoscopic ν (H.t j) ≠ 0 → ν ∈ (L.levi j).M.C.Δell) := by
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.leviStableCoefficient at hc
  obtain ⟨l, hl, hl'⟩ := exists_ne_zero_of_finsum_mem_ne_zero hc
  have hb : (X.sub j).C.bEll h' ((X.sub j).I.productE ν l) ≠ 0 := left_ne_zero_of_mul hl'
  have he := ((coefficientRecursion (X.sub j).C).2.2.2.2.2.2 (H.gap.localData j).elliptic).1
    ((X.sub j).I.productE ν l) hb
  have hν := H.subΔ j ⟨l, he⟩
  refine ⟨hν, fun hv => ⟨hν, H.stable j ν l ?_⟩⟩
  have ha := H.gap.large h j ν l hl.2 he (mul_ne_zero (right_ne_zero_of_mul hl') hv)
  by_contra hn
  exact hb ((H.gap.localData j).smaller h' _ he ha fun hΔ => hn hΔ.2)

private theorem proper_stable (h : A.G.toMultipleGroup.IsQuasiSplit)
    (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (δ : A.D.ΔE) (hδ : δ ∈ L.ΔE)
    (hf : ∀ y ∈ L.ΔE, A.D.endoscopic y f = if y = δ then 1 else 0) :
    X.stableProper W H.t hM sM = X.properStableRow W hM sM δ := by
  refine finsum_congr fun j => congrArg (W.ratio j * ·) ?_
  unfold stableTerm
  split
  · refine finsum_congr fun ν => ?_
    by_cases hc : (X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j) ν = 0
    · rw [hc, zero_mul, mul_zero]
    rw [H.endoscopic_value δ hδ hf j ν (H.stable_support h j (hM j) ν hc).1, mul_comm]
  · rename_i hd
    refine finsum_eq_zero_of_forall_eq_zero fun ν => ?_
    by_contra hn
    obtain ⟨hν, hs⟩ := H.stable_support h j (hM j) ν (left_ne_zero_of_mul hn)
    have hv := right_ne_zero_of_mul hn
    refine hd (Or.inr ⟨j, ν, hs hv, ?_⟩)
    rwa [← H.endoscopic_value δ hδ hf j ν hν]

variable (E : EndoscopicLevelFormsStatement.{u,v,w,r})
    (hM : A.G.toMultipleGroup.IsQuasiSplit → ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (cover : A.C.Covers .orbital L.ΓE L.ΔE)

include H E hM cover in
private theorem endoscopic_at (γ : A.D.Γ) (hγ : γ ∈ L.ΓE)
    (hf : ∀ y ∈ L.ΓE, A.D.invariant y f = if y = γ then 1 else 0) :
    X.EndoscopicFormulaAt W γ := by
  have hg := ((E.1 X.full X.unit).2 H.gap.transfers.original H.gap.transfers.enlarged).1
    H.elliptic _ _ cover H.fullΓ H.fullΔ f H.coverage
  have he := (leviLevelComparison E X W H.t f sM hM ⟨H.gap⟩).2.1
  rw [hg.2.1, read_sum hγ _ _ hf, H.proper_endoscopic γ hγ hf] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

include H E hM cover in
private theorem stable_at (h : A.G.toMultipleGroup.IsQuasiSplit) (δ : A.D.ΔE) (hδ : δ ∈ L.ΔE)
    (hf : ∀ y ∈ L.ΔE, A.D.endoscopic y f = if y = δ then 1 else 0) :
    X.StableFormulaAt W h (hM h) sM δ := by
  have hg := ((E.1 X.full X.unit).2 H.gap.transfers.original H.gap.transfers.enlarged).1
    H.elliptic _ _ cover H.fullΓ H.fullΔ f H.coverage
  have he := ((leviLevelComparison E X W H.t f sM hM ⟨H.gap⟩).2.2 h).2
  rw [hg.2.2 h, read_sum hδ _ _ hf, H.proper_stable h (hM h) δ hδ hf] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end OrbitalLevis.Level.CoefficientInputs

theorem leviCoefficientFormula : LeviCoefficientFormulaStatement.{u,v,w,r,s} := by
  intro E F _ _ _ A L W X sM hM Vram Vfund hV hv hΓ hΔ cover hlarge
  have good (S : Finset (Place F)) (v) (h : v ∈ S \ A.V) : v ∉ Vram ∧ v ∉ Vfund := by
    have hn := (Finset.mem_sdiff.mp h).2
    exact ⟨fun hr => hn (hV (Finset.mem_union_left _ hr)),
      fun hf => hn (hV (Finset.mem_union_right _ hf))⟩
  constructor
  · intro γ hγ
    obtain ⟨f, hf⟩ := orbitalSeparation A.D hv A.D.A L.ΓE hΓ γ hγ
    refine (hlarge f).mono fun S hS h => ?_
    obtain ⟨H⟩ := hS h (good S)
    exact H.endoscopic_at E hM cover γ hγ hf
  · intro h δ hδ
    obtain ⟨f, hf⟩ := orbitalSeparation A.D hv A.D.B L.ΔE hΔ δ hδ
    refine (hlarge f).mono fun S hS hs => ?_
    obtain ⟨H⟩ := hS hs (good S)
    exact H.stable_at E hM cover h δ hδ hf

end Langlands.Stabilization.Geometric
