import Langlands.Stabilization.Geometric.LevelEvaluation
import Langlands.Stabilization.Geometric.LocalizationProof
import Langlands.Stabilization.Geometric.TransferRowsProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! # Summing coefficient identities on bounded supports -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace OrbitalLevis.Level

private theorem transpose_sum {ι κ : Type*} (s : Finset ι) (R : ι → κ → ℂ)
    (c z : κ → ℂ) (v a : ι → ℂ)
    (hr : ∀ x, (Function.support (R x)).Finite)
    (ha : ∀ x, a x = ∑ᶠ y, R x y * c y)
    (hz : ∀ y, c y ≠ 0 → z y = ∑ x ∈ s, R x y * v x) :
    (Function.support fun y => c y * z y).Finite ∧
    ∑ x ∈ s, a x * v x = ∑ᶠ y, c y * z y := by
  let t := s.biUnion fun x => (hr x).toFinset
  have hR (x) (hx : x ∈ s) (y) (hy : R x y ≠ 0) : y ∈ t :=
    Finset.mem_biUnion.mpr ⟨x, hx, (hr x).mem_toFinset.mpr hy⟩
  have hsub : Function.support (fun y => c y * z y) ⊆ ↑t := by
    intro y hy
    change c y * z y ≠ 0 at hy
    by_contra hn
    apply right_ne_zero_of_mul hy
    rw [hz y (left_ne_zero_of_mul hy)]
    exact Finset.sum_eq_zero fun x hx => mul_eq_zero.mpr (Or.inl
      (Classical.byContradiction fun hxy => hn (hR x hx y hxy)))
  refine ⟨t.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have h (x) (hx : x ∈ s) : a x = ∑ y ∈ t, R x y * c y := by
    rw [ha]
    exact finsum_eq_sum_of_support_subset _ fun y hy => hR x hx y (left_ne_zero_of_mul hy)
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, R x y * c y * v x := by
      exact Finset.sum_congr rfl fun x hx => by rw [h x hx, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : c y = 0
      · simp [hy]
      rw [hz y hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

private theorem weighted_sum {ι J : Type*} [Finite J] (E : Set ι) (s : Finset ι)
    (v a b : ι → ℂ) (w z : J → ℂ) (r : J → ι → ℂ)
    (hs : ∀ x, x ∈ s ↔ x ∈ E ∧ v x ≠ 0)
    (ha : ∀ x ∈ s, a x = b x + ∑ᶠ j, w j * r j x)
    (hz : ∀ j, ∑ x ∈ s, r j x * v x = z j) :
    ∑ᶠ x ∈ E, (a x - b x) * v x = ∑ᶠ j, w j * z j := by
  let _ := Fintype.ofFinite J
  have hsub : Function.support (E.indicator (fun x => (a x - b x) * v x)) ⊆ ↑s := by
    intro x hx
    by_cases he : x ∈ E
    · rw [Function.mem_support, Set.indicator_of_mem he] at hx
      exact (hs x).mpr ⟨he, right_ne_zero_of_mul hx⟩
    exact False.elim (hx (Set.indicator_of_notMem he _))
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsub, finsum_eq_sum_of_fintype]
  calc
    _ = ∑ x ∈ s, ∑ j, w j * (r j x * v x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Set.indicator_of_mem ((hs x).mp hx).1, ha x hx, add_sub_cancel_left,
        finsum_eq_sum_of_fintype, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc ..
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hz]

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A} {J : A.ζ.Part A.V → Type u}

private theorem visible (B : ∀ p, Module.Basis (J p) ℂ (A.D.U p))
    (E : Set (Σ p, J p)) (hE : A.T.DiscreteIndices E) (f : A.T.space) :
    ∃ s : Finset (Σ p, J p), ∀ x, x ∈ s ↔ x ∈ E ∧ (B x.1 x.2).val f ≠ 0 := by
  have he : {x ∈ E | (B x.1 x.2).val f ≠ 0}.Finite :=
    (hE (A.T.support f) ⟨{f}, by simp⟩).subset fun x hx =>
      ⟨hx.1, fun hd => hx.2 ((localization A.D).1 _ _ f hd)⟩
  exact ⟨he.toFinset, fun _ => he.mem_toFinset⟩

private theorem evaluate_block (B : ∀ p, Module.Basis (J p) ℂ (A.D.U p))
    (E : Set (Σ p, J p)) (f : A.T.space) (s : Finset (Σ p, J p))
    (hs : ∀ x, x ∈ s ↔ x ∈ E ∧ (B x.1 x.2).val f ≠ 0)
    (d : A.D.Blocks) (hd : {p | d p ≠ 0}.Finite)
    (he : ∀ x : Σ p, J p, (B x.1).repr (d x.1) x.2 ≠ 0 → x ∈ E) :
    A.D.blockSum d f = ∑ x ∈ s, (B x.1).repr (d x.1) x.2 * (B x.1 x.2).val f := by
  have hf : A.D.FiniteOnSupports d := fun _ _ => hd.subset fun _ hx => hx.1
  rw [(((localization A.D).2.1 d hf f).2 B).2]
  exact finsum_eq_sum_of_support_subset (A.D.summand d B f) fun x hx =>
    (hs x).mpr ⟨he x (left_ne_zero_of_mul hx), right_ne_zero_of_mul hx⟩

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
  simp only [LeviInduction.indΔ, Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [← Finset.mul_sum, ← bound _ (cover μ hμ), DistributionBasis.blockSum, I.evaluates f g hg μ]

variable [DecidableEq (Place F)] {S : Finset (Place F)} (X : L.Level S)
  (f : A.T.space) (t : ∀ j, (L.levi j).M.T.space)
  (ht : ∀ j, (L.levi j).constantTerm f (t j))
  (hr : ∀ j, (L.levi j).RestrictionLaws)

include ht hr in
private theorem invariant_sum (s : Finset A.D.Γ)
    (hs : ∀ x, x ∈ s ↔ x ∈ L.ΓE ∧ A.D.invariant x f ≠ 0)
    (j : L.Index) (he : (X.sub j).EllipticInputs) :
    (Function.support fun μ => (X.sub j).row (X.r j) μ *
      (L.levi j).M.D.invariant μ (t j)).Finite ∧
    ∑ x ∈ s, X.restricted j x * A.D.invariant x f =
      ∑ᶠ μ, (X.sub j).row (X.r j) μ * (L.levi j).M.D.invariant μ (t j) := by
  refine transpose_sum s (L.levi j).resΓ ((X.sub j).row (X.r j))
    (fun μ => (L.levi j).M.D.invariant μ (t j)) (fun x => A.D.invariant x f)
    (X.restricted j) (hr j).1 (fun _ => rfl) ?_
  intro μ hμ
  unfold CoefficientCase.Enlargement.row at hμ
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_finsum_mem_ne_zero hμ
  have hm := he.2 μ k (he.1.1 _ (left_ne_zero_of_mul hk)).1
  have hμE := (coefficientRecursion (L.levi j).M.C).2.2.2.2.2.1 hm
  rw [← (L.levi j).evaluates f _ (ht j) μ]
  exact evaluate_block (A := A) A.D.A L.ΓE f s hs _ ((L.levi j).finite μ)
    fun _ h => Or.inr ⟨j, μ, hμE, h⟩

omit [DecidableEq (Place F)] in
private theorem stable_mem (h : ∀ j, (L.levi j).RestrictionLaws) (δ : A.D.ΔE)
    (hd : δ ∈ L.Δ) : δ ∈ A.D.Δ := by
  rcases hd with hd | ⟨j, ν, hν, hn⟩
  · exact hd.2
  exact ((h j).2.2 δ ν hn).mpr hν.2

variable (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ)

private theorem stable_mem_of_value (H : X.StableInputs t sM) (j : L.Index)
    (ν : (L.levi j).M.D.ΔE)
    (hν : (X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j) ν ≠ 0) :
    ν ∈ (L.levi j).M.C.ΔEell ∧
    ((L.levi j).M.D.endoscopic ν (t j) ≠ 0 → ν ∈ (L.levi j).M.C.Δell) := by
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.leviStableCoefficient at hν
  obtain ⟨l, hl, hv⟩ := exists_ne_zero_of_finsum_mem_ne_zero hν
  have hb : (X.sub j).C.bEll (hM j) ((X.sub j).I.productE ν l) ≠ 0 := left_ne_zero_of_mul hv
  have he := ((coefficientRecursion (X.sub j).C).2.2.2.2.2.2 (H.elliptic j)).1
    ((X.sub j).I.productE ν l) hb
  have hνE := H.preimage j ⟨l, he⟩
  refine ⟨hνE, fun ht' => ⟨hνE, H.stable j ν l ?_⟩⟩
  have ha := H.large j ν l hl.2 he (mul_ne_zero (right_ne_zero_of_mul hv) ht')
  by_contra hn
  exact hb (H.smaller j (hM j) _ he ha fun hd => hn hd.2)

include ht hr in
private theorem stable_sum (s : Finset A.D.ΔE)
    (hs : ∀ x, x ∈ s ↔ x ∈ L.ΔE ∧ A.D.endoscopic x f ≠ 0)
    (j : L.Index) (H : X.StableInputs t sM) :
    (Function.support fun ν => (X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j) ν *
      (L.levi j).M.D.endoscopic ν (t j)).Finite ∧
    ∑ x ∈ s, L.stableTerm j (X.sub j).I (X.sub j).C (hM j) (sM j) x * A.D.endoscopic x f =
      ∑ᶠ ν, (X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j) ν *
        (L.levi j).M.D.endoscopic ν (t j) := by
  let R := fun x ν => if x ∈ L.Δ then (L.levi j).resΔ x ν else 0
  refine transpose_sum s R ((X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j))
    (fun ν => (L.levi j).M.D.endoscopic ν (t j)) (fun x => A.D.endoscopic x f)
    (L.stableTerm j (X.sub j).I (X.sub j).C (hM j) (sM j)) ?_ ?_ ?_
  · intro x
    refine ((hr j).2.1 x).subset fun ν hn => ?_
    change R x ν ≠ 0 at hn
    exact fun hz => hn (by simp [R, show (L.levi j).resΔ x ν = 0 from hz])
  · intro x
    by_cases hx : x ∈ L.Δ <;> simp [stableTerm, R, hx]
  intro ν hν
  obtain ⟨hνE, hval⟩ := stable_mem_of_value X t hM sM H j ν hν
  by_cases hνs : ν ∈ (L.levi j).M.C.Δell
  · obtain ⟨hd, he⟩ := endoscopic_constant (L.levi j) ν f _ (ht j)
    rw [← he, evaluate_block (A := A) A.D.B L.ΔE f s hs _ hd
      (fun _ h => Or.inr ⟨j, ν, hνE, h⟩)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (L.levi j).resΔ x ν * A.D.endoscopic x f = R x ν * A.D.endoscopic x f
    by_cases hn : (L.levi j).resΔ x ν = 0
    · simp [R, hn]
    rw [show R x ν = (L.levi j).resΔ x ν from ite_eq_left (Or.inr ⟨j, ν, hνs, hn⟩)]
  have hv : (L.levi j).M.D.endoscopic ν (t j) = 0 := Classical.byContradiction (fun h => hνs (hval h))
  rw [hv]
  symm
  refine Finset.sum_eq_zero fun x _ => mul_eq_zero.mpr (Or.inl ?_)
  by_cases hx : x ∈ L.Δ
  · rw [show R x ν = (L.levi j).resΔ x ν from ite_eq_left hx]
    by_contra hn
    exact hνs ⟨hνE, ((hr j).2.2 x ν hn).mp (stable_mem hr x hx)⟩
  exact ite_eq_right hx

end OrbitalLevis.Level

open OrbitalLevis.Level

theorem levelEvaluation : LevelEvaluationStatement.{u,v,w,r} := by
  intro forms F _ _ _ A L W X hr cover
  let _ := L.finite
  constructor
  · intro hΓ hinv f
    obtain ⟨s, hs⟩ := visible (A := A) A.D.A L.ΓE hΓ f
    have hall : ∀ᶠ S in atTop, ∀ x ∈ s, ∀ h : A.V ⊆ S, (X S h).FormulaAt W x :=
      (eventually_all_finite s.finite_toSet).mpr fun x _ => hinv x
    refine hall.mono ?_
    intro S hS h e he t ht
    have hg := ((forms (X S h).full (X S h).unit).2 e.original e.enlarged).1
      e.elliptic _ _ cover e.fullΓ e.fullΔ f e.coverage
    have hsum := fun j => invariant_sum (X S h) f t ht hr s hs j (he j)
    refine ⟨fun j => (hsum j).1, hg.1.trans ?_⟩
    exact weighted_sum L.ΓE s (fun x => A.D.invariant x f) A.C.a (X S h).fullRow W.ratio
      (fun j => ∑ᶠ μ, ((X S h).sub j).row ((X S h).r j) μ * (L.levi j).M.D.invariant μ (t j))
      (X S h).restricted hs (fun x hx => (hS x hx h).2.2) (fun j => (hsum j).2)
  intro hΔ hG hM sM hstable f
  obtain ⟨s, hs⟩ := visible (A := A) A.D.B L.ΔE hΔ f
  have hall : ∀ᶠ S in atTop, ∀ x ∈ s, ∀ h : A.V ⊆ S,
      (X S h).StableFormulaAt W hG hM (sM S h) x :=
    (eventually_all_finite s.finite_toSet).mpr fun x hx => hstable x ((hs x).mp hx).1
  refine hall.mono ?_
  intro S hS h e t ht H
  have hg := ((forms (X S h).full (X S h).unit).2 e.original e.enlarged).1
    e.elliptic _ _ cover e.fullΓ e.fullΔ f e.coverage
  have hsum := fun j => stable_sum (X S h) f t ht hr hM (sM S h) s hs j H
  refine ⟨fun j => (hsum j).1, (hg.2.2 hG).trans ?_⟩
  exact weighted_sum L.ΔE s (fun x => A.D.endoscopic x f) (A.C.b hG) ((X S h).fullStableRow hG)
    W.ratio (fun j => ∑ᶠ ν, ((X S h).sub j).I.leviStableCoefficient ((X S h).sub j).C
      (hM j) (sM S h j) ν * (L.levi j).M.D.endoscopic ν (t j))
    (fun j => L.stableTerm j ((X S h).sub j).I ((X S h).sub j).C (hM j) (sM S h j))
    hs (fun x hx => hS x hx h) (fun j => (hsum j).2)

end Langlands.Stabilization.Geometric
