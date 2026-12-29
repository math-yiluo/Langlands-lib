import Langlands.Endoscopy.Classification.OrderedLifting
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Linear transfer and splitting of matched tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet HarmonicAnalysis Filter
open scoped Classical
universe u v w i g r o a

namespace OrderedCuts

/-- A partial inverse on the range of a linear map, extended to the whole codomain. -/
private theorem inverse_on_range {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (A : V →ₗ[ℂ] U) :
    ∃ T : U →ₗ[ℂ] V, ∀ y ∈ A.range, A (T y) = y := by
  obtain ⟨S, hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨T, hT⟩ := S.exists_extend
  refine ⟨T, fun y hy => ?_⟩
  have he : T y = S ⟨y, hy⟩ := LinearMap.congr_fun hT ⟨y, hy⟩
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hS ⟨y, hy⟩)

/-- Write a vector in a span as a sum of scalar multiples indexed by an initial segment. -/
private theorem span_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {S : Set V} {v : V}
    (h : v ∈ Submodule.span ℂ S) :
    ∃ (n : ℕ) (f : Fin n → V) (c : Fin n → ℂ), (∀ i, f i ∈ S) ∧ v = ∑ i, c i • f i := by
  obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp h
  let e := (Fintype.equivFin t).symm
  refine ⟨_, fun i => (e i).val, fun i => c (e i), fun i => ht (e i).property, ?_⟩
  rw [← he, ← Finset.sum_attach]
  exact (Equiv.sum_comp e (fun x => c x.val • x.val)).symm

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)

private theorem smooth_iff : Y.LeviMatches ↔ Y.SmoothTransfer := by
  constructor
  · intro h p z
    let O := Y.leviOrbits p z
    let A := LinearMap.pi O.target
    let R := LinearMap.pi (fun γ => (Y.ambient.cut p).leviGroup.orbital (O.source γ))
    obtain ⟨T, ht⟩ := inverse_on_range A
    refine ⟨T.comp R, fun f hf γ => ?_⟩
    obtain ⟨k, hk⟩ := h p z f hf
    have he : A k = R f := funext fun δ => (hk δ).symm
    exact congrFun (ht (R f) ⟨k, he⟩).symm γ
  · intro h p z f hf
    obtain ⟨T, hT⟩ := h p z
    exact ⟨T f, hT f hf⟩

private def supportedSpace (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) :
    Submodule ℂ (SchwartzBruhat (B.group x).X) where
  carrier := {f | B.S.Support (B.P x) s f}
  zero_mem' := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f h hf hh he
    constructor
    · intro hs m hm
      change f m + h m = 0
      rw [(hf he).1 hs m hm, (hh he).1 hs m hm, add_zero]
    · intro hs m hm
      change f m + h m = 0
      rw [(hf he).2 hs m hm, (hh he).2 hs m hm, add_zero]
  smul_mem' := by
    intro c f hf he
    constructor
    · intro hs m hm
      change c * f m = 0
      rw [(hf he).1 hs m hm, mul_zero]
    · intro hs m hm
      change c * f m = 0
      rw [(hf he).2 hs m hm, mul_zero]

private theorem at_key_surj {M : Multiset B.C.Block} (d : B.Side x M) :
    Function.Surjective (d.atKey (y := d.key) rfl) := by
  have aux {G H : B.C.G} (e : G = H) :
      Function.Surjective (fun f : B.S.ConnectedTest G => (e ▸ f : B.S.ConnectedTest H)) := by
    subst H
    exact Function.surjective_id
  exact aux _

private theorem scale_pair (t : (D.E x s).Tests) (c : ℂ) :
    ∃ u : (D.E x s).Tests, pair u = c • pair t := by
  have hs : ∀ y, y ∉ (B.group (D.choice x s).pos.key).identity → (c • left t) y = 0 := by
    intro y hy
    change c * left t y = 0
    rw [show left t y = 0 from ((D.choice x s).pos.atKey rfl t.1).property y hy, mul_zero]
  obtain ⟨u, hu⟩ := at_key_surj (D.choice x s).pos ⟨c • left t, hs⟩
  refine ⟨(u, t.2), ?_⟩
  change SchwartzBruhat.tensor (((D.choice x s).pos.atKey rfl u).val) (right t) = _
  rw [hu]
  ext y
  change (c * left t y.1) * right t y.2 = c * (left t y.1 * right t y.2)
  rw [mul_assoc]

private theorem zero_pair (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (s : A (B.P x).I) : ∃ t : (D.E x s).Tests, pair t = 0 := by
  let z (G : B.C.G) : B.S.ConnectedTest G :=
    ⟨(0 : SchwartzBruhat (B.Y.group G).X), fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := scale_pair (D := D) (x := x) (s := s) (z _, z _) 0
  exact ⟨t, ht.trans (zero_smul ℂ _)⟩

private theorem split_iff : Y.PureImage ↔ Y.SplitMatches := by
  constructor
  · intro pure f hf k hk hm
    obtain ⟨n, v, c, hv, he⟩ := span_sum (pure k hk ⟨f, hf, hm⟩)
    have one (j : Fin n) : ∃ (g : SchwartzBruhat (B.group x).X) (t : (D.E x s).Tests),
        B.S.Support (B.P x) s g ∧ Y.groupOrbits.Matches g (pair t) ∧ pair t = c j • v j := by
      obtain ⟨⟨t, ht⟩, g, hg, hm⟩ := hv j
      obtain ⟨u, hu⟩ := scale_pair t (c j)
      change pair t = v j at ht
      rw [ht] at hu
      refine ⟨c j • g, u, (supportedSpace B x s).smul_mem _ hg, ?_, hu⟩
      intro δ
      rw [hu, map_smul, map_smul, hm δ]
    choose g t hg hgt ht using one
    have hk' : k = ∑ j, pair (t j) := he.trans (Finset.sum_congr rfl fun j _ => (ht j).symm)
    let r : SchwartzBruhat (B.group x).X := f - ∑ j, g j
    have hr : r ∈ supportedSpace B x s :=
      (supportedSpace B x s).sub_mem hf ((supportedSpace B x s).sum_mem fun j _ => hg j)
    obtain ⟨z, hz⟩ := zero_pair D x s
    have hrz : Y.groupOrbits.Matches r (pair z) := by
      intro δ
      unfold r
      rw [map_sub, map_sum, hm δ, hk', map_sum, hz, map_zero, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => (hgt j δ).symm
    refine ⟨n+1, Fin.cons r g, Fin.cons z t, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using And.intro (show B.S.Support (B.P x) s r from hr) hrz
      · simpa only [Fin.cons_succ] using And.intro (hg i) (hgt i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, r, sub_add_cancel]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hz, zero_add, hk']
  · rintro hs k hk ⟨f, hf, hm⟩
    obtain ⟨n, g, t, h, _, rfl⟩ := hs f hf k hk hm
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.subset_span ⟨⟨t j, rfl⟩, g j, h j⟩

private theorem extend {I : Type*} (F G : (I →₀ ℂ) → ℕ → ℂ)
    (hadd : ∀ v w n, F (v+w) n = F v n + F w n ∧ G (v+w) n = G v n + G w n)
    (hsmul : ∀ (c : ℂ) v n, F (c • v) n = c * F v n ∧ G (c • v) n = c * G v n)
    (hs : ∀ i, ∀ᶠ n in atTop, F (Finsupp.single i 1) n = G (Finsupp.single i 1) n)
    (v : I →₀ ℂ) : ∀ᶠ n in atTop, F v n = G v n := by
  induction v using Finsupp.induction_linear with
  | zero =>
    refine Eventually.of_forall fun n => ?_
    have h := hsmul 0 0 n
    simp only [zero_smul, zero_mul] at h
    exact h.1.trans h.2.symm
  | add v w hv hw =>
    filter_upwards [hv, hw] with n h₁ h₂
    rw [(hadd v w n).1, (hadd v w n).2, h₁, h₂]
  | single i c =>
    filter_upwards [hs i] with n h
    rw [show Finsupp.single i c = c • Finsupp.single i (1 : ℂ) by simp,
      (hsmul c _ n).1, (hsmul c _ n).2, h]

variable {Y} {p : Y.P} (L : Y.TestLifts p)

private theorem TestLifts.source_trace (hc : L.Character)
    (h : SchwartzBruhat (Y.ambient.cut p).M) (hh : Y.Supported p h)
    (N : ℕ → ℕ) (f : ∀ n, Fin (N n) → B.S.Test (B.P x).group)
    (hf : ∀ᶠ n in atTop, L.source n h = ∑ j, f n j)
    (v : B.S.Irr (B.P x).group →₀ ℂ) :
    ∀ᶠ n in atTop, Y.ambient.levi p v (GroupAction.leftTests (L.b.val ^ n) h) =
      ∑ j, B.S.realize _ v (f n j) := by
  refine extend
    (fun v n => Y.ambient.levi p v (GroupAction.leftTests (L.b.val ^ n) h))
    (fun v n => ∑ j, B.S.realize _ v (f n j)) ?_ ?_ ?_ v
  · intros; simp [Finset.sum_add_distrib]
  · intros; simp [Finset.mul_sum]
  · intro π
    filter_upwards [hf, hc.1 h hh π] with n hn he
    rw [← he, hn, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ECR.Spectrum.realize_single, one_mul]

private theorem TestLifts.target_trace (hc : L.Character)
    (k : ∀ z, Y.PairTest (Y.rows.target p z))
    (N : ℕ → ℕ) (t : ∀ n, Fin (N n) → (D.E x s).Tests)
    (ht : ∀ᶠ n in atTop, ∑ z, L.target z n (k z) = ∑ j, pair (t n j))
    (vp : B.S.Irr (B.P (D.choice x s).pos.key).group →₀ ℂ)
    (vn : B.S.Irr (B.P (D.choice x s).neg.key).group →₀ ℂ) :
    ∀ᶠ n in atTop,
      ∑ z, (L.χ z : ℂ) ^ n * Y.jacquetPair (Y.rows.target p z) vp vn
        (GroupAction.leftTests ((L.d z).val ^ n) (k z)) =
      ∑ j, B.S.realize _ vp (left (t n j)) * B.S.realize _ vn (right (t n j)) := by
  let F := fun vp vn (n : ℕ) =>
    ∑ z, (L.χ z : ℂ) ^ n * Y.jacquetPair (Y.rows.target p z) vp vn
      (GroupAction.leftTests ((L.d z).val ^ n) (k z))
  let G := fun vp vn n =>
    ∑ j, B.S.realize _ vp (left (t n j)) * B.S.realize _ vn (right (t n j))
  refine extend (fun v => F v vn) (fun v => G v vn) ?_ ?_ ?_ vp
  · intros
    simp only [F, G, jacquetPair, map_add, Pi.add_apply, Distribution.tensor_add_left,
      LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib, and_self]
  · intro c v n
    simp only [F, G, jacquetPair, map_smul, Pi.smul_apply, Distribution.tensor_smul_left,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    constructor
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ c _
    · exact Finset.sum_congr rfl fun _ _ => mul_assoc c _ _
  · intro π
    refine extend (F (Finsupp.single π 1)) (G (Finsupp.single π 1)) ?_ ?_ ?_ vn
    · intros
      simp only [F, G, jacquetPair, map_add, Pi.add_apply, Distribution.tensor_add_right,
        LinearMap.add_apply, mul_add, Finset.sum_add_distrib, and_self]
    · intro c v n
      simp only [F, G, jacquetPair, map_smul, Pi.smul_apply, Distribution.tensor_smul_right,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      constructor <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ c _
    · intro σ
      have he := eventually_all.mpr (fun z => hc.2 z (k z) π σ)
      filter_upwards [ht, he] with n hn hn'
      let T := Distribution.tensor ((B.group (D.choice x s).pos.key).theta π)
        ((B.group (D.choice x s).neg.key).theta σ)
      refine Eq.trans (b := T (∑ z, L.target z n (k z))) ?_ ?_
      · rw [map_sum]
        exact Finset.sum_congr rfl fun z _ => (hn' z).symm
      · rw [hn, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [T, pair, Distribution.tensor_apply_tensor]
        rw [ECR.Spectrum.realize_single, ECR.Spectrum.realize_single, one_mul, one_mul]

private theorem build_lifts (Y : OrderedCuts D x s) (hs : Y.SplitMatches)
    (hl : ∀ p, ∃ L : Y.TestLifts p, L.Orbital ∧ L.Character) : Y.Lifts := by
  intro p h hh k hk
  obtain ⟨L, ho, hc⟩ := hl p
  let K := fun n => ∑ z, L.target z n (k z)
  have hg : ∀ᶠ n in atTop, B.S.Support (B.P x) s (L.source n h) ∧
      K n ∈ connectedProducts D x s ∧ Y.groupOrbits.Matches (L.source n h) (K n) := by
    have ht := eventually_all.mpr (fun z => ho.2 z (k z))
    filter_upwards [ho.1 h hh, ht] with n hn hm
    refine ⟨hn.1, Submodule.sum_mem _ (fun z _ => (hm z).1), fun δ => ?_⟩
    unfold K
    rw [map_sum, hn.2 δ]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [(hm z).2 δ]
    exact Finsupp.sum_congr fun γ _ => congrArg (_ * ·) (hk z γ)
  obtain ⟨m, hgeom⟩ := eventually_atTop.1 hg
  have choices (n : ℕ) : ∃ (N : ℕ) (f : Fin N → B.S.Test (B.P x).group)
      (t : Fin N → (D.E x s).Tests), m ≤ n →
      (∀ j, B.S.Support (B.P x) s (f j) ∧ Y.groupOrbits.Matches (f j) (pair (t j))) ∧
        L.source n h = ∑ j, f j ∧ K n = ∑ j, pair (t j) := by
    by_cases hn : m ≤ n
    · obtain ⟨h₁, h₂, h₃⟩ := hgeom n hn
      obtain ⟨N, f, t, ht⟩ := hs _ h₁ _ h₂ h₃
      exact ⟨N, f, t, fun _ => ht⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h => (hn h).elim⟩
  choose N f t H using choices
  refine ⟨L.b, L.d, L.χ, N, f, t, ?_, L.source_trace hc h hh N f ?_,
    L.target_trace hc k N t ?_⟩
  · filter_upwards [eventually_ge_atTop m] with n hn using (H n hn).1
  · filter_upwards [eventually_ge_atTop m] with n hn using (H n hn).2.1
  · filter_upwards [eventually_ge_atTop m] with n hn using (H n hn).2.2

end OrderedCuts

theorem orderedLifting : OrderedLiftingStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x s Y
  exact ⟨Y.smooth_iff, Y.split_iff, Y.build_lifts⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers
