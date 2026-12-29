import Langlands.Endoscopy.Classification.OrderedCosets
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis Filter
open scoped Classical
universe u v w i g r o a

namespace LocalGroup.Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f)

private theorem expand_cosets (hd : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    (hc : IsCompact {m : C.M | m.val ∈ T.K}) :
    ∃ (S : Finset C.M) (r : C.M → ℂ), (∀ m ∈ S, f m ≠ 0) ∧
      f = ∑ m ∈ S, r m • C.baseCoset T hc m ∧
      ∀ n, C.deep T n = ∑ m ∈ S, r m • C.liftedCoset T n m := by
  let := C.na
  let := C.lc
  let := C.lcM
  let := C.haarM
  obtain ⟨S, r, h, eq, h'⟩ := hd (measure L H) C.dm T hc
  refine ⟨S, r, h, eq, fun n => ?_⟩
  unfold deep liftedCoset
  rw [h' n, map_sum]
  simp only [map_smul]

private theorem lifted_mem (n : ℕ) (m : C.M) {y : L.X}
    (hy : C.liftedCoset T n m y ≠ 0) :
    ∃ k ∈ T.K, y = k.val * (b.val.val.val ^ n * m.val.val) := by
  let := C.na
  let := C.lc
  let := C.lcM
  unfold liftedCoset at hy
  by_cases h : y ∈ H
  · rw [SchwartzBruhat.extendZero_apply_of_mem _ _ h] at hy
    let t := b.val ^ n * m
    let k := (⟨y,h⟩ : H.toSubgroup) * t.val⁻¹
    refine ⟨k, ?_, ?_⟩
    · by_contra hk
      apply hy
      change C.weight t * (_ * Hecke.HeckeAlgebra.normalizedIndicator (measure L H)
        T.K T.compact k) = 0
      rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hk]
      simp
    · change y = (y * (b.val.val.val ^ n * m.val.val)⁻¹) * _
      rw [inv_mul_cancel_right]
  · exact False.elim (hy (SchwartzBruhat.extendZero_apply_of_not_mem _ _ h))

private theorem deep_mem (hd : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    (hc : IsCompact {m : C.M | m.val ∈ T.K}) (hb : b.val ∈ C.leviGroup.identity)
    (ht : ∀ u ∈ T.K, u.val ∈ L.identity) (n : ℕ) {y : L.X} (hy : C.deep T n y ≠ 0) :
    ∃ m, f m ≠ 0 ∧ (y ∈ L.identity ↔ m ∈ C.leviGroup.identity) := by
  obtain ⟨S, r, hS, _, h⟩ := C.expand_cosets T hd hc
  rw [h n, Submodule.coe_sum, Finset.sum_apply] at hy
  obtain ⟨m, hm, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hu : C.liftedCoset T n m y ≠ 0 := by
    intro he
    apply hn
    change r m * C.liftedCoset T n m y = 0
    rw [he, mul_zero]
  obtain ⟨k, hk, rfl⟩ := C.lifted_mem T n m hu
  refine ⟨m, hS m hm, ?_⟩
  rw [← mul_assoc]
  exact L.identity.toSubgroup.mul_mem_cancel_left
    (L.identity.mul_mem (ht k hk) (L.identity.pow_mem hb n))

private theorem transfer_one {I : Type*} (hd : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    (hc : IsCompact {m : C.M | m.val ∈ T.K})
    (A : I → Distribution L.X) (R : ℕ → I → Distribution C.M)
    (h : ∀ m, f m ≠ 0 → ∀ᶠ n in atTop, ∀ δ, A δ (C.liftedCoset T n m) =
      R n δ (C.baseCoset T hc m)) :
    ∀ᶠ n in atTop, ∀ δ, A δ (C.deep T n) = R n δ f := by
  obtain ⟨S, r, hS, hf, ht⟩ := C.expand_cosets T hd hc
  filter_upwards [eventually_all_finset S |>.mpr (fun m hm => h m (hS m hm))] with n hn
  intro δ
  rw [ht n, map_sum, show R n δ f = _ from congrArg (R n δ) hf, map_sum]
  exact Finset.sum_congr rfl fun m hm => by rw [map_smul, map_smul, hn m hm δ]

private theorem tensor_def {X Y : Type g} [TopologicalSpace X] [TopologicalSpace Y]
    (f : SchwartzBruhat X) (h : SchwartzBruhat Y) :
    f.tensor h = SchwartzBruhat.tensorBilinear f h := rfl

private theorem transfer_two {I : Type*} {L' : LocalGroup.{g}} {H' : OpenSubgroup L'.X}
    (E : Cut L' H') {d : Subgroup.center E.M} {h : SchwartzBruhat E.M} (U : E.Level d h)
    (hd : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    (hc : IsCompact {m : C.M | m.val ∈ T.K}) (hc' : IsCompact {m : E.M | m.val ∈ U.K})
    (A : I → Distribution (L.X × L'.X)) (R : ℕ → I → Distribution (C.M × E.M))
    (he : ∀ m l, f m ≠ 0 → h l ≠ 0 → ∀ᶠ n in atTop, ∀ δ,
      A δ ((C.liftedCoset T n m).tensor (E.liftedCoset U n l)) =
        R n δ ((C.baseCoset T hc m).tensor (E.baseCoset U hc' l))) :
    ∀ᶠ n in atTop, ∀ δ, A δ ((C.deep T n).tensor (E.deep U n)) = R n δ (f.tensor h) := by
  obtain ⟨S, r, hS, hf, ht⟩ := C.expand_cosets T hd hc
  obtain ⟨V, q, hV, hh, hu⟩ := E.expand_cosets U hd hc'
  filter_upwards [(eventually_all_finset S).mpr (fun m hm => (eventually_all_finset V).mpr
    (fun l hl => he m l (hS m hm) (hV l hl)))] with n hn
  intro δ
  rw [ht n, hu n, congrArg (fun k => R n δ (SchwartzBruhat.tensor k h)) hf,
    congrArg (fun k => R n δ (SchwartzBruhat.tensor _ k)) hh]
  simp only [tensor_def, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  exact congrArg (r m • ·) (hn m hm l hl δ)

end LocalGroup.Cut

namespace PacketTable.Transfers
open OrderedCuts

private theorem row_apply {I X : Type g} [TopologicalSpace X] (A : I → Distribution X)
    (c : I →₀ ℂ) (f : SchwartzBruhat X) :
    Finsupp.linearCombination ℂ A c f = c.sum fun i w => w * A i f := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

private theorem scaled_row {I X : Type g} [TopologicalSpace X] (A : I → Distribution X)
    (c : I →₀ ℂ) (t : ℂ) (f : SchwartzBruhat X) :
    (t • c).sum (fun i w => w * A i f) = t * Finsupp.linearCombination ℂ A c f := by
  rw [← row_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

private theorem connected_factor {M : Multiset B.C.Block} (d : B.Side x M)
    (C : LocalGroup.Cut (B.group d.key) (B.acting d.key 0))
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f) (n : ℕ) :
    ∃ t : B.S.ConnectedTest d.factor.param.group, (d.atKey rfl t).val = C.deep T n := by
  have aux {G H : B.C.G} (e : G = H) :
      Function.Surjective (fun f : B.S.ConnectedTest G => (e ▸ f : B.S.ConnectedTest H)) := by
    subst H
    exact Function.surjective_id
  have sur : Function.Surjective (d.atKey (y := d.key) rfl) := aux _
  have hs : ∀ y, y ∉ (B.group d.key).identity → C.deep T n y = 0 := by
    intro y hy
    apply SchwartzBruhat.extendZero_apply_of_not_mem
    simpa [PacketTable.acting] using hy
  obtain ⟨t, ht⟩ := sur ⟨C.deep T n, hs⟩
  exact ⟨t, congrArg Subtype.val ht⟩

private def center_pair {G H : Type g} [Group G] [Group H]
    (d : Subgroup.center G) (e : Subgroup.center H) : Subgroup.center (G × H) :=
  ⟨(d.val,e.val), Subgroup.mem_center_iff.mpr fun y =>
    Prod.ext (Subgroup.mem_center_iff.mp d.property y.1)
      (Subgroup.mem_center_iff.mp e.property y.2)⟩

set_option maxHeartbeats 1200000 in
theorem orderedCosets : OrderedCosetsStatement.{u,v,w,i,g,r,o,a} := by
  intro hd W _ _ K B D x s Y p hm
  let C := Y.ambient.cut p
  let P := fun z => Y.pos.cut (Y.rows.target p z).1
  let N := fun z => Y.neg.cut (Y.rows.target p z).2
  obtain ⟨b, d, e, χ, c, hb, hs, ht⟩ := hm
  choose T hc hK hs using hs
  choose U V hu hv ht using ht
  choose m f h hk using fun z (k : Y.PairTest (Y.rows.target p z)) =>
    Distribution.TensorProductProof.exists_eq_sum_tensor k
  let R := fun z k j => U z (f z k j) (h z k j)
  let S := fun z k j => V z (f z k j) (h z k j)
  let L : Y.TestLifts p :=
    { b := b
      d := fun z => center_pair (d z) (e z)
      χ := χ
      coeff := fun z n δ => (χ z : ℂ) ^ n • c z n δ
      source := fun n q => if hq : Y.Supported p q then C.deep (T q hq) n else 0
      target := fun z n k => (χ z : ℂ) ^ n •
        ∑ j, SchwartzBruhat.tensor ((P z).deep (R z k j) n) ((N z).deep (S z k j) n) }
  refine ⟨L, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q hq
    let A := fun δ => (B.group x).orbital (Y.groupOrbits.source δ)
    let B' := fun z γ => C.leviGroup.orbital ((Y.leviOrbits p z).source γ)
    let Z := fun n δ => ∑ z, Finsupp.linearCombination ℂ (B' z) (L.coeff z n δ)
    have hcos := C.transfer_one (T q hq) hd (hc q hq) A Z (by
      intro l hl
      filter_upwards [hs q hq l hl] with n hn
      intro δ
      rw [hn δ]
      simp only [Z, L, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        row_apply, B', C])
    filter_upwards [hcos] with n hn
    have he : L.source n q = C.deep (T q hq) n := dite_eq_left hq
    rw [he]
    constructor
    · intro hO
      constructor
      · intro hplus y hy
        by_contra hne
        obtain ⟨l, hl, hm⟩ := C.deep_mem (T q hq) hd (hc q hq) hb (hK q hq) n hne
        exact hy (hm.mpr (by by_contra hn; exact hl ((hq hO).1 hplus l hn)))
      · intro hminus y hy
        by_contra hne
        obtain ⟨l, hl, hm⟩ := C.deep_mem (T q hq) hd (hc q hq) hb (hK q hq) n hne
        exact hl ((hq hO).2 hminus l (hm.mp hy))
    · intro δ
      simpa only [Z, A, B', C, LinearMap.sum_apply, row_apply] using hn δ
  · intro z k
    let A := Y.groupOrbits.target
    let B' := (Y.leviOrbits p z).target
    let Z := fun n δ => Finsupp.linearCombination ℂ B' (c z n δ)
    have hcos := eventually_all.mpr fun j =>
      (P z).transfer_two (R z k j) (N z) (S z k j) hd
        (hu z (f z k j) (h z k j)) (hv z (f z k j) (h z k j)) A Z (by
          intro l l' hl hl'
          filter_upwards [ht z (f z k j) (h z k j) l l' hl hl'] with n hn
          intro δ
          exact (hn δ).trans (row_apply B' (c z n δ) _).symm)
    filter_upwards [hcos] with n hn
    constructor
    · apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j _
      obtain ⟨t, ht⟩ := connected_factor (D.choice x s).pos (P z) (R z k j) n
      obtain ⟨u, hu⟩ := connected_factor (D.choice x s).neg (N z) (S z k j) n
      apply Submodule.subset_span
      exact ⟨(t,u), congrArg₂ SchwartzBruhat.tensor ht hu⟩
    · intro δ
      change A δ ((χ z : ℂ) ^ n • _) = ((χ z : ℂ) ^ n • c z n δ).sum
        (fun γ w => w * B' γ k)
      rw [scaled_row B', map_smul, smul_eq_mul, map_sum]
      congr 1
      refine Eq.trans ?_ (congrArg (Z n δ) (hk z k)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => hn j δ
  · intro q hq
    exact ⟨T q hq, Eventually.of_forall fun _ => dite_eq_left hq⟩
  · intro z k
    exact ⟨d z, e z, rfl, m z k, f z k, h z k, R z k, S z k, hk z k,
      Eventually.of_forall fun _ => rfl⟩

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
