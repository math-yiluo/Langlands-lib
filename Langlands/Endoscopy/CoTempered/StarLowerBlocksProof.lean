import Langlands.Endoscopy.CoTempered.StarLowerBlocks
import Langlands.Endoscopy.CoTempered.Initial.Characters

/-! # Shortening every copy of the selected block

This file proves `StarLowerBlocksStatement`, the realization in the original
group family of the parameter obtained by shortening every copy of a block,
used for Theorem C.4.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
arXiv:2410.13504v3.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Matrix
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe t v k i g r o s w u

namespace StarLowerBlocks

open private InitialOrdinary.lengthLe from
  Langlands.Endoscopy.CoTempered.Initial.Characters

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Y : Type s} [Group Y] [TopologicalSpace Y]
    {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)} (M : B.TensorCatalog π)
    {W : Type w} {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    {basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)} {L : TableLabels B W}
    {x : Key K} {e : StarCoordinates F x.G base} (A : TemperedBlockLabels L basis x e)

private theorem factor (P : B.Presents x) (hx : x.G.Tempered x.ψ) (j : (B.P x).I)
    (w : x.G.Weil) (d : SL₂) :
    trace (A.base j (e.move w)).val * trace (GlobalGL.arthurHom (L.label x j).2.toPNat' d).val =
    trace (M.τ (M.shape ((B.P x).block j)).1 (M.weil x.G x.field_eq w)).val *
      trace (GlobalGL.arthurHom (M.shape ((B.P x).block j)).2.1 d).val := by
  let b := (B.P x).block j
  have hb : (M.shape b).2.2.val = 1 := by
    rw [← M.adim]
    apply P.2.mp hx
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))))
  have H := M.toBlockModels.trace x.G x.field_eq b (M.weil x.G x.field_eq w) d 1
  rw [MulEquiv.symm_apply_apply,M.tensor_trace] at H
  have ht : PacketTable.TensorCatalog.slTrace (M.shape b).2.2 1 = 1 := by
    change trace (GlobalGL.arthurHom (M.shape b).2.2 1).val = 1
    simp [hb]
  rw [ht,mul_one] at H
  rw [← A.trace_eq j w d 1]
  exact H

include A in
private theorem length (P : B.Presents x) (hx : x.G.Tempered x.ψ) (j : (B.P x).I) :
    (L.label x j).2.toPNat' = (M.shape ((B.P x).block j)).2.1 := by
  let a := M.rank (M.shape ((B.P x).block j)).1
  let n := (L.label x j).2.toPNat'
  let m := (M.shape ((B.P x).block j)).2.1
  have H (d : SL₂) : (A.dim j : ℂ) * trace (GlobalGL.arthurHom n d).val =
      (a.val : ℂ) * trace (GlobalGL.arthurHom m d).val := by
    simpa only [map_one,Units.val_one,trace_one,Fintype.card_fin] using factor M A P hx j 1 d
  have hp : 0 < A.dim j := by
    have hh : A.dim j * n.val = a.val * m.val := by
      have hh := H 1
      simp at hh
      exact_mod_cast hh
    exact Nat.pos_of_mul_pos_right (hh.symm ▸ Nat.mul_pos a.pos m.pos)
  exact Subtype.ext (le_antisymm (InitialOrdinary.lengthLe m n _ _ hp fun d => (H d).symm)
    (InitialOrdinary.lengthLe n m _ _ a.pos H))

private theorem baseTrace (P : B.Presents x) (hx : x.G.Tempered x.ψ) (j : (B.P x).I)
    (w : weilSubgroup F.F F.E) : trace (A.base j w).val =
    trace (M.τ (M.shape ((B.P x).block j)).1 (M.weil x.G x.field_eq (e.move.symm w))).val := by
  have H := factor M A P hx j (e.move.symm w) 1
  rw [e.move.apply_symm_apply, length M A P hx j] at H
  simp only [map_one,Units.val_one,trace_one,Fintype.card_fin] at H
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (PNat.pos _).ne') H

include A in
private theorem common (P : ∀ x, B.Presents x) (hx : x.G.Tempered x.ψ) (j : (B.P x).I)
    {y : Key K} {f : StarCoordinates F y.G base} (C : TemperedBlockLabels L basis y f)
    (hy : y.G.Tempered y.ψ) (l : (B.P y).I)
    (he : (M.shape ((B.P x).block j)).1 = (M.shape ((B.P y).block l)).1) :
    (L.label x j).1 = (L.label y l).1 := by
  have hp : 0 < C.dim l := by
    have H := C.label l
    unfold matrixConstituents at H
    split at H
    next hc =>
      rw [weilConstituents_irreducible ⟨matrixObject (C.base l),hc⟩ (C.simple l),
        Multiset.singleton_inj] at H
      have h := (basis (L.label y l).1).1.pos
      rw [← H] at h
      change 0 < Module.finrank ℂ (Fin (C.dim l) → ℂ) at h
      simpa using h
    next => simp at H
  refine (InitialOrdinary.matchLabel basis (m := 1) (n := 1)
    (A.base j) (C.base l) (A.simple j) (C.simple l) (A.label j) (C.label l) hp ?_).1
  intro w d
  have hw := (M.common x.G y.G x.field_eq y.field_eq (e.move.symm w) (f.move.symm w)).mp
    (base.injective (by rw [← e.agrees,← f.agrees,e.move.apply_symm_apply,f.move.apply_symm_apply]))
  rw [baseTrace M A (P x) hx,baseTrace M C (P y) hy,he,hw]

private def tag (name : M.T → W) (b : B.C.Block) : W × ℕ :=
  (name (M.shape b).1, (M.shape b).2.1.val)

private theorem names (P : ∀ x, B.Presents x) (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E))
    (L : TableLabels B W) (coords : ∀ x : Key K, Nonempty (StarCoordinates F x.G base))
    (labels : ∀ x : Key K, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels L basis x e)) (other : W) :
    ∃ name : M.T → W, ∀ x : Key K, x.G.Tempered x.ψ → ∀ j,
      tag M name ((B.P x).block j) = L.label x j := by
  let seen (a : M.T) (w : W) := ∃ x : Key K, x.G.Tempered x.ψ ∧ ∃ j : (B.P x).I,
    (M.shape ((B.P x).block j)).1 = a ∧ (L.label x j).1 = w
  let name (a : M.T) := if h : ∃ w, seen a w then h.choose else other
  refine ⟨name, ?_⟩
  intro x hx j
  let A := (labels x hx (coords x).some).some
  apply Prod.ext
  · have h : ∃ w, seen (M.shape ((B.P x).block j)).1 w := ⟨_,x,hx,j,rfl,rfl⟩
    change name _ = _
    rw [show name _ = h.choose from dite_eq_left h]
    obtain ⟨y,hy,l,he,hl⟩ := h.choose_spec
    exact hl.symm.trans (common M (labels y hy (coords y).some).some P hy l A hx j he)
  · change (M.shape ((B.P x).block j)).2.1.val = _
    rw [← length M A (P x) hx, PNat.toPNat'_coe (A.pos j)]

private theorem diffuse {ρ : W} {d : ℕ} (s : Multiset (W × ℕ)) (a : W × ℕ)
    (h : a ≠ (ρ,d)) : lowerBlocks ρ d (a ::ₘ s) = a ::ₘ lowerBlocks ρ d s := by
  simp [lowerBlocks, h, Ne.symm h]

private theorem hit {ρ : W} {d : ℕ} (s : Multiset (W × ℕ)) :
    lowerBlocks ρ d ((ρ,d) ::ₘ s) = if 2 < d then (ρ,d-2) ::ₘ lowerBlocks ρ d s
      else lowerBlocks ρ d s := by
  by_cases h : 2 < d <;> simp [lowerBlocks, h, Multiset.replicate_succ]

private theorem modify (step : StarBlockChangeStatement.{t,v,k,i,g,r,o,s})
    (A : PacketCoordinates B) (x : Key K) (name : M.T → W) (ρ : W) (d : ℕ) (hd : 2 ≤ d)
    (s : Multiset B.C.Block)
    (good : ∀ b ∈ s, B.C.arthurDim b = 1 ∧ B.C.goodType (B.P x).group b) :
    ∃ s' : Multiset B.C.Block,
      (∀ c ∈ s', B.C.arthurDim c = 1 ∧ B.C.goodType (B.P x).group c) ∧
      B.C.dimension s % 2 = B.C.dimension s' % 2 ∧
      (K = none → ∀ w, B.blockDet x.G x.field_eq s' ((w,1),1) =
        B.blockDet x.G x.field_eq s ((w,1),1)) ∧
      s'.map (tag M name) = lowerBlocks ρ d (s.map (tag M name)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,good,rfl,fun _ _ => rfl,by simp [lowerBlocks]⟩
  | cons b s ih =>
    obtain ⟨hb,gb⟩ := good b (Multiset.mem_cons_self _ _)
    obtain ⟨z,gz,hz,dz,ez⟩ := ih fun c hc => good c (Multiset.mem_cons_of_mem hc)
    by_cases he : tag M name b = (ρ,d)
    · have h1 : name (M.shape b).1 = ρ := congrArg Prod.fst he
      have h2 : (M.shape b).2.1.val = d := congrArg Prod.snd he
      obtain ⟨del,sub⟩ := step M A x b hb gb
      by_cases h : 2 < d
      · let n : ℕ+ := ⟨d - 2, by omega⟩
        let c := M.shape.symm ((M.shape b).1,n,1)
        have ec : M.shape c = ((M.shape b).1,n,1) := M.shape.apply_symm_apply _
        have hc : B.C.arthurDim c = 1 := by rw [M.adim,ec]; rfl
        have hl : (M.shape b).2.1.val = (M.shape c).2.1.val + 2 := by
          rw [ec]; change _ = d-2+2; omega
        obtain ⟨gc,dc⟩ := sub c hc (by rw [ec]) hl
        refine ⟨c ::ₘ z, ?_, ?_, ?_, ?_⟩
        · simpa only [Multiset.forall_mem_cons] using And.intro (And.intro hc gc) gz
        · have hs : B.C.dim b = B.C.dim c + (M.rank (M.shape b).1).val * 2 := by
            simp only [ECR.Catalog.dim, hb, hc, mul_one, M.ldim,hl,ec,mul_add]
          simp only [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons, hs] at hz ⊢
          omega
        · intro hk w
          simp only [PacketTable.blockDet,Multiset.map_cons,Multiset.prod_cons,dc hk w]
          exact congrArg (_ * ·) (dz hk w)
        · have ht : tag M name c = (ρ,d-2) := by rw [tag,ec]; exact Prod.ext h1 rfl
          rw [Multiset.map_cons,Multiset.map_cons,he,hit,ite_eq_left h,ht,ez]
      · have hl : (M.shape b).2.1.val = 2 := by omega
        refine ⟨z,gz,?_,?_,?_⟩
        · simp only [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons,
            ECR.Catalog.dim,hb,mul_one,M.ldim,hl] at hz ⊢
          omega
        · intro hk w
          simp only [PacketTable.blockDet,Multiset.map_cons,Multiset.prod_cons,del hl hk w,one_mul]
          exact dz hk w
        · rw [Multiset.map_cons,he,hit,ite_eq_right h,ez]
    · refine ⟨b ::ₘ z,?_,?_,?_,?_⟩
      · simpa only [Multiset.forall_mem_cons] using And.intro (And.intro hb gb) gz
      · simp only [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at hz ⊢
        omega
      · intro hk w
        simp only [PacketTable.blockDet,Multiset.map_cons,Multiset.prod_cons]
        exact congrArg (_ * ·) (dz hk w)
      · rw [Multiset.map_cons,Multiset.map_cons,diffuse _ _ he,ez]

private theorem asLabels (name : M.T → W)
    (hn : ∀ j, tag M name ((B.P x).block j) = L.label x j) (hx : (B.P x).bad = 0) :
    (B.P x).blocks.map (tag M name) = Finset.univ.val.map (L.label x) := by
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,hx,Multiset.map_zero,zero_add,add_zero,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => hn j

private theorem ground_surj (G : Index (Quadratic V)) (h : G.extension = none) (v : V) :
    ∃ w : G.Weil, ground G w = v := by
  cases G <;> first | exact ⟨v,rfl⟩ | cases h

end StarLowerBlocks
open StarLowerBlocks

/-- Shortening every copy of a block `(ρ,d)` with `d ≥ 2` in a tempered
occurrence of good parity gives the labels of a tempered key of good parity
in the same group family. -/
theorem starLowerBlocks : StarLowerBlocksStatement.{t,v,k,i,g,r,o,s,w,u} := by
  intro step key assembly sum parity index V _ _ K B Y _ _ π M A det P W _ F base basis L
    coords labels σ ρ d hd _
  obtain ⟨name,hn⟩ := names M P basis L coords labels ρ
  have hg (b) (hb : b ∈ (B.P σ.key).blocks) :
      B.C.arthurDim b = 1 ∧ B.C.goodType (B.P σ.key).group b := by
    refine ⟨(P σ.key).2.mp σ.tempered b hb, ?_⟩
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,σ.good,Multiset.map_zero,zero_add,
      add_zero,Multiset.mem_map] at hb
    obtain ⟨j,_,rfl⟩ := hb
    exact (B.P σ.key).good j
  obtain ⟨z,gz,hz,dz,ez⟩ := modify M step A σ.key name ρ d hd (B.P σ.key).blocks hg
  have same (hk : K = none) : B.C.det z = B.C.det (B.P σ.key).blocks := by
    obtain ⟨q,surj,hq⟩ := det hk
    apply MonoidHom.ext
    intro b
    obtain ⟨v,rfl⟩ := surj b
    obtain ⟨w,rfl⟩ := ground_surj σ.key.G (σ.key.field_eq.trans hk) v
    apply Units.ext
    rw [hq σ.key.G σ.key.field_eq z w 1 1, hq σ.key.G σ.key.field_eq _ w 1 1, dz hk]
  rw [B.degree σ.key] at hz
  obtain ⟨y,fam,hy,good,eq⟩ := key assembly sum parity index M A det P σ.key z gz hz same
  refine ⟨y,hy,good,fam,?_⟩
  rw [← asLabels M name (hn y hy) good,eq,ez,asLabels M name (hn σ.key σ.tempered) σ.good]
  rfl

end Langlands.Endoscopy.CoTempered
