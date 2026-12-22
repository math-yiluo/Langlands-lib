import Langlands.Endoscopy.CoTempered.Initial.Occurrence
import Langlands.Endoscopy.CoTempered.Initial.Residual
import Mathlib.Data.List.OfFn

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe w v a u g r i o l b p₁ p₂ r₁ r₂ o₁ o₂
variable {W : Type w} {U : Type a}

namespace HalfPull

variable {D' : W → ℕ → Module.End ℕ (U →₀ ℕ)}
    {emb : U → List (W × ℤ × ℕ) → Prop}
    (E : HalfPull D' emb) {b : W} {d : ℕ} {q : U}

def pairs (b : W) (d k : ℕ) : Multiset (W × ℤ × ℕ) :=
  2 • (Multiset.range k).map (fun j : ℕ => (b, (d : ℤ)-1-2*j, (1 : ℕ)))

private theorem pairs_succ {k : ℕ} (hd : 2 ≤ d) :
    pairs b d (k+1) = halfPoint b d ::ₘ halfPoint b d ::ₘ pairs b (d-2) k := by
  rw [pairs,pairs,show k+1 = 1+k by omega,Multiset.range_add,Multiset.map_add,Multiset.map_map]
  have he : (fun j : ℕ => (b, (d : ℤ)-1-2*j, (1 : ℕ))) ∘ (1+·) =
      fun j : ℕ => (b, ((d-2 : ℕ) : ℤ)-1-2*j, (1 : ℕ)) := by
    funext j
    simp only [Function.comp_apply,Prod.mk.injEq,true_and,and_true]
    omega
  rw [he]
  simp [halfPoint,two_nsmul,Multiset.range_succ,Multiset.cons_add,Multiset.add_cons]

private theorem mono (F : Module.End ℕ (U →₀ ℕ)) {x y : U →₀ ℕ} (h : x ≤ y) : F x ≤ F y := by
  obtain ⟨z,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact le_self_add

include E in
private theorem pull (hd : 2 ≤ d) (l L : List (W × ℤ × ℕ))
    (hs : l.Pairwise (fun s x => x.2.1 ≤ s.2.1)) (hm : halfPoint b d ∈ l)
    (hh : ∀ s ∈ l, s ≠ halfPoint b d → (d : ℤ)-1 ≤ s.2.1 →
       ∃ (c : W) (y : ℕ), s = (c,(y : ℤ),y+1))
    (he : emb q (L ++ l)) : emb q (L ++ halfPoint b d :: l.erase (halfPoint b d)) := by
  induction l generalizing L with
  | nil => simp at hm
  | cons s l ih =>
    by_cases h : s = halfPoint b d
    · subst s; simpa using he
    have hm' := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
    obtain ⟨hs',ho⟩ := List.pairwise_cons.mp hs
    have hle : (d : ℤ)-1 ≤ s.2.1 := hs' _ hm'
    obtain ⟨c,y,rfl⟩ := hh s (by simp) h hle
    have hx := ih (L ++ [(c,(y : ℤ),y+1)]) ho hm' (fun x h => hh x (List.mem_cons_of_mem _ h))
      (by simpa using he)
    rw [List.erase_cons_tail (by simp [h])]
    exact E.swap q L _ b c y d hd (by dsimp at hle; omega) (by simpa using hx)

include E in
private theorem step (hd : 2 ≤ d) (Δ : Multiset (W × ℤ × ℕ))
    (hh : ∀ s ∈ Δ, s ≠ halfPoint b d → (d : ℤ)-1 ≤ s.2.1 →
       ∃ (c : W) (y : ℕ), s = (c,(y : ℤ),y+1))
    (l : List (W × ℤ × ℕ)) (hl : (l : Multiset _) = halfPoint b d ::ₘ Δ)
    (hs : l.Pairwise (fun s x => x.2.1 ≤ s.2.1)) (he : emb q l) :
    ∃ (p : U) (l' : List (W × ℤ × ℕ)), single p 1 ≤ D' b d (single q 1) ∧ (l' : Multiset _) = Δ ∧
      l'.Pairwise (fun s x => x.2.1 ≤ s.2.1) ∧ emb p l' := by
  have hm : halfPoint b d ∈ l := by rw [← Multiset.mem_coe,hl]; simp
  have hh' (s) (h : s ∈ l) (hne : s ≠ halfPoint b d) := hh s (by
    rw [← Multiset.mem_coe,hl,Multiset.mem_cons] at h
    exact h.resolve_left hne) hne
  obtain ⟨p,hp,hpe⟩ := E.remove q _ b d hd (E.pull hd l [] hs hm hh' he)
  exact ⟨p,l.erase (halfPoint b d),hp,by rw [← Multiset.coe_erase,hl,Multiset.erase_cons_head],
    hs.sublist List.erase_sublist,hpe⟩

include E in
private theorem positive (Δ : Multiset (W × ℤ × ℕ))
    (hΔ : ∀ s ∈ Δ, ∃ (c : W) (y : ℕ), s = (c,(y : ℤ),y+1))
    (k : ℕ) (hd : 2*k ≤ d) (l : List (W × ℤ × ℕ)) (hl : (l : Multiset _) = Δ + pairs b d k)
    (hs : l.Pairwise (fun s x => x.2.1 ≤ s.2.1)) (he : emb q l) :
    ∃ p, single p 1 ≤ doubleJacquet D' b d k (single q 1) := by
  induction k generalizing d q l with
  | zero => exact ⟨q,le_rfl⟩
  | succ k ih =>
    let x := halfPoint b d
    let R := Δ + pairs b (d-2) k
    have hr (s) (h : s ∈ R) (hge : (d : ℤ)-1 ≤ s.2.1) :
        ∃ (c : W) (y : ℕ), s = (c,(y : ℤ),y+1) := by
      rcases Multiset.mem_add.mp h with h | h
      · exact hΔ s h
      rw [pairs,two_nsmul,Multiset.mem_add,or_self] at h
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
      dsimp at hge
      omega
    rw [pairs_succ (by omega),Multiset.add_cons,Multiset.add_cons] at hl
    obtain ⟨p,l',hp,hl',hs',he'⟩ := E.step (by omega) (x ::ₘ R)
      (fun s h he => hr s ((Multiset.mem_cons.mp h).resolve_left he)) l hl hs he
    obtain ⟨r,l'',hr',hl'',hs'',he''⟩ := E.step (by omega) R (fun s h _ => hr s h) l' hl' hs' he'
    obtain ⟨t,ht⟩ := ih (d := d-2) (by omega) l'' hl'' hs'' he''
    refine ⟨t,ht.trans ?_⟩
    rw [doubleJacquet,Module.End.mul_apply,pow_two,Module.End.mul_apply]
    exact mono _ (hr'.trans (mono _ hp))

end HalfPull

/-- A sorted embedding with the old segments and the two copies of every
positive singleton of the new block. -/
def HalfEmbedding (D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) (q : U)
    (φ : Multiset (W × ℕ)) (b : W) (n : ℕ) : Prop :=
  ∃ (emb : U → List (W × ℤ × ℕ) → Prop) (L : List (W × ℤ × ℕ)),
    HalfPull D' emb ∧ emb q L ∧ L.Pairwise (fun s x => x.2.1 ≤ s.2.1) ∧
    (L : Multiset _) = initialStandard φ + HalfPull.pairs b n (n/2)

variable {D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)} {A : Equiv.Perm U}
    {q : U} {b : W} {n : ℕ} {φ : Multiset (W × ℕ)}
    {Λ : Type l} {Z : StarData.{u,g,r,i,o}} {S₀ : StandardModules.{g,r,l} Λ} {ρ : Λ}

theorem HalfEmbedding.of_hnt (H : HNTRealization Z S₀ ρ) (ha : Z.factors.a.val = 1)
    (f : Λ → W) (hf : f ρ = b) (hφ : H.m₀.map (recordSegment f) = initialStandard φ)
    {emb : U → List (W × ℤ × ℕ) → Prop} (E : HalfPull D' emb)
    (he : emb q (List.ofFn (recordSegment f ∘ H.induced.seg))) :
    HalfEmbedding D' q φ b Z.b := by
  refine ⟨emb,_,E,he,List.pairwise_ofFn.mpr (fun _ _ h => H.antitone h.le),?_⟩
  rw [← Fin.univ_val_map, ← Multiset.map_map, H.induced.enum, HalfMultisegment.hnt,
    Multiset.map_add,hφ,HalfMultisegment.doubled,two_nsmul,Multiset.map_add,
    Multiset.map_map,HalfPull.pairs,two_nsmul]
  have h : recordSegment f ∘ HalfSegment.translate ρ Z.factors.a Z.factors.b =
      fun j : ℕ => (b, (Z.b : ℤ)-1-2*j, (1 : ℕ)) := by
    funext j
    simp [recordSegment,HalfSegment.translate,ha,hf,StarData.b]
  rw [h]

private theorem doubleJacquet_prefix {d k m : ℕ} {x : U →₀ ℕ} (hle : m ≤ k)
    (hz : doubleJacquet D b d m x = 0) : doubleJacquet D b d k x = 0 := by
  induction m generalizing k d x with
  | zero =>
    have : x = 0 := hz
    rw [this,map_zero]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [doubleJacquet,Module.End.mul_apply] at hz ⊢
      exact ih (by omega) hz

private theorem doubleJacquet_dual (h : ∀ d, 2 ≤ d → AubertDerivative A (D b d) (D' b d))
    (k d : ℕ) (hd : 2*k ≤ d) :
    AubertDerivative A (doubleJacquet D b d k) (doubleJacquet D' b d k) := by
  induction k generalizing d with
  | zero => exact fun _ => rfl
  | succ k ih =>
    rw [doubleJacquet,doubleJacquet]
    exact AubertDerivative.comp (fun v => (h d (by omega)).power 2 v) (ih (d-2) (by omega))

theorem HalfEmbedding.prefix (H : HalfEmbedding D' (A q) φ b n)
    (h : ∀ d, 2 ≤ d → AubertDerivative A (D b d) (D' b d)) (m : ℕ) (hm : m ≤ n/2) :
    doubleJacquet D b n m (single q 1) ≠ 0 := by
  obtain ⟨emb,L,E,he,hs,hl⟩ := H
  have hΔ (s) (hx : s ∈ initialStandard φ) : ∃ (c : W) (y : ℕ), s = (c,(y : ℤ),y+1) := by
    obtain ⟨c,_,hx⟩ := Multiset.mem_sum.mp hx
    exact ⟨c,_,Multiset.mem_singleton.mp hx⟩
  obtain ⟨p,hp⟩ := E.positive _ hΔ (n/2) (d := n) (by omega) L hl hs he
  intro hz
  have ht := doubleJacquet_dual h (n/2) n (by omega) (single q 1)
  rw [doubleJacquet_prefix hm hz, map_zero, aubertAction_single] at ht
  rw [← ht, single_le_iff] at hp
  simp at hp

private theorem doubleJacquet_odd (k : ℕ) :
    doubleJacquet D b (2*k+1) k = pairJacquet D b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega,doubleJacquet,pairJacquet,
      show 2*k+3-2 = 2*k+1 by omega,ih]

theorem prefix_of_pair (hn : ¬Even n)
    (h : ∀ d, 2 ≤ d → AubertDerivative A (D b d) (D' b d)) {p : U}
    (hp : single p 1 ≤ pairJacquet D' b (n/2) (single (A q) 1))
    (m : ℕ) (hm : m ≤ n/2) : doubleJacquet D b n m (single q 1) ≠ 0 := by
  have he : 2*(n/2)+1 = n := by obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn; omega
  have hh := doubleJacquet_odd (D := D') (b := b) (n/2)
  rw [he] at hh
  intro hz
  have ht := doubleJacquet_dual h (n/2) n (by omega) (single q 1)
  rw [doubleJacquet_prefix hm hz, map_zero, aubertAction_single, hh] at ht
  rw [← ht, single_le_iff] at hp
  simp at hp

theorem initialInputs_of_opposite [DecidableEq W] {S : DerivativeSystem.{w,v} W}
    (j : S.Rep ↪ U)
    (htop : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      ∃ B : FullBlock.{w,v,a,p₁,p₂,r₁,r₂,o₁,o₂} S σ (j σ) (D c d) c d, B.Output j)
    (hS : S.Criterion) (T : Setting.{w,v,b} S) (hB : T.initialBlocks)
    (ha : ∀ d, 2 ≤ d → AubertDerivative A (D T.b d) (D' T.b d))
    (he : ∀ π, T.IsHNT π → ¬(∃ e, (T.b,e) ∈ T.φ₀ ∧ T.n ≤ e) →
      0 < (T.n - T.dLow) / 2 → HalfEmbedding D' (A (j (T.dual π))) T.φ₀ T.b T.n)
    (hbranch : ¬Even T.n → (∀ e, (T.b,e) ∉ T.φ₀) →
      ∃ π π', π ≠ π' ∧ T.IsHNT π ∧ T.IsHNT π') :
    T.Inputs := by
  refine initialInputs_of_jacquet j D htop hS T hB ?_ hbranch
  intro π hπ hu hp
  exact (he π hπ hu hp).prefix ha _ (by omega)

end Langlands.Endoscopy.CoTempered
