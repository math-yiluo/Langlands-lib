import Langlands.Endoscopy.CoTempered.JacquetStepA

/-! # Comparing the marked generator values after an ascending derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open JacquetBlocks Multiset
universe u g r i o w v j
variable {W : Type w} [DecidableEq W] {S : DerivativeSystem.{w,v} W}
    {X Y : StarCaseData.{u,g,r,i,o,w} W} {C : StarChain X.φ₀ X.p₀}

namespace JacquetDataA
variable (H : JacquetDataA.{u,g,r,i,o,w,v,j} X Y C)

theorem run (ha : JacquetAscentStatement.{w,v}) (hc : C.CaseA) (σ : H.S.Rep)
    (hp : ∀ e, (H.S.param σ).count (C.ρ,e) = X.φ₀.count (C.ρ,e))
    (hv : ∀ e, (C.ρ,e) ∈ X.φ₀ → X.p₀ C.ρ e = H.S.cotValue σ C.ρ e) :
    ∃ τ, H.S.ascend C.ρ C.d σ ((C.t-C.d)/2) = some τ ∧
      H.S.param τ = residualA (H.S.param σ) C.ρ C.d C.t C.m ∧
      ∀ c e, (c,e) ∈ H.S.param τ → H.S.cotValue τ c e = shifted (H.S.cotValue σ) C.ρ C.d C.t c e := by
  have hm (e) : (C.ρ,e) ∈ H.S.param σ ↔ (C.ρ,e) ∈ X.φ₀ := by
    rw [← count_pos,hp,count_pos]
  have hd := C.mem _ le_rfl C.dt rfl
  have hn : H.S.deriv C.ρ C.d σ ≠ none := by
    apply DerivativeSystem.first_nonzero H.criterion C.hd ((hm _).mpr hd)
    intro h
    have hl : C.lower := h.imp_right (hm _).mp
    have hvd := hc.resolve_left (not_not.mpr hl)
    rw [← hv _ hd,hvd.2]
    unfold formalValue
    split
    · rfl
    · exact hv _ (Or.resolve_left hl (by omega))
  have dt := C.dt
  have parity := C.parity
  have he : C.d + 2*((C.t-C.d)/2) = C.t := by omega
  have h := ha H.S H.criterion σ C.ρ C.d ((C.t-C.d)/2) C.hd ((hm _).mpr hd) hn
    (fun i hi hle => (hp _).trans (C.single _ (by omega) (by omega) (by omega)))
    (fun hd e hm' => ⟨H.lengths _ ((hm _).mp hm'), by
      have := H.parity e ((hm _).mp hm'); rw [Nat.even_iff]; omega⟩)
  rw [he,hp] at h
  exact h

theorem runData (ha : JacquetAscentStatement.{w,v}) (hc : C.CaseA) :
    H.S.ascend C.ρ C.d H.σ ((C.t-C.d)/2) = some H.σ' ∧
    Y.φ₀ = residualA X.φ₀ C.ρ C.d C.t C.m ∧
    (∀ c e, (c,e) ∈ Y.φ₀ → Y.p₀ c e = shifted X.p₀ C.ρ C.d C.t c e) ∧
    Y.D.factors.n < X.D.factors.n := by
  obtain ⟨τ,ht,hp,hv⟩ := H.run ha hc H.σ (fun e => by rw [H.param]) (H.values C.ρ)
  have hτ := H.identifies τ ht
  subst τ
  rw [H.param,H.param'] at hp
  rw [H.param'] at hv
  have hm : 0 < C.m := count_pos.mpr (C.mem _ le_rfl C.dt rfl)
  have hd := C.hd
  have dt := C.dt
  have parity := C.parity
  refine ⟨ht,hp,?_,?_⟩
  · intro c e hmem
    rw [H.values' _ _ hmem,hv _ _ hmem,shifted,shifted]
    split
    · next h => exact (H.values _ _ (C.mem _ h.2.1 h.2.2.1 h.2.2.2)).symm
    · next h =>
      rw [hp,mem_residualA (m := C.m) rfl hm (fun hn => C.single _ (by omega) le_rfl parity)] at hmem
      rcases hmem with ⟨ho,_⟩ | ⟨hg,he⟩
      · exact (H.values c e ho).symm
      · obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
        exact (h ⟨he₁,by omega,by omega,by omega⟩).elim
  · rw [← X.degree,← Y.degree,H.dim,hp]
    exact lt_residualA X.dim H.pos rfl hm C.hd (C.mem _ dt le_rfl parity) dt parity.symm

end JacquetDataA

/-- The two rules for a determined mark and the even empty case of Lemma 7.1.3. -/
structure MarkRule (φ : Multiset (W × ℕ)) (p : W → ℕ → ℂ) (b : W) (n : ℕ) (v : ℂ) : Prop where
  parity : ∀ e, (b,e) ∈ φ → e % 2 = n % 2
  upper : ∀ e, (b,e) ∈ φ → n ≤ e → (∀ l, (b,l) ∈ φ → n ≤ l → e ≤ l) → v = p b e
  lower : ∀ e, (b,e) ∈ φ → e < n → (∀ l, (b,l) ∈ φ → l ≤ e) → v = p b e
  empty : Even n → (∀ l, (b,l) ∉ φ) → v = 1

namespace JacquetMark
variable {σ : S.Rep} (A : JacquetMark.{u,g,r,i,o,w,v,j} S X σ)

include A in
omit [DecidableEq W] in
theorem rule (hS : S.Criterion) (hp : S.param σ = X.φ₀)
    (hv : ∀ c e, (c,e) ∈ X.φ₀ → X.p₀ c e = S.cotValue σ c e) :
    MarkRule X.φ₀ X.p₀ X.block X.D.b X.D.ambientValue := by
  have hval (e) (he : (A.T.b,e) ∈ A.T.φ₀) : A.T.p₀ A.T.b e = X.p₀ A.T.b e := by
    rw [A.T.pairing₀ _ _ he, A.atBase, A.blocks, hv _ _ (A.blocks ▸ he),
      DerivativeSystem.cotValue,hp]
  rw [A.marked, ← A.label, ← A.length, ← A.blocks]
  obtain ⟨hu,hl,_⟩ := neighborSign S hS A.T A.inputs
  constructor
  · intro e he
    have h := A.T.parity e he
    simp only [Nat.even_iff] at h
    omega
  · intro e he hne hmin
    have hex := show ∃ l, (A.T.b,l) ∈ A.T.φ₀ ∧ A.T.n ≤ l from ⟨e,he,hne⟩
    obtain ⟨hm,hn,h⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hex)
    have heq : A.T.dUp = e := le_antisymm (h _ he hne) (hmin _ hm hn)
    rw [hu _ A.hnt hex,heq,hval e he]
  · intro e he hen hmax
    have hex := show ∃ l, (A.T.b,l) ∈ A.T.φ₀ ∧ l < A.T.n from ⟨e,he,hen⟩
    obtain ⟨hm,_,h⟩ := lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr hex)
    have heq : A.T.dLow = e := le_antisymm (hmax _ hm) (h _ he hen)
    have hn : ¬ ∃ l, (A.T.b,l) ∈ A.T.φ₀ ∧ A.T.n ≤ l := by
      rintro ⟨l,hm,hn⟩
      exact (not_lt.mpr (hn.trans (hmax _ hm))) hen
    have he0 : 0 < e := A.T.len_pos _ he
    rw [hl _ A.hnt hn (.inl hex),heq,formalValue,ite_eq_right he0.ne',hval e he]
  · intro hn hnone
    have hu' : ¬ ∃ l, (A.T.b,l) ∈ A.T.φ₀ ∧ A.T.n ≤ l := fun ⟨l,hm,_⟩ => hnone l hm
    have hl' : ¬ (lowerLengths A.T.φ₀ A.T.b A.T.n).Nonempty :=
      fun h => (lowerLengths_nonempty_iff.mp h).elim fun l hm => hnone l hm.1
    rw [hl _ A.hnt hu' (.inr hn)]
    simp [Setting.dLow,lowerNeighbor,hl',formalValue]

end JacquetMark

namespace MarkRule
variable {φ ψ : Multiset (W × ℕ)} {p q : W → ℕ → ℂ} {b : W} {n : ℕ} {x y : ℂ}

omit [DecidableEq W] in
theorem unchanged (A : MarkRule φ p b n x) (B : MarkRule ψ q b n y)
    (hs : ∀ e, (b,e) ∈ ψ ↔ (b,e) ∈ φ) (hv : ∀ e, (b,e) ∈ ψ → q b e = p b e)
    (hodd : ¬ Even n → (∀ l, (b,l) ∉ φ) → x = y) : x = y := by
  by_cases hu : (upperLengths φ b n).Nonempty
  · obtain ⟨hm,hn,hmin⟩ := upperNeighbor_spec hu
    have hm' := (hs _).mpr hm
    rw [A.upper _ hm hn hmin, B.upper _ hm' hn (fun l hl => hmin l ((hs l).mp hl)),hv _ hm']
  have hlt (e : ℕ) (he : (b,e) ∈ φ) : e < n := by
    exact lt_of_not_ge fun h => hu (upperLengths_nonempty_iff.mpr ⟨e,he,h⟩)
  by_cases hl : (lowerLengths φ b n).Nonempty
  · obtain ⟨hm,hn,hmax⟩ := lowerNeighbor_spec hl
    have ht (e) (he : (b,e) ∈ φ) := hmax e he (hlt e he)
    have hm' := (hs _).mpr hm
    rw [A.lower _ hm hn ht,B.lower _ hm' hn (fun l hl => ht l ((hs l).mp hl)),hv _ hm']
  have hnone (e : ℕ) : (b,e) ∉ φ := fun he => hl (lowerLengths_nonempty_iff.mpr ⟨e,he,hlt _ he⟩)
  by_cases hn : Even n
  · rw [A.empty hn hnone, B.empty hn (fun l hl => hnone l ((hs l).mp hl))]
  exact hodd hn hnone

/-- The distinguished label agrees with the GL label. Compare the nearest
blocks on the two sides, using the formal value when the string ends at two. -/
theorem marked {C : StarChain φ p} (A : MarkRule φ p C.ρ n x) (B : MarkRule ψ q C.ρ n y)
    (hn : 0 < n) (hc : C.CaseA) (hpos : ∀ e, (C.ρ,e) ∈ φ → 0 < e)
    (hpar : ∀ e, (C.ρ,e) ∈ φ → e % 2 = C.d % 2)
    (hs : ∀ e, (C.ρ,e) ∈ ψ ↔ ((C.ρ,e) ∈ φ ∧ e ≠ C.t) ∨ 2 < C.d ∧ e = C.d-2)
    (hv : ∀ e, (C.ρ,e) ∈ ψ → q C.ρ e = shifted p C.ρ C.d C.t C.ρ e) :
    x = jacquetSign C.ρ C.ρ n C.d C.t * y := by
  have hd := C.hd
  have dt := C.dt
  have pt := C.parity
  have hmd := C.mem _ le_rfl dt rfl
  have hmt := C.mem _ dt le_rfl pt
  have pn := A.parity _ hmd
  have htop (e) (he : (C.ρ,e) ∈ φ) : e ≤ C.t := by
    exact le_of_not_gt fun h => C.absent e h (hpar e he) he
  have first (hl : C.lower) : p C.ρ C.d = formalValue p C.ρ (C.d-2) :=
    (hc.resolve_left (not_not.mpr hl)).2
  rcases lt_or_ge n C.d with hnd | hdn
  · rw [jacquetSign,ite_eq_right (by omega),one_mul]
    have hU := upperLengths_nonempty_iff.mpr ⟨C.d,hmd,hnd.le⟩
    obtain ⟨hu,hnu,hmin⟩ := upperNeighbor_spec hU
    let u := upperNeighbor φ C.ρ n
    have hud : u ≤ C.d := hmin _ hmd hnd.le
    have pu : u % 2 = C.d % 2 := hpar _ hu
    rw [A.upper _ hu hnu hmin]
    change p C.ρ u = y
    by_cases hl : u < C.d-2
    · have hu' : (C.ρ,u) ∈ ψ := (hs _).mpr (.inl ⟨hu,by omega⟩)
      have hmin' (l) (he : (C.ρ,l) ∈ ψ) (hle : n ≤ l) : u ≤ l := by
        rcases (hs _).mp he with ⟨hm,_⟩ | ⟨_,he⟩
        · exact hmin _ hm hle
        · omega
      rw [B.upper _ hu' hnu hmin',hv _ hu',shifted,ite_eq_right (by omega)]
    · have hg : 2 < C.d := by omega
      have hm : (C.ρ,C.d-2) ∈ ψ := (hs _).mpr (.inr ⟨hg,rfl⟩)
      have hmin' (l) (he : (C.ρ,l) ∈ ψ) (hle : n ≤ l) : C.d-2 ≤ l := by
        rcases (hs _).mp he with ⟨ho,_⟩ | ⟨_,he⟩
        · exact (le_of_not_gt hl).trans (hmin _ ho hle)
        · omega
      rw [B.upper _ hm (by omega) hmin',hv _ hm,shifted, Nat.sub_add_cancel hd,
        ite_eq_left ⟨rfl,le_rfl,dt,rfl⟩]
      rcases show u = C.d ∨ u = C.d-2 by omega with he | he
      · rw [he]
      · have hh : (C.ρ,C.d-2) ∈ φ := he ▸ (show (C.ρ,u) ∈ φ from hu)
        rw [he,first (.inr hh),formalValue,ite_eq_right (by omega)]
  rcases lt_or_ge n C.t with hnt | htn
  · have hm := C.mem n hdn hnt.le pn.symm
    have hm' := (hs _).mpr (.inl ⟨hm,hnt.ne⟩)
    rw [jacquetSign,ite_eq_left ⟨rfl,hdn,hnt,pn.symm⟩,A.upper n hm le_rfl (fun _ _ h => h),
      B.upper n hm' le_rfl (fun _ _ h => h),hv _ hm',shifted,
      ite_eq_left ⟨rfl,by omega,by omega,by omega⟩,
      C.signs (n+2) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
    ring
  have hx : x = p C.ρ C.t := by
    rcases htn.eq_or_lt with he | he
    · exact A.upper _ hmt he.ge (fun _ _ h => he.le.trans h)
    · exact A.lower _ hmt he htop
  rw [hx,jacquetSign,ite_eq_right (by omega),one_mul]
  have htop' (l) (hl : (C.ρ,l) ∈ ψ) : l ≤ C.t-2 := by
    rcases (hs l).mp hl with ⟨ho,he⟩ | ⟨_,he⟩
    · have := htop l ho
      have := hpar l ho
      omega
    · omega
  by_cases he : 2 < C.t
  · have hm : (C.ρ,C.t-2) ∈ ψ := by
      apply (hs _).mpr
      rcases dt.eq_or_lt with heq | hgt
      · exact .inr ⟨by omega,by omega⟩
      · exact .inl ⟨C.mem _ (by omega) (by omega) (by omega),by omega⟩
    rw [B.lower _ hm (by omega) htop',hv _ hm,shifted, Nat.sub_add_cancel he.le,
      ite_eq_left ⟨rfl,dt,le_rfl,pt⟩]
  · have hnone (l) : (C.ρ,l) ∉ ψ := by
      intro hm
      rcases (hs l).mp hm with ⟨ho,hne⟩ | ⟨hg,_⟩
      · have hp := hpar l ho
        have := htop l ho
        have hz := hpos l ho
        omega
      · omega
    rw [B.empty (by rw [Nat.even_iff]; omega) hnone,show C.t = C.d by omega,
      first (.inl (by omega)),formalValue,ite_eq_left (by omega)]

end MarkRule

namespace JacquetMark
variable {σ : S.Rep} (A : JacquetMark.{u,g,r,i,o,w,v,j} S X σ)

omit [DecidableEq W] in
theorem ambient : X.D.ambientValue = S.cotValue (A.T.dual A.summand) X.block X.D.b := by
  rw [A.marked,← A.label,← A.length,A.T.pairing _ _ _ A.T.gl_mem,DerivativeSystem.cotValue,
    A.T.param]

theorem count_other {c : W} (hc : X.block ≠ c) (e : ℕ) :
    (S.param (A.T.dual A.summand)).count (c,e) = X.φ₀.count (c,e) := by
  rw [A.T.param,A.blocks,A.label,count_add]
  simp [hc.symm]

omit [DecidableEq W] in
theorem cot_other {c : W} (hc : X.block ≠ c) (e : ℕ) (hm : (c,e) ∈ X.φ₀) :
    S.cotValue (A.T.dual A.summand) c e = S.cotValue σ c e := by
  have h := A.T.restrict A.summand c e (by rwa [A.blocks])
  have hp := A.T.param₀
  rw [A.atBase] at h hp
  rw [DerivativeSystem.cotValue,DerivativeSystem.cotValue,h,A.T.param,hp,A.label]
  simp [correction,baseCount,hc.symm]

end JacquetMark

namespace JacquetDataA
variable (H : JacquetDataA.{u,g,r,i,o,w,v,j} X Y C)

include H in
theorem sign (ha : JacquetAscentStatement.{w,v}) (hc : C.CaseA)
    (hp : Y.φ₀ = residualA X.φ₀ C.ρ C.d C.t C.m)
    (hv : ∀ c e, (c,e) ∈ Y.φ₀ → Y.p₀ c e = shifted X.p₀ C.ρ C.d C.t c e) :
    X.D.ambientValue = jacquetSign X.block C.ρ X.D.b C.d C.t * Y.D.ambientValue := by
  rcases H.marks with ⟨hx,hy,hn⟩ | ⟨A,B,hab⟩
  · have hu : jacquetSign X.block C.ρ X.D.b C.d C.t = 1 := by
      exact ite_eq_right (fun ⟨he,_,_,hpar⟩ => hn he hpar)
    simp [hu,StarData.ambientValue,StarMember.value,hx,hy]
  have hA := A.rule H.criterion H.param H.values
  have hB := B.rule H.criterion H.param' H.values'
  rw [H.label,H.length] at hB
  have dt := C.dt
  have hm : 0 < C.m := count_pos.mpr (C.mem _ le_rfl dt rfl)
  have hs (b : W) (e : ℕ) : (b,e) ∈ Y.φ₀ ↔
      ((b,e) ∈ X.φ₀ ∧ (b,e) ≠ (C.ρ,C.t)) ∨ 2 < C.d ∧ (b,e) = (C.ρ,C.d-2) := by
    rw [hp,mem_residualA (m := C.m) rfl hm (fun hn => C.single _ (by omega) le_rfl C.parity)]
  by_cases he : X.block = C.ρ
  · rw [he] at hA hB ⊢
    refine MarkRule.marked (C := C) hA hB X.D.factors.b.property hc (fun _ h => H.lengths _ h)
      H.parity (fun e => ?_) (hv C.ρ)
    simpa only [ne_eq, Prod.mk.injEq, true_and] using hs C.ρ e
  · rw [jacquetSign,ite_eq_right (fun h => he h.1),one_mul]
    apply MarkRule.unchanged hA hB
    · intro e
      simp [hs,he]
    · intro e hm
      rw [hv _ _ hm,shifted,ite_eq_right (fun h => he h.1)]
    · intro hn hnone
      obtain ⟨τ,ht,_,htv⟩ := H.run ha hc (A.T.dual A.summand) (A.count_other he)
        (fun e h => (H.values _ _ h).trans (A.cot_other he e h).symm)
      have ht' := hab hn hnone τ ht
      subst τ
      have hm' : (X.block,X.D.b) ∈ H.S.param (B.T.dual B.summand) := by
        apply (B.T.mem_param B.summand).mpr
        exact .inr (by rw [B.label,B.length,H.label,H.length])
      rw [A.ambient,B.ambient,H.label,H.length,htv _ _ hm',shifted,ite_eq_right (fun h => he h.1)]

end JacquetDataA
end Langlands.Endoscopy.CoTempered
