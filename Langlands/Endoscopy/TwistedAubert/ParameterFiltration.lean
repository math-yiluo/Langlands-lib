import Langlands.Endoscopy.TwistedAubert.FactorComparison

/-! # The filtration on specialization of two inverse meromorphic maps -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
universe u v w z

/-- Specialization of a family at a parameter. Multiplication by the parameter
is injective, and its image consists of the sections specializing to zero. -/
structure Specialization (V : Type v) [AddCommGroup V] [Module ℂ V] where
  sections : Type w
  [add : AddCommGroup sections]
  [module : Module ℂ sections]
  t : Module.End ℂ sections
  injective : Function.Injective t
  eval : sections →ₗ[ℂ] V
  onto : Function.Surjective eval
  zero : ∀ x, eval x = 0 ↔ ∃ y, x = t y

attribute [instance] Specialization.add Specialization.module

namespace Specialization
variable {V W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Specialization.{v,w} V) (B : Specialization.{v,z} W)

@[simp] theorem eval_t (x : A.sections) : A.eval (A.t x) = 0 :=
  (A.zero _).mpr ⟨x,rfl⟩

theorem injective_pow (i : ℕ) : Function.Injective (A.t ^ i : Module.End ℂ A.sections) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => rw [pow_succ]; exact ih.comp A.injective

/-- Maps in both directions after clearing the poles. Their two composites
are multiplication by the same power of the parameter. -/
structure Comparison (d : ℕ) where
  f : A.sections →ₗ[ℂ] B.sections
  g : B.sections →ₗ[ℂ] A.sections
  ft : ∀ x, f (A.t x) = B.t (f x)
  gt : ∀ y, g (B.t y) = A.t (g y)
  gf : ∀ x, g (f x) = (A.t ^ d) x
  fg : ∀ y, f (g y) = (B.t ^ d) y

namespace Comparison
variable {A B} {d : ℕ} (L : A.Comparison B d)

def symm : B.Comparison A d := ⟨L.g,L.f,L.gt,L.ft,L.fg,L.gf⟩

@[simp] theorem symm_symm : L.symm.symm = L := rfl

private theorem commutes_pow {X : Type*} [AddCommGroup X] [Module ℂ X]
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {a : Module.End ℂ X} {b : Module.End ℂ Y}
    {f : X →ₗ[ℂ] Y} (h : ∀ x, f (a x) = b (f x)) (i : ℕ) (x : X) :
    f ((a ^ i) x) = (b ^ i) (f x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

/-- The relation between the leading coefficients works in either direction. -/
theorem reverse {i j : ℕ} (h : i + j = d) {x : A.sections} {y : B.sections}
    (he : L.f x = (B.t ^ i) y) : L.g y = (A.t ^ j) x := by
  apply A.injective_pow i
  rw [← commutes_pow L.gt, ← he, L.gf, ← Module.End.mul_apply, ← pow_add,h]

/-- Specializations of sections whose image vanishes to order at least `i`. -/
def depth (i : ℕ) : Submodule ℂ V where
  carrier := {v | ∃ x y, A.eval x = v ∧ L.f x = (B.t ^ i) y}
  zero_mem' := ⟨0,0,map_zero _, by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x,y,rfl,h⟩ ⟨a,b,rfl,k⟩
    exact ⟨x+a,y+b,map_add _ _ _, by rw [map_add,map_add,h,k]⟩
  smul_mem' := by
    rintro c _ ⟨x,y,rfl,h⟩
    exact ⟨c • x,c • y,map_smul _ _ _, by rw [map_smul,map_smul,h]⟩

theorem antitone : Antitone L.depth := by
  intro i j hij v hv
  obtain ⟨x,y,rfl,he⟩ := hv
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  exact ⟨x,(B.t ^ k) y,rfl,by rw [he,pow_add,Module.End.mul_apply]⟩

@[simp] theorem depth_zero : L.depth 0 = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := A.onto v
  exact ⟨x,L.f x,rfl,rfl⟩

@[simp] theorem depth_last : L.depth (d+1) = ⊥ := by
  apply bot_unique
  intro v hv
  obtain ⟨x,y,rfl,he⟩ := hv
  rw [pow_succ,Module.End.mul_apply] at he
  have hk := L.reverse (j := 0) (Nat.add_zero d) he
  change L.g (B.t y) = x at hk
  rw [← hk,L.gt,A.eval_t]
  exact Submodule.zero_mem _

/-- Simultaneous descent by one extra order, using divisibility by the parameter. -/
theorem deeper {i j : ℕ} (h : i + j = d) {x : A.sections} {y : B.sections}
    (he : L.f x = (B.t ^ i) y) (hx : A.eval x ∈ L.depth (i+1)) :
    B.eval y ∈ L.symm.depth (j+1) := by
  obtain ⟨x',y',h₁,h₂⟩ := hx
  rw [pow_succ,Module.End.mul_apply] at h₂
  obtain ⟨z,hz⟩ := (A.zero (x - x')).mp (by rw [map_sub,h₁,sub_self])
  refine ⟨y - B.t y',z,by rw [map_sub,B.eval_t,sub_zero],?_⟩
  change L.g (y - B.t y') = _
  rw [map_sub,L.reverse h he,L.reverse h h₂,← map_sub,hz,pow_succ,Module.End.mul_apply]

/-- The pairs of leading coefficients at order `i`. -/
def coefficients (i : ℕ) : Submodule ℂ (V × W) where
  carrier := {p | ∃ x y, A.eval x = p.1 ∧ B.eval y = p.2 ∧ L.f x = (B.t ^ i) y}
  zero_mem' := ⟨0,0,map_zero _,map_zero _,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro p q ⟨x,y,hx,hy,he⟩ ⟨a,b,ha,hb,hf⟩
    refine ⟨x+a,y+b,?_,?_,?_⟩
    · rw [map_add,hx,ha]; rfl
    · rw [map_add,hy,hb]; rfl
    · rw [map_add,map_add,he,hf]
  smul_mem' := by
    rintro c p ⟨x,y,hx,hy,he⟩
    refine ⟨c • x,c • y,?_,?_,?_⟩
    · rw [map_smul,hx]; rfl
    · rw [map_smul,hy]; rfl
    · rw [map_smul,map_smul,he]

theorem first (i : ℕ) (v : V) : v ∈ L.depth i ↔ ∃ w, (v,w) ∈ L.coefficients i := by
  constructor
  · rintro ⟨x,y,h,he⟩
    exact ⟨_,x,y,h,rfl,he⟩
  · rintro ⟨w,x,y,h,_,he⟩
    exact ⟨x,y,h,he⟩

theorem second {i j : ℕ} (h : i + j = d) (w : W) :
    w ∈ L.symm.depth j ↔ ∃ v, (v,w) ∈ L.coefficients i := by
  constructor
  · rintro ⟨y,x,hw,he⟩
    exact ⟨_,x,y,rfl,hw,L.symm.reverse ((Nat.add_comm j i).trans h) he⟩
  · rintro ⟨v,x,y,_,hw,he⟩
    exact ⟨y,x,hw,L.reverse h he⟩

theorem lower {i j : ℕ} (h : i + j = d) {v : V} {w : W} (hvw : (v,w) ∈ L.coefficients i) :
    v ∈ L.depth (i+1) ↔ w ∈ L.symm.depth (j+1) := by
  obtain ⟨x,y,hx,hy,he⟩ := hvw
  change A.eval x = v at hx
  change B.eval y = w at hy
  rw [← hx,← hy]
  exact ⟨L.deeper h he,L.symm.deeper ((Nat.add_comm j i).trans h) (L.reverse h he)⟩

/-- An operator on each fiber lifts to a pair commuting with the parameter
and intertwined by the map of families. -/
def Lifts (r : Module.End ℂ V) (s : Module.End ℂ W) : Prop :=
  ∃ (a : Module.End ℂ A.sections) (b : Module.End ℂ B.sections),
    (∀ x, A.eval (a x) = r (A.eval x)) ∧ (∀ y, B.eval (b y) = s (B.eval y)) ∧
    (∀ x, a (A.t x) = A.t (a x)) ∧ (∀ y, b (B.t y) = B.t (b y)) ∧
    ∀ x, L.f (a x) = b (L.f x)

namespace Lifts
variable {L} {r : Module.End ℂ V} {s : Module.End ℂ W} (h : L.Lifts r s)
include h

theorem symm : L.symm.Lifts s r := by
  obtain ⟨a,b,ha,hb,hat,hbt,hf⟩ := h
  refine ⟨b,a,hb,ha,hbt,hat,fun y => ?_⟩
  change L.g (b y) = a (L.g y)
  apply A.injective_pow d
  rw [← L.gf, ← L.gf, L.fg, hf, L.fg, commutes_pow hbt]

theorem preserves (i : ℕ) {v : V} {w : W} (hw : (v,w) ∈ L.coefficients i) :
    (r v,s w) ∈ L.coefficients i := by
  obtain ⟨a,b,ha,hb,_,hbt,hf⟩ := h
  obtain ⟨x,y,hx,hy,he⟩ := hw
  change A.eval x = v at hx
  change B.eval y = w at hy
  refine ⟨a x,b y,?_,?_,?_⟩
  · rw [ha,hx]
  · rw [hb,hy]
  · rw [hf,he,commutes_pow hbt]

theorem depth (i : ℕ) (v : V) (hv : v ∈ L.depth i) : r v ∈ L.depth i := by
  obtain ⟨w,hw⟩ := (L.first i v).mp hv
  exact (L.first i _).mpr ⟨_,h.preserves i hw⟩

end Lifts
end Comparison

namespace Comparison
variable {G : Type u} [Group G] {R S : Rep.{v} ℂ G}
    {T : Module.End ℂ R} {U : Module.End ℂ S}
    {M : Specialization.{v,w} R} {N : Specialization.{v,z} S}
    {d : ℕ} (C : M.Comparison N d) (hg : ∀ g, C.Lifts (R.ρ g) (S.ρ g)) (ht : C.Lifts T U)

/-- The increasing chain runs from order `d+1` down to order zero. -/
def step (i : Fin (d+2)) : Subrepresentation R.ρ :=
  ⟨C.depth (d+1-i.val),fun g x hx => (hg g).depth _ x hx⟩

def series : StableSeries R T where
  length := d+1
  series := ObjectRepFiltration.ofSubrepresentations (C.step hg)
    (fun _ _ hij => C.antitone (Nat.sub_le_sub_left hij _))
    (by
      apply bot_unique
      intro v hv
      change v ∈ C.depth (d+1-0) at hv
      change v ∈ (⊥ : Submodule ℂ R)
      simpa using hv)
    (by
      apply top_unique
      intro v _
      change v ∈ C.depth (d+1-(d+1))
      simp)
  stable := fun _ x hx => ht.depth _ x hx

theorem upper (i : Fin (d+1)) (x : R) :
    x ∈ (C.series hg ht).series.subrepresentation i.succ ↔ x ∈ C.depth i.rev.val := by
  change x ∈ C.depth (d+1-(i.val+1)) ↔ _
  rw [show d+1-(i.val+1) = i.rev.val by rw [Fin.val_rev]]

theorem bottom (i : Fin (d+1)) (x : R) :
    x ∈ (C.series hg ht).series.subrepresentation i.castSucc ↔ x ∈ C.depth (i.rev.val+1) := by
  change x ∈ C.depth (d+1-i.val) ↔ _
  rw [show d+1-i.val = i.rev.val+1 by rw [Fin.val_rev]; omega]

def relation (i : Fin (d+1)) :
    (C.series hg ht).GradeRelation (C.symm.series (fun g => (hg g).symm) ht.symm) i i.rev where
  graph := C.coefficients i.rev.val
  left x := (C.upper hg ht i x).trans (C.first _ _)
  right y := by
    refine (C.symm.upper (fun g => (hg g).symm) ht.symm i.rev y).trans ?_
    rw [Fin.rev_rev]
    exact C.second (by rw [Fin.val_rev]; omega) y
  lower x y h := by
    refine (C.bottom hg ht i x).trans (Iff.trans ?_
      (C.symm.bottom (fun g => (hg g).symm) ht.symm i.rev y).symm)
    rw [Fin.rev_rev]
    exact C.lower (by rw [Fin.val_rev]; omega) h
  action g _ _ h := (hg g).preserves _ h
  stable _ _ h := ht.preserves _ h

include C hg ht in
theorem common : CommonFactors R T S U :=
  StableSeries.common_of_relations (C.series hg ht)
    (C.symm.series (fun g => (hg g).symm) ht.symm) Fin.revPerm (C.relation hg ht)

end Comparison
end Specialization
end Langlands.Endoscopy.TwistedAubert
