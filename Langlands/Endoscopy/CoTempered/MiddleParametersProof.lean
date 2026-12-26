import Langlands.Endoscopy.CoTempered.MiddleParameters
import Langlands.Endoscopy.Parameter.HyperbolicPairProof

/-! # Adjoining the retained GL blocks to the residual parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates
universe u v w i g r o

namespace MiddleParameters
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

private theorem recover {α β : Type*} (f : α → β → ℂ) (hf : LinearIndependent ℂ f)
    {s t : Multiset α} (h : ∀ z, (s.map (fun b => f b z)).sum = (t.map (fun b => f b z)).sum) :
    s = t := by
  classical
  let m := fun l : Multiset α => (l.map fun a => Finsupp.single a (1 : ℂ)).sum
  have eval (l : Multiset α) (z : β) : Finsupp.linearCombination ℂ f (m l) z =
      (l.map fun b => f b z).sum := by
    induction l using Multiset.induction_on with
    | empty => simp [m]
    | cons a l ih => simp [m] at ih ⊢; exact ih
  have eq : m s = m t := hf (funext fun z => (eval s z).trans ((h z).trans (eval t z).symm))
  have count (l : Multiset α) (a : α) : m l a = (l.count a : ℂ) := by
    induction l using Multiset.induction_on with
    | empty => simp [m]
    | cons b l ih =>
      simp only [m, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply,
        Multiset.count_cons, Nat.cast_add] at ih ⊢
      rw [ih, add_comm]
      by_cases e : a = b <;> simp [e]
  exact Multiset.ext.mpr fun a => Nat.cast_injective (R := ℂ) ((count s a).symm.trans
    ((congrArg (fun x : α →₀ ℂ => x a) eq).trans (count t a)))

private theorem traceAt (x : Key K) (h : B.Presents x)
    (ρ : ARep nonarchimedean x.G.Weil x.G.degree) (eq : aClassOf ρ = x.ψ.val) (z) :
    Matrix.trace (ρ.val z).val = ((B.P x).blocks.map fun b =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val).sum := by
  obtain ⟨τ, ht, tr⟩ := h.1
  obtain ⟨a, ha⟩ : ∃ a : ComplexGL x.G.degree, ∀ z, a * ρ.val z = τ.val z * a :=
    Quotient.exact (eq.trans ht.symm)
  have hz : τ.val z = a * ρ.val z * a⁻¹ := by rw [ha, mul_inv_cancel_right]
  rw [← tr, hz, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc]
  simp

private theorem raiseRep (pair : HyperbolicPairStatement.{u}) (G : Index (Quadratic W))
    {d : ℕ} (ρ : ARep nonarchimedean G.Weil G.degree) (σ : ARep nonarchimedean G.Weil d)
    (fit : G.Fits ρ.val) (dual : IsConjugateSelfDual (familyConj G) σ.val) :
    ∃ τ : ARep nonarchimedean (enlarge G d).Weil (enlarge G d).degree,
      (enlarge G d).Fits τ.val ∧ ∀ z, Matrix.trace (τ.val (enlargeSource G d z)).val =
        Matrix.trace (ρ.val z).val + (Matrix.trace (σ.val z).val + Matrix.trace (σ.val z).val) := by
  cases G with
  | oddSO n =>
    obtain ⟨τ, p, t, det⟩ := pair (N := 2*(n+d)) (by simp only [Index.degree]; omega)
      (.untwisted _) ρ σ (-1) (.inr rfl) (fun _ => fit.1) dual
    exact ⟨τ, ⟨p, (det rfl).trans fit.2⟩, t⟩
  | sp n =>
    obtain ⟨τ, p, t, det⟩ := pair (N := 2*(n+d)+1) (by simp only [Index.degree]; omega)
      (.untwisted _) ρ σ 1 (.inl rfl) (fun _ => fit.1) dual
    exact ⟨τ, ⟨p, (det rfl).trans fit.2⟩, t⟩
  | evenO n η hn =>
    obtain ⟨τ, p, t, det⟩ := pair (N := 2*(n+d)) (by simp only [Index.degree]; omega)
      (.untwisted _) ρ σ 1 (.inl rfl) (fun _ => fit.1) dual
    exact ⟨τ, ⟨p, (det rfl).trans fit.2⟩, t⟩
  | unitary E n =>
    have h : n ≠ 0 → HasParity (quadraticAction E) ρ.val ((-1 : ℂ) ^ (n+(d+d)-1)) := by
      intro hn
      rw [show n+(d+d)-1 = (n-1) + 2*d by omega, pow_add, pow_mul]
      simp only [neg_sq, one_pow, mul_one]
      exact fit
    obtain ⟨τ, p, t, _⟩ := pair rfl (quadraticAction E) ρ σ _ (neg_one_pow_eq_or _ _) h dual
    exact ⟨τ, p, t⟩

set_option maxHeartbeats 600000 in
/-- Given the hyperbolic pair construction, every key admits a key of the
group enlarged by the dimension of a conjugate self-dual block `b` whose
block multiset adds two copies of `b`. -/
theorem step (pair : HyperbolicPairStatement.{u}) (pres : ∀ z, B.Presents z)
    (C : CatalogConditions B) (x : Key K) (b : B.C.Block) (hb : B.C.dualConj b = b) :
    ∃ y : Key K, y.G = enlarge x.G (B.C.dim b) ∧
      (B.P y).blocks = (B.P x).blocks + {b} + {b} := by
  obtain ⟨ρ, hρ, fit⟩ := x.ψ.property
  let d := B.C.dim b
  let e := (enlarge_field x.G d).trans x.field_eq
  obtain ⟨τ, ht, tr⟩ := raiseRep pair x.G ρ (B.block x.G x.field_eq b) fit
    (C.dual x.G x.field_eq b hb)
  let y : Key K := ⟨enlarge x.G d, e, aClassOf τ, τ, rfl, ht⟩
  refine ⟨y, rfl, ?_⟩
  apply recover _ (C.independent x.G x.field_eq)
  intro z
  have ty := traceAt y (pres y) τ rfl (enlargeSource x.G d z)
  change Matrix.trace (τ.val (enlargeSource x.G d z)).val = ((B.P y).blocks.map fun a =>
    Matrix.trace ((B.block (enlarge x.G d) e a).val (enlargeSource x.G d z)).val).sum at ty
  have eq : (fun a => Matrix.trace ((B.block (enlarge x.G d) e a).val
      (enlargeSource x.G d z)).val) =
      (fun a => Matrix.trace ((B.block x.G x.field_eq a).val z).val) :=
    funext fun a => C.stable x.G x.field_eq d a z
  rw [eq, tr z, traceAt x (pres x) ρ hρ] at ty
  rw [← ty]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    add_assoc]

private theorem compose {G H J : Index (Quadratic W)} (h : G.SameFamily H)
    (k : H.SameFamily J) : G.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem reverse {G H : Index (Quadratic W)} (h : G.SameFamily H) : H.SameFamily G := by
  cases G <;> cases H <;> simp_all [Index.SameFamily]

private theorem repeatPairs (pair : HyperbolicPairStatement.{u}) (pres : ∀ z, B.Presents z)
    (C : CatalogConditions B) (x : Key K) (s : Multiset B.C.Block)
    (hs : ∀ b ∈ s, B.C.dualConj b = b) :
    ∃ y : Key K, x.G.SameFamily y.G ∧ x.G.degree % 2 = y.G.degree % 2 ∧
      (B.P y).blocks = (B.P x).blocks + s + s := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨x, by cases x.G <;> simp [Index.SameFamily], rfl, by simp⟩
  | cons b s ih =>
    obtain ⟨z, hz, par, blocks⟩ := ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    obtain ⟨y, hy, top⟩ := step pair pres C z b (hs b (Multiset.mem_cons_self _ _))
    refine ⟨y, compose hz ?_, par.trans ?_, ?_⟩
    · rw [hy]
      cases z.G <;> simp [enlarge, Index.SameFamily]
    · rw [hy]
      cases z.G <;> simp only [enlarge, Index.degree] <;> omega
    · rw [top, blocks, ← Multiset.singleton_add]
      ac_rfl

end MiddleParameters
open MiddleParameters

/-- The intermediate keys follow from the hyperbolic pair construction. -/
theorem middleParametersOf (pair : HyperbolicPairStatement.{u}) :
    MiddleParametersStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B pres C G x _ p t h keep
  have sd : ∀ b ∈ Finset.univ.val.map keep, B.C.dualConj b = b := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
    exact p.selfDual _
  obtain ⟨y, same, par, blocks⟩ := repeatPairs pair pres C p.residual _ sd
  have top := compose p.same same
  have bal := p.balance
  exact ⟨y, top, C.good _ _ same par, C.good _ _ (reverse top) (by omega), blocks⟩

/-- Every last-block cut of a presented packet table has an intermediate key. -/
theorem middleParameters : MiddleParametersStatement.{u,v,w,i,g,r,o} :=
  middleParametersOf hyperbolicPair

end Langlands.Endoscopy.CoTempered
