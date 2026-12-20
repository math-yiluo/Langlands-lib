import Langlands.Endoscopy.Real.ProductRealRows
import Langlands.Endoscopy.Real.ProductCMFinite

/-! # Simultaneous local data from a family of CM characters -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality Global.CMHalfWeight Global.InfinityType
  Parameter Parameter.GlobalGL Weil.Archimedean
open NumberField (IsTotallyReal)

universe u w
variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
  {s : Shape} {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
  {T : CentralTests s K} {n : ℕ}

local instance {E : Type u} [Field E] [NumberField E] (q : FinitePlace E) :
    NeZero (2 : FiniteCompletion E q) := by
  constructor
  simpa only [map_ofNat] using (map_ne_zero (algebraMap E (FiniteCompletion E q))).mpr
    (two_ne_zero : (2 : E) ≠ 0)

/-- A single set of inducing characters, with the finite sign corrections
and all the local pairs made from these very characters. -/
structure Preparation (F : Family K (Negative s)) (P : Problem D) (u₀ : InfinitePlace K)
    (T : CentralTests s K) (n : ℕ) where
  signs : ∀ i : Orthogonal s, T.Signs i.2
  χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E
  realized : ∀ i, let L := F.planes.ext i
    Realized (exponents P u₀ (places K L.E) n i.1) L.radical.axis (χ i)
  base : ∀ i, ∀ x : Ideles K, (χ i).onIdeles (ideleInclusion x) = 1
  correction : ∀ i, let L := F.planes.ext i
    ∀ y, (χ i).finiteComponent L.radical.axis.w y =
      T.correction i.2 L.radical.norm (L.radical.axis.plane.ratio y)
  restriction : ∀ i, let L := F.planes.ext i
    ∀ z, T.correction i.2 L.radical.norm (T.localization i.2 L.radical.axis.plane (signs i) z) =
      T.finitePart i.1 z
  pair : ∀ v : FinitePlace K, ∀ i, (F.planes.ext i).LocalPair v (χ i)

theorem Family.prepare (F : Family K (Negative s)) (h : Balanced P u₀ T n)
    (hs : ∀ i : Orthogonal s, T.Signs i.2) : Nonempty (Preparation F P u₀ T n) := by
  obtain ⟨χ, hχ⟩ := F.planes.globalize h hs
  obtain ⟨p⟩ := F.planes.localPairs (χ := χ)
    (m := fun i => exponents P u₀ (places K (F.planes.ext i).E) n i.1)
    (fun i => (hχ i).1) (fun i => (hχ i).2.1)
  exact ⟨⟨hs, χ, fun i => (hχ i).1, fun i => (hχ i).2.1, fun i => (hχ i).2.2.1,
    fun i => (hχ i).2.2.2, p⟩⟩

/-- The choice of fields, including avoidance of a finite set, precedes
both the choice of central characters and the choice of scale. -/
theorem exists_family (s : Shape) (S : Finset (FinitePlace K)) :
    ∃ F : Family K (Negative s), Disjoint S F.exceptional ∧
      (∀ i v, v ∈ S → (F.ext i).Split v) ∧
      ∀ {D : RealData.{w} s} (P : Problem D) (u₀ : InfinitePlace K) (T : CentralTests s K)
        (n : ℕ), Balanced P u₀ T n → (∀ i : Orthogonal s, T.Signs i.2) →
          Nonempty (Preparation F P u₀ T n) := by
  obtain ⟨F, hf⟩ := Family.exists_split (Negative s) S
  refine ⟨F, Finset.disjoint_left.mpr ?_, hf, fun _ _ _ _ => F.prepare⟩
  intro v hv h
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  exact (F.ext i).notMem_of_split (hf i v hv) hi

/-- Use the induced plane at an orthogonal index and the canonical real
row at every other index. -/
def realBlock (c : Kind) (k : ℕ) : (c = .orthogonal → RealLabels 2) → RealLabels c.rank :=
  match c with
  | .orthogonal => fun f => f rfl
  | .line ε => fun _ => realRow (.line ε) k
  | .symplectic => fun _ => realRow .symplectic k

private theorem realBlock_eq (c : Kind) (k : ℕ) (f : c = .orthogonal → RealLabels 2)
    (h : ∀ e, realRow .orthogonal k = f e) : realBlock c k f = realRow c k := by
  cases c with
  | orthogonal => exact (h rfl).symm
  | line | symplectic => rfl

namespace Preparation

variable {F : Family K (Negative s)} (A : Preparation F P u₀ T n)

theorem regular (i : Orthogonal s) : ¬ ∀ x, A.χ i (ideleClassComplexConj x) = A.χ i x :=
  Realized.regular P u₀ (places K (F.planes.ext i).E) n i (A.realized i)

def real (v : InfinitePlace K) : Rows s RealLabels := fun i =>
  realBlock (s.kind i) (if v = u₀ then P.initial i else P.scaled n i) fun h =>
    let j : Orthogonal s := ⟨i, h⟩
    let w := (places K (F.planes.ext j).E).symm v
    lClassOf (RealPlane.parameter (complexComponent w (A.χ j)))

theorem real_eq (v : InfinitePlace K) :
    A.real v = realRows s (if v = u₀ then P.initial else P.scaled n) := by
  funext i
  unfold real realRows
  rw [ite_apply]
  apply realBlock_eq
  intro h
  let j : Orthogonal s := ⟨i, h⟩
  let e := places K (F.planes.ext j).E
  have he := Realized.realRow_eq (P := P) (u₀ := u₀) (n := n) (e := e) j (A.realized j)
    (e.symm v)
  rw [e.apply_symm_apply] at he
  exact he

/-- Only the symplectic Satake values remain as inputs to the finite rows. -/
def finite (v : FinitePlace K) (e : RecAt v) (a : Symplectic s → ℂˣ) :
    Rows s (LocalLabel .nonarchimedean (WeilAt v)) := F.finiteRows (A.pair v) a e

theorem finite_eq (v : FinitePlace K) (e : RecAt v) {a b : Symplectic s → ℂˣ}
    (hb : ∀ i, b i = a i ∨ b i = (a i)⁻¹) (B : Preparation F P u₀ T n) (he : A.χ = B.χ) :
    A.finite v e a = B.finite v e b := by
  unfold finite
  generalize A.pair v = p
  generalize B.pair v = q
  revert p q
  generalize A.χ = χ at he ⊢
  subst χ
  exact fun p q => F.finiteRows_eq p a e q hb

end Preparation
end Langlands.Endoscopy.Real.ProductGlobalization.CM
