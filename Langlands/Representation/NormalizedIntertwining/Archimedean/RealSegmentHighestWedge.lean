import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentHighestCoefficient
import Langlands.Representation.Archimedean.ExteriorPowerDerivation
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Highest weight lifts through exterior powers of the defining module -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean TensorProduct

abbrev Wedge (n r : ℕ) := ⋀[ℂ]^r (Fin n → ℂ)

def unit (n : ℕ) (a b : Fin n) : Module.End ℂ (Fin n → ℂ) :=
  (LinearMap.proj b).smulRight (Pi.single a 1)

def wedgeAction (n r : ℕ) (a b : Fin n) : Module.End ℂ (Wedge n r) :=
  exteriorPowerDerivation r (unit n a b)

def wedgeInsert (n r : ℕ) (i : Fin n) : Wedge n r →ₗ[ℂ] Wedge n (r+1) :=
  exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.ιMulti ℂ (r+1)).curryLeft (Pi.single i 1))

variable {n r : ℕ}

theorem unit_single (a b i : Fin n) : unit n a b (Pi.single i 1) =
    if b = i then Pi.single a 1 else 0 := by
  by_cases h : b = i <;> simp [unit,h]

theorem unit_mul (a b i j : Fin n) : unit n a b * unit n i j =
    if b = i then unit n a j else 0 := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply, show unit n i j v = v j • Pi.single i 1 from rfl,
    map_smul,unit_single]
  split <;> simp [unit]

theorem wedge_matrixAction (n r : ℕ) : MatrixAction (wedgeAction n r) := by
  intro a b i j x
  have h := DFunLike.congr_fun (exteriorPowerDerivation_commutator r (unit n a b) (unit n i j)) x
  rw [unit_mul,unit_mul, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    Module.End.mul_apply,Module.End.mul_apply] at h
  simp only [eq_comm (a := j) (b := a)] at h
  unfold wedgeAction
  split_ifs at h ⊢ <;> (try simp only [map_zero,LinearMap.zero_apply] at h) <;>
    rw [sub_eq_iff_eq_add.mp h.symm] <;> abel

theorem wedgeInsert_apply (i : Fin n) (v : Fin r → Fin n → ℂ) :
    wedgeInsert n r i (exteriorPower.ιMulti ℂ r v) =
      exteriorPower.ιMulti ℂ (r+1) (Fin.cons (Pi.single i 1) v) := by
  rw [wedgeInsert,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem wedge_insertion (n r : ℕ) :
    Insertion (wedgeAction n r) (wedgeAction n (r+1)) (wedgeInsert n r) := by
  intro a b i x
  suffices (wedgeAction n (r+1) a b).comp (wedgeInsert n r i) =
      (wedgeInsert n r i).comp (wedgeAction n r a b) +
        (if b = i then wedgeInsert n r a else 0) by
    by_cases h : b = i <;> simpa only [h, ↓reduceIte, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.zero_apply] using DFunLike.congr_fun this x
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.add_apply,LinearMap.comp_apply,
    wedgeInsert_apply,wedgeAction,exteriorPowerDerivation_apply_ιMulti,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,← Fin.cons_update,unit_single,map_sum]
  rw [add_comm (exteriorPower.ιMulti ℂ (r+1) _)]
  split_ifs
  · rw [wedgeInsert_apply]
  · rw [LinearMap.zero_apply,AlternatingMap.map_coord_zero _ 0 (by simp)]

def monomial (f : Fin r → Fin n) : Wedge n r :=
  exteriorPower.ιMulti ℂ r (fun i => Pi.single (f i) 1)

theorem monomial_ne_zero {f : Fin r → Fin n} (hf : Function.Injective f) : monomial f ≠ 0 := by
  have h := (exteriorPower.ιMulti_family_linearIndependent_field r
    ((Pi.basisFun ℂ (Fin n)).linearIndependent.comp f hf)).ne_zero
      (Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin r)).toOrderEmbedding))
  rw [exteriorPower.ιMulti_family,Equiv.symm_apply_apply] at h
  simpa only [monomial, Function.comp_def, OrderIso.coe_toOrderEmbedding, OrderIso.refl_apply,Pi.basisFun_apply] using h

theorem wedgeInsert_tail (f : Fin (r+1) → Fin n) :
    wedgeInsert n r (f 0) (monomial (fun j => f j.succ)) = monomial f := by
  rw [monomial,wedgeInsert_apply,monomial]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem wedgeInsert_repeat (f : Fin r → Fin n) (j : Fin r) :
    wedgeInsert n r (f j) (monomial f) = 0 := by
  rw [monomial,wedgeInsert_apply]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm

theorem wedgeAction_absent (f : Fin r → Fin n) (l i : Fin n) (hi : ¬ ∃ j, f j = i) :
    wedgeAction n r l i (monomial f) = 0 := by
  rw [wedgeAction,monomial,exteriorPowerDerivation_apply_ιMulti]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [unit_single,ite_eq_right (show i ≠ f j from fun h => hi ⟨j,h.symm⟩),
    AlternatingMap.map_update_zero]

/-- Raise each of the selected weight coordinates by one. -/
def marked (μ : Fin n → ℂ) (f : Fin r → Fin n) (a : Fin n) : ℂ :=
  μ a + if ∃ j, f j = a then 1 else 0

/-- The two denominators controlling the existence and survival of a lift at each step. -/
def Admissible (μ : Fin n → ℂ) (f : Fin r → Fin n) : Prop :=
  ∀ j, ∀ i < f j, let d := gap μ (f j) i + if ∃ l, f l = i then 1 else 0
                 d ≠ 0 ∧ d + 1 ≠ 0

variable {μ : Fin n → ℂ} {f : Fin (r+1) → Fin n}

private theorem mem_tail {i : Fin n} (hi : i ≠ f 0) :
    (∃ j, f j = i) ↔ ∃ j : Fin r, f j.succ = i := by
  constructor
  · rintro ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact False.elim (hi hj.symm)
    | succ j => exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j.succ,hj⟩

private theorem marked_head (hf : StrictAnti f) :
    marked μ (fun j : Fin r => f j.succ) (f 0) = μ (f 0) := by
  have h : ¬ ∃ j : Fin r, f j.succ = f 0 := by
    rintro ⟨j,hj⟩
    exact Fin.succ_ne_zero j (hf.injective hj)
  simp [marked,h]

private theorem marked_tail (hf : StrictAnti f) :
    marked μ f = fun a => marked μ (fun j : Fin r => f j.succ) a + if a = f 0 then 1 else 0 := by
  funext a
  by_cases ha : a = f 0
  · subst a
    rw [marked_head hf,marked,ite_eq_left (show ∃ j, f j = f 0 from ⟨0,rfl⟩),ite_eq_left rfl]
  · simp [marked,mem_tail ha,ha]

private theorem Admissible.tail (hd : Admissible μ f) (hf : StrictAnti f) :
    Admissible μ (fun j : Fin r => f j.succ) := by
  intro j i hi
  have hi' : i < f 0 := hi.trans (hf (Fin.succ_pos j))
  simpa only [mem_tail hi'.ne] using hd j.succ i hi

private theorem Admissible.head (hd : Admissible μ f) (hf : StrictAnti f) (i : Fin n)
    (hi : i < f 0) :
    gap (marked μ (fun j : Fin r => f j.succ)) (f 0) i ≠ 0 ∧
    gap (marked μ (fun j : Fin r => f j.succ)) (f 0) i + 1 ≠ 0 := by
  have h : gap (marked μ (fun j : Fin r => f j.succ)) (f 0) i =
      gap μ (f 0) i + if ∃ j, f j = i then 1 else 0 := by
    rw [gap,marked_head hf,marked,gap]
    simp only [mem_tail hi.ne]
    abel
  rw [h]
  exact hd 0 i hi

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {E : Fin n → Fin n → Module.End ℂ W} {x : W}

private theorem highest_marked (hE : MatrixAction E) (hx : Highest E μ x)
    {U : Submodule ℂ W} {p : W →ₗ[ℂ] ℂ} (hu : x ∈ U) (hn : p x ≠ 0) (hp : Leading E U p)
    {s : ℕ} (g : Fin s → Fin n) (hg : StrictAnti g) (hd : Admissible μ g) :
    ∃ t ∈ firstIn U (Wedge n s), Highest (tensorAction E (wedgeAction n s)) (marked μ g) t ∧
      ∃ c : ℂ, c ≠ 0 ∧ leadingMap p (Wedge n s) t = c • monomial g := by
  induction s with
  | zero =>
    refine ⟨x ⊗ₜ[ℂ] monomial g,firstIn_tmul hu _,?_,p x,hn,leadingMap_tmul _ _⟩
    have hz (a b : Fin n) : wedgeAction n 0 a b (monomial g) = 0 :=
      wedgeAction_absent g a b (by simp)
    constructor
    · intro a
      simp [tensorAction_tmul,hz,hx.1,marked,TensorProduct.smul_tmul']
    · intro a b hab
      simp [tensorAction_tmul,hz,hx.2 a b hab]
  | succ s ih =>
    let f' := fun j : Fin s => g j.succ
    obtain ⟨t,ht,hh,c,hc,hl⟩ := ih f' (fun _ _ h => hg (Fin.succ_lt_succ_iff.mpr h)) (hd.tail hg)
    have hchoice (i : Fin n) (_hi : i < g 0) :
        wedgeInsert n s i (leadingMap p (Wedge n s) t) = 0 ∨
        ∀ l, i < l → wedgeAction n s l i (leadingMap p (Wedge n s) t) = 0 := by
      rw [hl]
      by_cases hi : ∃ j, f' j = i
      · obtain ⟨j,rfl⟩ := hi
        left
        rw [map_smul,wedgeInsert_repeat,smul_zero]
      · right
        intro l _
        rw [map_smul,wedgeAction_absent f' l i hi,smul_zero]
    obtain ⟨z,hz,hh',b,hb,hl'⟩ := realSegmentHighestCoefficient n W _ _ E _ _ _ U p _ (g 0) t
      hE (wedge_matrixAction n s) (wedge_insertion n s) hp ht hh
      (fun i hi => (hd.head hg i hi).1) (fun i hi => (hd.head hg i hi).2) hchoice
    rw [marked_tail hg]
    refine ⟨z,hz,hh',b*c,mul_ne_zero hb hc,?_⟩
    rw [hl',hl,map_smul,smul_smul,wedgeInsert_tail g]

/-- The highest weight obtained by successively adding the selected coordinates occurs
in the tensor product with an exterior power, under the indicated gap conditions. -/
def RealSegmentHighestWedge : Prop :=
  ∀ (n r : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (E : Fin n → Fin n → Module.End ℂ W) (μ : Fin n → ℂ) (x : W) (f : Fin r → Fin n),
    MatrixAction E → Highest E μ x → x ≠ 0 → StrictAnti f → Admissible μ f →
    ∃ t : W ⊗[ℂ] Wedge n r, t ≠ 0 ∧ Highest (tensorAction E (wedgeAction n r)) (marked μ f) t

theorem realSegmentHighestWedge : RealSegmentHighestWedge := by
  intro n r W _ _ E μ x f hE hx hn hf hd
  obtain ⟨U,p,hu,hn',hp⟩ := exists_leading hE hx hn
  obtain ⟨t,_,ht,c,hc,hl⟩ := highest_marked hE hx hu hn' hp f hf hd
  refine ⟨t,?_,ht⟩
  rintro rfl
  rw [map_zero] at hl
  exact smul_ne_zero hc (monomial_ne_zero hf.injective) hl.symm

#check RealSegmentHighestWedge
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
