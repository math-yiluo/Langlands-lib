import Langlands.Endoscopy.Real.ProductCMPair

/-! # Quadratic determinants of the standard rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality
open NumberField (IsTotallyReal)

universe u
variable {K : Type u} [Field K] [NumberField K] {s : Shape}

/-- The orthogonal planes and the lines with nontrivial sign. -/
abbrev Negative (s : Shape) := {i : s.I // (s.kind i).detSign ≠ 1}

def planeIndex (i : Orthogonal s) : Negative s :=
  ⟨i.1, by rw [i.2]; decide⟩

namespace Family

variable (F : Family K (Negative s))

/-- Restrict the disjoint family to the fields used for the two-dimensional rows. -/
def planes : Family K (Orthogonal s) where
  ext i := F.ext (planeIndex i)
  disjoint := fun _ _ hij => F.disjoint fun h => hij (Subtype.ext (congrArg (fun a : Negative s => a.1) h))

/-- The quadratic determinant on each negative row, and the trivial character elsewhere. -/
def rowDet (i : s.I) : HeckeCharacter K :=
  if h : (s.kind i).detSign = 1 then 1 else (F.ext ⟨i, h⟩).determinant

theorem rowDet_of_negative (i : Negative s) :
    F.rowDet i.1 = (F.ext i).determinant := dite_eq_right i.2

theorem rowDet_of_plane (i : Orthogonal s) :
    F.rowDet i.1 = (F.planes.ext i).determinant := F.rowDet_of_negative (planeIndex i)

theorem rowDet_of_symplectic {i : s.I} (h : s.kind i = .symplectic) :
    F.rowDet i = 1 := dite_eq_left (by rw [h]; rfl)

theorem rowDet_sq (i : s.I) : F.rowDet i ^ 2 = 1 := by
  unfold rowDet
  split
  · ext x
    rw [ContinuousMonoidHom.pow_apply]
    simp
  · exact AuxiliaryField.determinant_sq _

theorem rowDet_real [IsTotallyReal K] (i : s.I) (v : InfinitePlace K) (x : v.Completionˣ) :
    F.rowDet i (infiniteClassInclusion K v x) =
      if realChart v x.val < 0 then (if (s.kind i).detSign = 1 then 1 else -1) else 1 := by
  unfold rowDet
  split
  · split <;> rfl
  · exact AuxiliaryField.determinant_real _ _ _

variable (v : FinitePlace K)

theorem rowDet_ramified (i : s.I) :
    ¬ Unramified ((F.rowDet i).finiteComponent v) ↔
      ∃ j : Negative s, j.1 = i ∧ v ∈ (F.ext j).ramified := by
  constructor
  · intro hu
    unfold rowDet at hu
    split at hu
    · exact (hu fun _ => rfl).elim
    · next h =>
        rw [AuxiliaryField.determinant_unramified, not_not] at hu
        exact ⟨⟨i, h⟩, rfl, hu⟩
  · rintro ⟨j, rfl, hj⟩
    rwa [rowDet_of_negative, AuxiliaryField.determinant_unramified, not_not]

theorem rowDet_sparse : {i | ¬ Unramified ((F.rowDet i).finiteComponent v)}.Subsingleton := by
  intro i hi j hj
  obtain ⟨a, rfl, ha⟩ := (F.rowDet_ramified v i).mp hi
  obtain ⟨b, rfl, hb⟩ := (F.rowDet_ramified v j).mp hj
  exact congrArg Subtype.val (F.sparse v ha hb)

/-- The product of the row determinants, including the contributions of the lines. -/
def productDet : HeckeCharacter K := ∏ i, F.rowDet i

theorem productDet_apply (x : IdeleClasses K) : F.productDet x = ∏ i, F.rowDet i x := by
  let ev : HeckeCharacter K →* ℂˣ :=
    { toFun χ := χ x, map_one' := rfl, map_mul' _ _ := rfl }
  exact map_prod ev F.rowDet Finset.univ

theorem productDet_sq : F.productDet ^ 2 = 1 := by
  rw [productDet, ← Finset.prod_pow]
  simp only [rowDet_sq, Finset.prod_const_one]

theorem mem_exceptional_row : v ∈ F.exceptional ↔
    ∃ i, ¬ Unramified ((F.rowDet i).finiteComponent v) := by
  simp only [exceptional, Finset.mem_biUnion, Finset.mem_univ, true_and, rowDet_ramified]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.1, j, rfl, hj⟩
  · rintro ⟨_, j, _, hj⟩
    exact ⟨j, hj⟩

theorem productDet_unramified :
    Unramified (F.productDet.finiteComponent v) ↔ v ∉ F.exceptional := by
  rw [F.mem_exceptional_row]
  constructor
  · rintro hu ⟨i, hi⟩
    apply hi
    intro a
    specialize hu a
    change F.productDet _ = 1 at hu
    rw [productDet_apply, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)] at hu
    · exact hu
    · intro j _ hj
      have huj : Unramified ((F.rowDet j).finiteComponent v) :=
        by_contradiction fun h => hj (F.rowDet_sparse v h hi)
      exact huj a
  · intro h a
    change F.productDet _ = 1
    rw [productDet_apply]
    exact Finset.prod_eq_one fun i _ =>
      (show Unramified ((F.rowDet i).finiteComponent v) from
        by_contradiction fun hi => h ⟨i, hi⟩) a

theorem productDet_ne_one (i : Negative s) : F.productDet ≠ 1 := by
  intro h
  apply (F.productDet_unramified (F.ext i).p).mp (by rw [h]; exact fun _ => rfl)
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (F.ext i).p_mem⟩

theorem productDet_binary (hd : s.DiscreteSeries) (h : s.NO = 2) : F.productDet ≠ 1 := by
  have hn : s.eta ≠ 1 := by
    rw [hd (by rw [h]; decide), h]
    decide
  by_contra he
  apply hn
  exact Finset.prod_eq_one fun i _ => by_contradiction fun hi => F.productDet_ne_one ⟨i, hi⟩ he

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
