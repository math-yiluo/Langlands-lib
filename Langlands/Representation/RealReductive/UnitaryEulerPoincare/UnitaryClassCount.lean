import Langlands.Representation.RealReductive.UnitaryEulerPoincare.CentralizerMass
import Mathlib.GroupTheory.Perm.DomMulAct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open MeasureTheory Langlands.Shimura Langlands.TraceFormula Equiv

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

variable {n : ℕ}

local notation "P" p:max => productUnitaryInvolution Unit n (fun _ => p)
local notation "W" => UnitaryWeylGroup Unit n
local notation "H" p:max => signatureWeylSubgroup (n := n) (fun _ : Unit => p)

/-- The permutations of `Fin n` preserving the block of the first `p` indices number
`p! (n - p)!`. -/
theorem card_signatureWeylSubgroup {p : ℕ} (hp : p ≤ n) :
    Nat.card (H p) = p.factorial * (n - p).factorial := by
  classical
  let f : Fin n → Bool := fun k => decide (k.val < p)
  let e : (H p) ≃ {g : Perm (Fin n) // f ∘ g = f} :=
    { toFun := fun w => ⟨w.1 (), funext fun k => decide_eq_decide.mpr (w.2 () k)⟩
      invFun := fun g => ⟨fun _ => g.1, fun _ k => decide_eq_decide.mp (congrFun g.2 k)⟩
      left_inv := fun w => Subtype.ext (funext fun _ => rfl)
      right_inv := fun g => rfl }
  have htrue : Fintype.card {a : Fin n // f a = true} = p := by
    rw [← Fintype.card_fin_lt_of_le hp]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp [f])
  have hfalse : Fintype.card {a : Fin n // f a = false} = n - p := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun a => (by simp [f] :
      f a = false ↔ ¬ (a : ℕ) < p)), Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_fin_lt_of_le hp]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card, Fintype.prod_bool,
    htrue, hfalse]

/-- The index of the signature Weyl subgroup is `binom(n, p)`. -/
theorem card_quotient_signatureWeylSubgroup {p : ℕ} (hp : p ≤ n) :
    Nat.card (W ⧸ H p) = n.choose p := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H p)
  rw [card_signatureWeylSubgroup hp] at h1
  have hW : Nat.card W = n.factorial := by
    rw [Nat.card_congr (Equiv.funUnique Unit (Perm (Fin n))), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  rw [hW, ← Nat.choose_mul_factorial_mul_factorial hp, mul_assoc] at h1
  exact (Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h1).symm

/-- At a regular angle tuple, Weyl permutations giving the same torus point are equal. -/
theorem eq_of_torusPoint_eq {p : ℕ} {θ : TorusAngles Unit n} (hθ : vandermonde Unit n θ ≠ 0)
    {u u' : W} (h : torusPoint Unit n (fun _ => p) (permuteUnitaryAngles u θ) =
      torusPoint Unit n (fun _ => p) (permuteUnitaryAngles u' θ)) : u = u' := by
  rw [torusPoint_eq_iff] at h
  funext i
  refine Equiv.ext fun k => ?_
  by_contra hne
  exact circlePoint_ne_of_vandermonde_ne_zero hθ i hne (h i k)

/-- At a regular angle tuple, two Weyl translates are conjugate in `U(p, q)` exactly when the
permutations lie in the same coset of the signature Weyl subgroup. -/
theorem isConj_torusPoint_permute_iff {p : ℕ} {θ : TorusAngles Unit n}
    (hθ : vandermonde Unit n θ ≠ 0) (w w' : W) :
    IsConj (torusPoint Unit n (fun _ => p) (permuteUnitaryAngles w θ))
        (torusPoint Unit n (fun _ => p) (permuteUnitaryAngles w' θ)) ↔
      (w : W ⧸ H p) = w' := by
  rw [QuotientGroup.eq, isConj_torusPoint_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [permuteUnitaryAngles_mul] at h
    rw [← eq_of_torusPoint_eq hθ h, inv_mul_cancel_left]
    exact hv
  · intro h
    refine ⟨w⁻¹ * w', h, ?_⟩
    rw [permuteUnitaryAngles_mul, mul_inv_cancel_left]

/-- **Count of the stable class in `U(p, q)`**: a regular elliptic stable class of `U(p, q)`
consists of `binom(n, p)` conjugacy classes. -/
theorem unitary_class_count {p : ℕ} (hp : p ≤ n)
    (σ : AlgebraInvolution ℝ (ClozelRealPlace.MatrixAlgebra n))
    (hσ : ∀ X : ClozelRealPlace.MatrixAlgebra n,
      σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    (μU : Measure σ.unitary) (γ : σ.unitary)
    (hr : ClozelRealPlace.IsRegular (γ : ClozelRealPlace.ComplexGroup n))
    (he : ClozelRealPlace.IsElliptic (γ : ClozelRealPlace.ComplexGroup n)) (c : ℝ)
    (M : ClozelRealPlace.UnitaryStableClass σ μU γ c) : M.size = n.choose p := by
  obtain rfl := eq_productUnitaryInvolution σ hσ
  obtain ⟨θ, hθc⟩ := exists_isConj_torusPoint (fun _ => p) (isRegularPoint_of_isRegular γ hr)
    (isEllipticPoint_of_isElliptic γ he)
  have hθ := vandermonde_ne_zero_of_isConj hr hθc
  have hγθ : IsConj (γ : ClozelRealPlace.ComplexGroup n)
      ((torusPoint Unit n (fun _ => p) θ : (P p).unitary) : ClozelRealPlace.ComplexGroup n) :=
    (P p).unitary.subtype.map_isConj hθc
  have hw : ∀ i, ∃ w : W, IsConj (torusPoint Unit n (fun _ => p) (permuteUnitaryAngles w θ))
      (M.representatives i) := fun i => by
    have hst : IsStablyConjugate Unit n (fun _ => p) (torusPoint Unit n (fun _ => p) θ)
        (M.representatives i) := hγθ.symm.trans (M.stablyConjugate i)
    have hri : ClozelRealPlace.IsRegular (M.representatives i : ClozelRealPlace.ComplexGroup n) :=
      (isRegular_iff_and_isElliptic_iff_of_isConj (M.stablyConjugate i)).1.1 hr
    exact exists_isConj_permuteUnitaryAngles (fun _ => p) (isRegularPoint_of_isRegular _ hri) hst
  choose w hw using hw
  let F : Fin M.size → W ⧸ H p := fun i => (w i : W ⧸ H p)
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    apply M.distinct hne
    exact (hw i).symm.trans (((isConj_torusPoint_permute_iff hθ (w i) (w j)).2 hij).trans (hw j))
  have hsurj : Function.Surjective F := by
    intro q
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, hi⟩ := M.exhaustive (torusPoint Unit n (fun _ => p) (permuteUnitaryAngles v θ))
      (hγθ.trans (isStablyConjugate_permuteUnitaryAngles (fun _ => p) v θ))
    exact ⟨i, (isConj_torusPoint_permute_iff hθ (w i) v).1 ((hw i).trans hi)⟩
  rw [← card_quotient_signatureWeylSubgroup hp, ← Nat.card_eq_of_bijective F ⟨hinj, hsurj⟩,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Langlands.RealReductive.UnitaryEulerPoincare
