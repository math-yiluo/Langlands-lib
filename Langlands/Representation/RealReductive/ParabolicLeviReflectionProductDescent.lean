import Langlands.Representation.RealReductive.ParabolicLeviCartanActionDescent
import Mathlib.Data.Finset.NoncommProd

/-! # Real descent of products of commuting Cartan actions -/

set_option autoImplicit false

noncomputable section

open Function
open scoped Matrix TensorProduct

namespace Langlands.RealReductive

private theorem product_conjugationCocycle_eq_monomial
    {I K : Type*} [Group K] {r : ℕ} (C : (Fin r → ℂˣ) →* K) (σ : K →* K)
    (n : I → K) (a : I → Fin r → ℤ) (hcommute : Pairwise (Commute on n))
    (hconj : ∀ i, σ (n i) = (n i)⁻¹)
    (hcocycle : ∀ i, conjugationCocycle σ (n i) = C (fun k => (-1 : ℂˣ) ^ a i k))
    (s : Finset I) :
    conjugationCocycle σ (s.noncommProd n (hcommute.set_pairwise ↑s)) =
      C (fun k => (-1 : ℂˣ) ^ (∑ i ∈ s, a i) k) := by
  classical
  let e (s : Finset I) := s.noncommProd n (hcommute.set_pairwise ↑s)
  change conjugationCocycle σ (e s) = _
  induction s using Finset.induction_on with
  | empty =>
    simpa [e, conjugationCocycle] using (show (1 : K) = C (fun _ => 1) from (map_one C).symm)
  | @insert i s hi ih =>
    have he : e (insert i s) = n i * e s := Finset.noncommProd_insert_of_notMem _ _ _ _ hi
    have h : Commute (n i)⁻¹ (e s)⁻¹ :=
      (Finset.noncommProd_commute s n _ (n i)
        (fun k hk => hcommute (ne_of_mem_of_not_mem hk hi).symm)).inv_inv
    calc
      conjugationCocycle σ (e (insert i s)) =
          conjugationCocycle σ (n i) * conjugationCocycle σ (e s) := by
        simp only [he, conjugationCocycle, map_mul, mul_inv_rev]
        rw [h.symm.eq, hconj i]
        exact h.symm.mul_mul_mul_comm _ _
      _ = C (fun k => (-1 : ℂˣ) ^ (∑ l ∈ insert i s, a l) k) := by
        rw [hcocycle i, ih, ← map_mul, Finset.sum_insert hi]
        apply congrArg C
        funext k
        exact (zpow_add _ _ _).symm

namespace ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent
local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "c" => Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)
local notation "σ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom c))
local notation "bar" => Units.map Complex.conjAe.toAlgHom.toMonoidHom

/-- A complex representative lies in the complex zero Levi and acts on the
complexified inclusion of the real Cartan by the specified endomorphism. -/
def IsComplexZeroLeviCartanActionRepresentative {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    (n : Bˣ) (w : h →ₗ[ℝ] h) : Prop :=
  n ∈ P.complexLeviHull ∧ ∀ X : h, (n : B) * j ((X : (M₀).lieAlgebra) : A) * ↑n⁻¹ =
    j ((w X : (M₀).lieAlgebra) : A)

private theorem isComplexZeroLeviCartanActionRepresentative_prod
    {I : Type*} {h : LieSubalgebra ℝ (M₀).lieAlgebra} (n : I → Bˣ) (w : I → Module.End ℝ h)
    (hn : ∀ i, P.IsComplexZeroLeviCartanActionRepresentative (n i) (w i))
    (hncommute : Pairwise (Commute on n)) (hwcommute : Pairwise (Commute on w)) (s : Finset I) :
    P.IsComplexZeroLeviCartanActionRepresentative
      (s.noncommProd n (hncommute.set_pairwise ↑s)) (s.noncommProd w (hwcommute.set_pairwise ↑s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [IsComplexZeroLeviCartanActionRepresentative]
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    refine ⟨P.complexLeviHull.mul_mem (hn i).1 ih.1, fun X => ?_⟩
    let m := s.noncommProd n (hncommute.set_pairwise ↑s)
    let v := s.noncommProd w (hwcommute.set_pairwise ↑s)
    let Z (Y : h) := j ((Y : (M₀).lieAlgebra) : A)
    change (↑(n i * m) : B) * Z X * ↑(n i * m)⁻¹ = Z (w i (v X))
    calc
      _ = (n i : B) * ((m : B) * Z X * ↑m⁻¹) * ↑(n i)⁻¹ := by
        simp only [mul_inv_rev, Units.val_mul, mul_assoc]
      _ = _ := by
        rw [show (m : B) * Z X * ↑m⁻¹ = Z (v X) from ih.2 X]
        exact (hn i).2 (v X)

/-- The product of commuting actions with commuting complex representatives descends
to the full real zero Levi exactly when the sum of their cocycle coordinates belongs
to the difference lattice. -/
theorem isRealizedZeroLeviCartanAction_prod_iff_mem_torusDifferenceLattice
    (hR : R.IsConnectedRealPoints) {I : Type*}
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} (n : I → Bˣ) (w : I → Module.End ℝ h)
    (hn : ∀ i, P.IsComplexZeroLeviCartanActionRepresentative (n i) (w i))
    (hncommute : Pairwise (Commute on n)) (hwcommute : Pairwise (Commute on w))
    (hnconj : ∀ i, σ (n i) = (n i)⁻¹)
    {r : ℕ} (C : (Fin r → ℂˣ) →* Bˣ) (hC : Function.Injective C)
    (hcentralizer : C.range = P.complexLeviCartanCentralizer h)
    (S : Matrix (Fin r) (Fin r) ℤ) (hS : S * S = 1)
    (hconj : ∀ t : Fin r → ℂˣ, σ (C t) = C (fun i => ∏ k, bar (t k) ^ S i k))
    (a : I → Fin r → ℤ) (ha : ∀ i, S *ᵥ a i = -a i)
    (hcocycle : ∀ i, conjugationCocycle σ (n i) = C (fun k => (-1 : ℂˣ) ^ a i k))
    (s : Finset I) :
    P.IsRealizedZeroLeviCartanAction (s.noncommProd w (hwcommute.set_pairwise ↑s)) ↔
      (∑ i ∈ s, a i) ∈ torusDifferenceLattice S := by
  obtain ⟨hm, hmw⟩ :=
    P.isComplexZeroLeviCartanActionRepresentative_prod n w hn hncommute hwcommute s
  refine P.isRealizedZeroLeviCartanAction_iff_mem_torusDifferenceLattice hR _
    (s.noncommProd n (hncommute.set_pairwise ↑s)) hm hmw C hC hcentralizer S hS hconj
    (∑ i ∈ s, a i) ?_ (product_conjugationCocycle_eq_monomial C σ n a hncommute hnconj hcocycle s)
  rw [Matrix.mulVec_sum]
  simp_rw [ha, Finset.sum_neg_distrib]

end ParabolicPair

end Langlands.RealReductive
