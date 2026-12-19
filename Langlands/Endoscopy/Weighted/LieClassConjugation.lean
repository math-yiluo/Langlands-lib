import Langlands.Endoscopy.Weighted.LieOrbitFactor
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits
import Langlands.Endoscopy.Weighted.StableMeasure

/-! # Adjoint conjugation on rational Lie classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open StableOrbit TwistedConjugacy MulAction

namespace LieOrbitFactor

variable {Γ S V A C : Type*} [Group Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V] {x : fixedPoints Γ V}
  (hc : Subgroup.center S ≤ isotropy S x) (t : adjointLifts Γ S)
  {p : C → V} (P : LieOrbitRepresentatives (fixedGroup Γ S)
    (orbit S x.val ∩ fixedPoints Γ V) p)

omit [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V] in
private theorem conjugate_fixed (a : fixedGroup Γ S) :
    t.val⁻¹ * a.val * t.val ∈ fixedGroup Γ S := by
  intro σ
  have he : σ • t.val = t.val * (t.val⁻¹ * (σ • t.val)) := (mul_inv_cancel_left _ _).symm
  rw [smul_mul', smul_mul', a.property σ, smul_inv', he, mul_inv_rev,
    mul_assoc _ t.val⁻¹, mul_assoc, ← mul_assoc (t.val⁻¹ * a.val),
    Subgroup.mem_center_iff.mp (t.property σ), inv_mul_cancel_left]

include hc P in
private theorem exists_index (i : C) : ∃ j, t.val • p i ∈ orbit (fixedGroup Γ S) (p j) := by
  apply P.covers
  obtain ⟨⟨g, hg⟩, h⟩ := P.mem i
  rw [← hg] at h ⊢
  rw [← mul_smul]
  exact ⟨⟨_, rfl⟩, (translate hc t ⟨g, h⟩).property⟩

/-- The new index is the class of the forward conjugate. -/
def classIndex (hc : Subgroup.center S ≤ isotropy S x) (t : adjointLifts Γ S)
    (P : LieOrbitRepresentatives (fixedGroup Γ S) (orbit S x.val ∩ fixedPoints Γ V) p)
    (i : C) : C := (exists_index hc t P i).choose

theorem classIndex_spec (i : C) : t.val • p i ∈ orbit (fixedGroup Γ S) (p (classIndex hc t P i)) :=
  (exists_index hc t P i).choose_spec

private theorem index_inverse (i : C) : classIndex hc t⁻¹ P (classIndex hc t P i) = i := by
  obtain ⟨a, ha⟩ := classIndex_spec hc t P i
  obtain ⟨b, hb⟩ := classIndex_spec hc t⁻¹ P (classIndex hc t P i)
  apply P.separates
  refine ⟨⟨_, conjugate_fixed t a⟩ * b, ?_⟩
  dsimp only at hb ⊢
  rw [mul_smul, hb]
  change (t.val⁻¹ * a.val * t.val) • (t.val⁻¹ • p (classIndex hc t P i)) = p i
  rw [mul_smul, smul_inv_smul, mul_smul, show a.val • p (classIndex hc t P i) = t.val • p i
    from ha, inv_smul_smul]

/-- Adjoint conjugation permutes any indexing of the rational orbits. -/
def classPermutation (hc : Subgroup.center S ≤ isotropy S x) (t : adjointLifts Γ S)
    (P : LieOrbitRepresentatives (fixedGroup Γ S) (orbit S x.val ∩ fixedPoints Γ V) p) :
    Equiv.Perm C where
  toFun := classIndex hc t P
  invFun := classIndex hc t⁻¹ P
  left_inv := index_inverse hc t P
  right_inv i := by simpa only [inv_inv] using index_inverse hc t⁻¹ P i

variable [TopologicalSpace Γ] [CommGroup A] [MulDistribMulAction Γ A]
  (d : LieOrbitFactor S x A)

/-- The factor is unchanged by changing rational representatives. -/
theorem factor_of_orbit {y z : V} (hy : y ∈ orbit S x.val ∩ fixedPoints Γ V)
    (hz : z ∈ orbit S x.val ∩ fixedPoints Γ V) (h : y ∈ orbit (fixedGroup Γ S) z) :
    d.factor y = d.factor z := by
  obtain ⟨⟨g, rfl⟩, hg⟩ := hy
  obtain ⟨⟨b, rfl⟩, hb⟩ := hz
  let u : Transporter S x := ⟨g, hg⟩
  let v : Transporter S x := ⟨b, hb⟩
  have e : rationalClass S x u = rationalClass S x v := Quotient.sound h
  change d.factor (u.val • x.val) = d.factor (v.val • x.val)
  rw [d.factor_smul, d.factor_smul, value, value, d.classOf_eq e]

theorem factor_permutation (i : C) :
    d.factor (p (classPermutation hc t P i)) = (d.adjointCharacter hc t : ℂ) * d.factor (p i) := by
  have he := classIndex_spec hc t P i
  have hy : t.val • p i ∈ orbit S x.val ∩ fixedPoints Γ V := by
    obtain ⟨⟨g, hg⟩, h⟩ := P.mem i
    rw [← hg] at h ⊢
    rw [← mul_smul]
    exact ⟨⟨_, rfl⟩, (translate hc t ⟨g, h⟩).property⟩
  exact (d.factor_of_orbit hy (P.mem _) he).symm.trans (d.factor_adjoint hc t (p i))

include P in
/-- Cancellation for an invariant family of orbital integrals. -/
theorem sum_zero [Fintype C] (hn : d.adjointCharacter hc t ≠ 1) (J : C → ℂ)
    (hJ : ∀ i j, t.val • p i ∈ orbit (fixedGroup Γ S) (p j) → J j = J i) :
    (∑ i, d.factor (p i) * J i) = 0 := by
  let z := d.adjointCharacter hc t
  have hz : (z : ℂ) ≠ 1 := fun h => hn (Units.ext h)
  have he : (∑ i, d.factor (p i) * J i) = (z : ℂ) * (∑ i, d.factor (p i) * J i) := by
    calc
      _ = ∑ i, d.factor (p (classPermutation hc t P i)) * J (classPermutation hc t P i) :=
        (Equiv.sum_comp (classPermutation hc t P) (fun i => d.factor (p i) * J i)).symm
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hJ i (classPermutation hc t P i) (classIndex_spec hc t P i),
            d.factor_permutation, mul_assoc]
  exact (mul_eq_zero.mp (show ((z : ℂ) - 1) * (∑ i, d.factor (p i) * J i) = 0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr hz)

end LieOrbitFactor

namespace LieSumData
open LieOrbitFactor ActionOrbital

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LieSumData F) (m : D.Measures)

/-- The normalized integral of one representative for the given lattice unit. -/
def term (c : D.C) : ℂ :=
  weightedLieIntegral F D.G (D.point c) (m.ν c) D.μ (D.Y c) (unitTest D.U)

variable {Γ S V A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V] {x : fixedPoints Γ V}
  [CommGroup A] [MulDistribMulAction Γ A] (d : LieOrbitFactor S x A)
  (hc : Subgroup.center S ≤ isotropy S x)

/-- Evaluate both the factor and the integral at the representative `D.point c`.
In the refined indexing, this can be the point `scOrbitPoint` itself. -/
theorem value_zero (t : adjointLifts Γ S) (hn : d.adjointCharacter hc t ≠ 1)
    (f : D.L → V)
    (P : LieOrbitRepresentatives (fixedGroup Γ S) (orbit S x.val ∩ fixedPoints Γ V)
      (fun c => f (D.point c)))
    (hJ : ∀ i j, t.val • f (D.point i) ∈ orbit (fixedGroup Γ S) (f (D.point j)) →
      D.term m j = D.term m i) :
    D.value m (fun c => d.factor (f (D.point c))) = 0 := by
  let := Fintype.ofFinite D.C
  exact d.sum_zero hc t P hn (D.term m) hJ

end LieSumData
end Langlands.Endoscopy.Weighted
