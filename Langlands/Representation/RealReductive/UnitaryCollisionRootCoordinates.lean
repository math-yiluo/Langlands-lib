import Langlands.Analysis.SmoothIteratedFDerivSymm
import Langlands.Representation.RealReductive.UnitaryAlternatingDegree
import Langlands.Representation.RealReductive.UnitaryBlockLieOrbital
import Langlands.Representation.RealReductive.UnitaryCollisionExponentialVandermonde

/-!
# Root directions of the unitary collision blocks

The ordered diagonal fibers identify collision roots with the positive
roots of the individual blocks. The corresponding collision derivative
alternates under permutations that preserve the reference spectrum.
-/

open Function Set
open scoped BigOperators Classical ContDiff

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n

/-- Index the diagonal blocks by factor and reference eigenvalue. -/
abbrev UnitaryDiagonalBlockIndex (a : ι → Fin n → ℂ) := Σ i : ι, UnitaryCluster (a i)

/-- The size of an eigenvalue block, with its factor included in the index. -/
abbrev unitaryDiagonalBlockRank (a : ι → Fin n → ℂ) (b : UnitaryDiagonalBlockIndex a) :=
  unitaryClusterSize (a b.1) b.2

/-- Recover the original angle index from a coordinate in an ordered block. -/
def unitaryBlockCoordinateEquiv (a : ι → Fin n → ℂ) :
    (Σ b : UnitaryDiagonalBlockIndex a, Fin (unitaryDiagonalBlockRank a b)) ≃ ι × Fin n :=
  (Equiv.sigmaAssoc fun i c => Fin (unitaryClusterSize (a i) c)).trans
    (Equiv.sigmaEquivProdOfEquiv fun i => unitaryClusterCoordinates (a i))

variable (θ₀ : TorusAngles ι n)

local notation "d" => (fun (i : ι) (k : Fin n) => circlePoint (θ₀ (i, k)))

/-- A positive root in one of the ordered collision blocks. -/
abbrev UnitaryBlockPositiveRoots (a : ι → Fin n → ℂ) :=
  Σ b : UnitaryDiagonalBlockIndex a,
    {r : Fin (unitaryDiagonalBlockRank a b) × Fin (unitaryDiagonalBlockRank a b) // r.1 < r.2}

/-- A pair of ordered coordinates in the same block is a collision root
in the original angle indices. -/
def unitaryCollisionBlockRootEquiv :
    UnitaryBlockPositiveRoots d ≃ ↥(collisionRoots ι n θ₀) := by
  let e (i : ι) := unitaryClusterCoordinates (d i)
  let toRoot (b : UnitaryBlockPositiveRoots d) : ↥(collisionRoots ι n θ₀) :=
    ⟨(b.1.1, e b.1.1 ⟨b.1.2, b.2.1.1⟩, e b.1.1 ⟨b.1.2, b.2.1.2⟩), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (unitaryClusterOrderIso (d b.1.1) b.1.2).strictMono b.2.2
      · change d b.1.1 (e b.1.1 ⟨b.1.2, b.2.1.1⟩) = d b.1.1 (e b.1.1 ⟨b.1.2, b.2.1.2⟩)
        exact (apply_unitaryClusterCoordinates (d b.1.1) b.1.2 b.2.1.1).trans
          (apply_unitaryClusterCoordinates (d b.1.1) b.1.2 b.2.1.2).symm⟩
  refine Equiv.ofBijective toRoot ⟨?_, ?_⟩
  · rintro ⟨⟨i, c⟩, ⟨⟨k, l⟩, hkl⟩⟩ ⟨⟨j, c'⟩, ⟨⟨k', l'⟩, hk'l'⟩⟩ h
    have hij := congrArg (fun r : ↥(collisionRoots ι n θ₀) => r.1.1) h
    change i = j at hij
    subst j
    have hk : (⟨c, k⟩ : Σ c : UnitaryCluster (d i), Fin (unitaryClusterSize (d i) c)) =
        ⟨c', k'⟩ := (e i).injective (congrArg (fun r : ↥(collisionRoots ι n θ₀) => r.1.2.1) h)
    have hl : (⟨c, l⟩ : Σ c : UnitaryCluster (d i), Fin (unitaryClusterSize (d i) c)) =
        ⟨c', l'⟩ := (e i).injective (congrArg (fun r : ↥(collisionRoots ι n θ₀) => r.1.2.2) h)
    obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.mp hk
    obtain rfl := eq_of_heq hk
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hl).2
    rfl
  · rintro ⟨⟨i, k, l⟩, hr⟩
    obtain ⟨⟨c, k'⟩, rfl⟩ := (e i).surjective k
    obtain ⟨⟨c', l'⟩, rfl⟩ := (e i).surjective l
    have ⟨hlt, hc⟩ := (Finset.mem_filter.mp hr).2
    change d i (e i ⟨c, k'⟩) = d i (e i ⟨c', l'⟩) at hc
    have hcc' : c = c' := Subtype.ext
      ((apply_unitaryClusterCoordinates (d i) c k').symm.trans
        (hc.trans (apply_unitaryClusterCoordinates (d i) c' l')))
    subst c'
    have hlt' : (unitaryClusterOrderIso (d i) c) k' <
        (unitaryClusterOrderIso (d i) c) l' := hlt
    exact ⟨⟨⟨i, c⟩, ⟨(k', l'), (unitaryClusterOrderIso (d i) c).lt_iff_lt.mp hlt'⟩⟩, rfl⟩

@[simp] theorem unitaryCollisionBlockRootEquiv_apply (r : UnitaryBlockPositiveRoots d) :
    (unitaryCollisionBlockRootEquiv θ₀ r).val =
      (r.1.1, unitaryClusterCoordinates (d r.1.1) ⟨r.1.2, r.2.1.1⟩,
        unitaryClusterCoordinates (d r.1.1) ⟨r.1.2, r.2.1.2⟩) := rfl

private theorem card_positivePairs (q : ℕ) :
    Fintype.card {r : Fin q × Fin q // r.1 < r.2} = ∑ l : Fin q, l.val := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : Finset.univ.filter (fun k : Fin q => k < l) = Finset.Iio l := by
    ext k
    simp
  rw [h, Fin.card_Iio]
  rfl

/-- The order of the collision derivative is the sum of the triangular
degrees for the blocks, which may have unequal sizes. -/
theorem collisionRoots_card_eq_blockVandermondeDegree :
    (collisionRoots ι n θ₀).card = blockVandermondeDegree (unitaryDiagonalBlockRank d) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (unitaryCollisionBlockRootEquiv θ₀)]
  simp only [UnitaryBlockPositiveRoots, Fintype.card_sigma, card_positivePairs, blockVandermondeDegree]

/-- The product of the linear root differences of the ordered block diagonals. -/
def unitaryBlockLinearVandermonde (a : ι → Fin n → ℂ) (x : UnitaryBlockAngles a) : ℂ :=
  ∏ r : UnitaryBlockPositiveRoots a,
    (((x r.1.1 r.1.2 r.2.1.1 - x r.1.1 r.1.2 r.2.1.2 : ℝ) : ℂ) * Complex.I)

theorem unitaryBlockLinearVandermonde_eq_unitaryCollisionLinearVandermonde (x : Angles) :
    unitaryBlockLinearVandermonde d (unitaryBlockAngleEquiv d x) =
      unitaryCollisionLinearVandermonde θ₀ x := by
  unfold unitaryBlockLinearVandermonde unitaryCollisionLinearVandermonde
  rw [← Finset.prod_coe_sort (s := collisionRoots ι n θ₀)]
  exact Equiv.prod_comp (unitaryCollisionBlockRootEquiv θ₀) (fun r =>
    (((x (r.1.1, r.1.2.1) - x (r.1.1, r.1.2.2) : ℝ) : ℂ) * Complex.I))

variable [DecidableEq ι]

/-- The direction from the second coordinate of a positive block root to the first. -/
def unitaryBlockRootDirection (a : ι → Fin n → ℂ) (r : UnitaryBlockPositiveRoots a) :
    UnitaryBlockAngles a :=
  let Q := Σ b : UnitaryDiagonalBlockIndex a, Fin (unitaryDiagonalBlockRank a b)
  let u : Q := ⟨r.1, r.2.1.1⟩
  let v : Q := ⟨r.1, r.2.1.2⟩
  fun i c k => ((Pi.single u (1 : ℝ) : Q → ℝ) - Pi.single v 1 : Q → ℝ) ⟨⟨i, c⟩, k⟩

theorem unitaryBlockAngleEquiv_rootDirection (r : UnitaryBlockPositiveRoots d) :
    unitaryBlockAngleEquiv d (rootDirection ι n (unitaryCollisionBlockRootEquiv θ₀ r)) =
      unitaryBlockRootDirection d r := by
  let e := unitaryBlockCoordinateEquiv d
  funext i c k
  let Q := Σ b : UnitaryDiagonalBlockIndex d, Fin (unitaryDiagonalBlockRank d b)
  let q : Q := ⟨⟨i, c⟩, k⟩
  let u : Q := ⟨r.1, r.2.1.1⟩
  let v : Q := ⟨r.1, r.2.1.2⟩
  simp only [unitaryCollisionBlockRootEquiv_apply, rootDirection, unitaryBlockRootDirection]
  change ((Pi.single (e u) (1 : ℝ) : Angles) - Pi.single (e v) 1 : Angles) (e q) =
    ((Pi.single u (1 : ℝ) : Q → ℝ) - Pi.single v 1 : Q → ℝ) q
  simp only [Pi.sub_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]

/-- Take one directional derivative for each positive root of the block Cartan. -/
def unitaryBlockCollisionDerivative (a : ι → Fin n → ℂ) (F : UnitaryBlockAngles a → ℂ)
    (x : UnitaryBlockAngles a) : ℂ :=
  iteratedFDeriv ℝ (Fintype.card (UnitaryBlockPositiveRoots a)) F x fun j =>
    unitaryBlockRootDirection a ((Fintype.equivFin (UnitaryBlockPositiveRoots a)).symm j)

/-- Reindexing angles takes the reference collision derivative to the
positive-root derivative on the block Cartan. -/
theorem collisionDerivative_comp_unitaryBlockAngleEquiv
    {F : UnitaryBlockAngles d → ℂ} {x : Angles}
    (hF : ContDiffAt ℝ ∞ F (unitaryBlockAngleEquiv d x)) :
    collisionDerivative ι n θ₀ (F ∘ unitaryBlockAngleEquiv d) x =
      unitaryBlockCollisionDerivative d F (unitaryBlockAngleEquiv d x) := by
  let e := unitaryBlockAngleEquiv d
  let s := collisionRoots ι n θ₀
  let R := UnitaryBlockPositiveRoots d
  let idx := s.equivFin.symm.trans
    ((unitaryCollisionBlockRootEquiv θ₀).symm.trans (Fintype.equivFin R))
  let v (k : Fin s.card) := rootDirection ι n (s.equivFin.symm k)
  let u (k : Fin (Fintype.card R)) := unitaryBlockRootDirection d ((Fintype.equivFin R).symm k)
  have hchain := e.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ
    (x := x) (mem_univ _) s.card
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hchain
  have hdir : (fun k => e (v k)) = u ∘ idx := by
    funext k
    let r := (unitaryCollisionBlockRootEquiv θ₀).symm (s.equivFin.symm k)
    have hr : unitaryCollisionBlockRootEquiv θ₀ r = s.equivFin.symm k :=
      (unitaryCollisionBlockRootEquiv θ₀).apply_symm_apply _
    have h := unitaryBlockAngleEquiv_rootDirection θ₀ r
    rw [hr] at h
    simpa only [e, v, u, idx, r, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      using h
  change iteratedFDeriv ℝ s.card (F ∘ e) x v =
    iteratedFDeriv ℝ (Fintype.card R) F (e x) u
  rw [hchain, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, hdir]
  exact Langlands.Analysis.iteratedFDeriv_comp_equiv_of_contDiffAt hF (by simp) idx u

/-- At zero in translated angles, the collision derivative changes by the
Weyl sign under permutations preserving the reference circle entries. -/
theorem collisionDerivative_comp_preserving_spectrum
    (w : UnitaryWeylGroup ι n) (hw : ∀ i k, d i (w i k) = d i k)
    {F : Angles → ℂ} (hF : ContDiff ℝ ∞ F) :
    collisionDerivative ι n θ₀ (F ∘ permuteUnitaryAngles w) 0 =
      unitaryWeylSign w * collisionDerivative ι n θ₀ F 0 := by
  have hroots : collisionRoots ι n (permuteUnitaryAngles w θ₀) = collisionRoots ι n θ₀ := by
    ext ⟨i, k, l⟩
    simp [collisionRoots, permuteUnitaryAngles, hw]
  have htransport {g : Angles → ℂ} (hg : ContDiff ℝ ∞ g) :
      collisionDerivative ι n θ₀ (g ∘ permuteUnitaryAngles w) 0 =
        (unitaryCollisionOrientation w θ₀ : ℂ) * collisionDerivative ι n θ₀ g 0 := by
    have h := collisionDerivative_comp_permuteUnitaryAngles w θ₀ isOpen_univ hg.contDiffOn
      (θ := 0) (mem_univ _)
    have hzero : permuteUnitaryAngles w (0 : Angles) = 0 := rfl
    rw [hzero, Complex.real_smul] at h
    unfold collisionDerivative at h ⊢
    rw [hroots] at h
    exact h
  let g (x : Angles) := vandermonde ι n (θ₀ + x)
  have hg : ContDiff ℝ ∞ g := contDiff_unitaryVandermonde.comp (contDiff_const.add contDiff_id)
  have hgW : g ∘ permuteUnitaryAngles w = fun x => unitaryWeylSign w * g x := by
    funext x
    have heq : vandermonde ι n (θ₀ + permuteUnitaryAngles w x) =
        vandermonde ι n (permuteUnitaryAngles w (θ₀ + x)) := by
      simp only [vandermonde, permuteUnitaryAngles, Pi.add_apply, circlePoint_add, hw]
    exact heq.trans (vandermonde_permuteUnitaryAngles w (θ₀ + x))
  have hg_nonzero : collisionDerivative ι n θ₀ g 0 ≠ 0 := by
    simpa only [g, collisionDerivative, iteratedFDeriv_comp_add_left, add_zero] using
      collisionDerivative_vandermonde_ne_zero θ₀
  have h := htransport hg
  rw [hgW, collisionDerivative_const_mul _ _ hg.contDiffAt] at h
  rw [htransport hF, ← mul_right_cancel₀ hg_nonzero h]

end

end Langlands.RealReductive
