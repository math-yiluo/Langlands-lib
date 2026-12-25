import Langlands.Stabilization.Geometric.UnipotentMeasureSplitting
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinatesProof

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

/-- The ratio of an enlarged orbital measure to its basis vector multiplies
the product of the two normalized orbital integrals. -/
theorem CoefficientCase.Enlargement.SplitLifts.value_tensor
    {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {Y : A.Enlargement S} {C : Type s} (Q : Y.SplitLifts C) (y : C)
    (f : A.T.space) (g : Y.P.tests) :
    OrbitalLift.value (Q.measure y) (Y.P.tensor f g) =
      ((Q.ratio y : ℂ) * Y.P.orbital (Q.added y) g) * A.D.invariant (A.D.orbital (Q.original y)) f := by
  have h := Y.P.pair_apply (A.D.orbital (Q.original y)) (Q.added y) f g
  rw [Y.P.pair_orbital, Finsupp.sum_single_index (by simp), one_mul] at h
  rw [(Q.realizes y).value_eq, Q.factors, h]
  ring

/-- Equivalence of the individual test and coordinate comparisons used
when projecting the unipotent return relation. -/
theorem unipotentMeasureSplitting : UnipotentMeasureSplittingStatement.{u,v,w,r,t,s} := by
  intro F _ _ _ A S B _ P a ρ p hp
  have hc (d : A.D.U p) :
      (∀ f : A.T.space, d.val f = ρ * ∑ x, a x * OrbitalLift.value (P.measure x) f) ↔
        ∀ j, (A.D.A p).repr d j = ρ * ∑ x, a x * P.coord ⟨p, j⟩ x := by
    simpa only [mul_assoc, ← Finset.mul_sum] using
      (unipotentMeasureCoordinates.{u,v,w,r,t} P (fun x => ρ * a x) p hp).1 d
  constructor
  · intro Y C Q y u hy
    have he : (A.D.orbital (Q.original y)).1 = p :=
      ((A.D.mem_Γunip_iff_part _).mp hy).unique hp
    obtain ⟨i, hi⟩ : ∃ i, A.D.orbital (Q.original y) = ⟨p, i⟩ := by
      subst p
      exact ⟨_, rfl⟩
    let c := (Q.ratio y : ℂ) * Y.P.unramifiedOrbital u (Q.added y)
    have ht (f : A.T.space) : OrbitalLift.value (Q.measure y) (Y.P.tensor f u) =
        (c • A.D.A p i).val f := by
      rw [Q.value_tensor, hi]
      rfl
    simp only [ht]
    refine (forall_congr' fun _ => eq_comm).trans ((hc (c • A.D.A p i)).trans ?_)
    refine forall_congr' fun j => ?_
    rw [hi, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply,
      mul_comm c, eq_comm]
    simp [c]
  · intro I Y C Q y R t ht hs
    let μ := I.M.D.orbital (Q.original y)
    let d := ((Q.ratio y : ℂ) * R) • I.indΓ μ p
    have hv (f : A.T.space) (g : I.M.T.space) (hg : I.constantTerm f g) :
        R * OrbitalLift.value (Q.measure y) (Y.P.tensor g t) = d.val f * Y.P.orbital (Q.added y) t := by
      have hm := I.evaluates f g hg μ
      rw [finsum_eq_single _ p (fun q hq => by simp [μ, hs q hq])] at hm
      rw [Q.value_tensor, show I.M.D.invariant (I.M.D.orbital (Q.original y)) g =
        (I.indΓ μ p).val f from hm.symm]
      simp only [d, Submodule.coe_smul_of_tower, LinearMap.smul_apply, smul_eq_mul]
      ring
    refine Iff.trans ?_ ((hc d).trans ?_)
    · constructor
      · intro h f
        obtain ⟨g, hg⟩ := I.exists_term f
        exact (mul_left_inj' ht).mp ((hv f g hg).symm.trans (h f g hg).symm)
      · intro h f g hg
        rw [hv f g hg, h f]
    · refine forall_congr' fun j => ?_
      rw [eq_comm]
      simp only [d, map_smul, Finsupp.smul_apply, smul_eq_mul, LeviInduction.resΓ, μ]
      rw [mul_comm ((Q.ratio y : ℂ) * R)]

end Langlands.Stabilization.Geometric
