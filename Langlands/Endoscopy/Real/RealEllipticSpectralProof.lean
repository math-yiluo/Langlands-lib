import Langlands.Endoscopy.Real.RealEllipticSpectralStatement
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Transport of the neutral spectral centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes EllipticInvolution EllipticComponent

namespace EllipticSpectral

variable {m : ℕ} {s : full m (1 : ℂˣ)} {g : dual m} {r : PairSigns m}

/-- Conjugation on all functions with the topology of pointwise convergence. -/
private def pushHomeomorph (g : dual m) :
    (Space m ℂ → Space m ℂ) ≃ₜ (Pairs m → Pairs m) where
  toEquiv := (chart g).toEquiv.arrowCongr (chart g).toEquiv
  continuous_toFun := continuous_pi fun x =>
    (chart g).continuous_of_finiteDimensional.comp (continuous_apply ((chart g).symm x))
  continuous_invFun := continuous_pi fun v =>
    (chart g).symm.continuous_of_finiteDimensional.comp (continuous_apply (chart g v))

/-- The chart identifies the two sets of determinant-one commuting isometries. -/
theorem push_commutant (h : Matches s g r) : push g '' commutant s = elements r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    let t := ((chart g).symm.trans d.val.val).trans (chart g)
    have ht (v) : t (chart g v) = chart g (d.val.val v) := by
      simp only [t, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have hdet : LinearEquiv.det t = 1 := (LinearEquiv.det_conj d.val.val (chart g)).trans d.property
    refine ⟨⟨t, ⟨?_, hdet⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩, rfl⟩
    · intro x y
      obtain ⟨v, rfl⟩ := (chart g).surjective x
      obtain ⟨w, rfl⟩ := (chart g).surjective y
      rw [ht, ht, ← pairing_chart, ← pairing_chart]
      exact d.val.property v w
    · apply LinearEquiv.ext
      intro x
      obtain ⟨v, rfl⟩ := (chart g).surjective x
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← h v, ht, ht, ← h]
      exact congrArg (fun a : full m (1 : ℂˣ) => chart g (a.val v)) hd.eq.symm
  · rintro _ ⟨a, rfl⟩
    let t := ((chart g).trans a.val).trans (chart g).symm
    have ht (v) : chart g (t v) = a.val (chart g v) := by
      simp only [t, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have hiso : t ∈ full m (1 : ℂˣ) := by
      intro v w
      change pairing m (1 : ℂˣ) (t v) (t w) = pairing m 1 v w
      rw [pairing_chart g, pairing_chart g, ht, ht]
      exact a.property.1.1 _ _
    have hdet : LinearEquiv.det t = 1 :=
      (LinearEquiv.det_conj a.val (chart g).symm).trans a.property.1.2
    let d : dual m := ⟨⟨t, hiso⟩, hdet⟩
    refine ⟨t, ⟨d, ?_, rfl⟩, ?_⟩
    · apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      apply (chart g).injective
      change chart g (s.val (t v)) = chart g (t (s.val v))
      rw [h, ht, ht, h]
      exact DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp a.property.2).symm _
    · funext x
      rw [push, ht, LinearEquiv.apply_symm_apply]

end EllipticSpectral

open EllipticSpectral

/-- A matching chart carries the identity component onto the neutral sign centralizer. -/
theorem realEllipticSpectral : RealEllipticSpectralStatement := by
  intro m s g r h
  have hid : id ∈ commutant s := ⟨1, Commute.one_right _, rfl⟩
  have he : push g id = id := funext (chart g).apply_symm_apply
  have him := (pushHomeomorph g).image_connectedComponentIn hid
  change push g '' identityPart s = connectedComponentIn (push g '' commutant s) (push g id) at him
  rw [push_commutant h, he] at him
  exact him

end Langlands.Endoscopy.Real
