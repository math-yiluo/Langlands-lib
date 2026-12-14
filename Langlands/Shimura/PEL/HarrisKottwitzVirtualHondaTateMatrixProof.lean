import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateMatrix
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCoordinatesProof

/-! # Prime-local automorphisms of a power and ordinary Frobenius -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme Langlands.PrimeLocalIntegers

namespace Langlands.Shimura.PEL.KottwitzPointCount

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem virtualMatrixTwist (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (CommRingCat.of k))) (m : ℕ)
    (T : (Matrix (Fin m) (Fin m) (PrimeLocalIntegers p))ˣ) :
    VirtualMatrixTwistStatement p A m T := by
  obtain ⟨P, ι, π, _, _, H⟩ := virtualPowerCoordinates A m
  obtain ⟨eP, hP⟩ := H (PrimeLocalIntegers p) (PrimeToPCategory p _)
    (CoefficientExtension.inclusion (PrimeLocalIntegers p))
  obtain ⟨e, h⟩ := H ℚ (RationalCategory _) Rationalization.inclusion
  change EndP p P ≃ₐ[PrimeLocalIntegers p] Matrix (Fin m) (Fin m) (EndP p A) at eP
  change End0 P ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (End0 A) at e
  change ∀ (f : EndP p P) i j, (eP f i j).asHom = compP p A P A (homToHomP p (ι j))
    (compP p P P A f.asHom (homToHomP p (π i))) at hP
  change ∀ (f : End0 P) i j, (e f i j).asHom = comp0 A P A (homToHom0 (ι j))
    (comp0 P P A f.asHom (homToHom0 (π i))) at h
  let M := (algebraMap (PrimeLocalIntegers p) (EndP p A)).mapMatrix (m := Fin m)
  let u : (EndP p P)ˣ := Units.map eP.symm.toMonoidHom (Units.map M.toMonoidHom T)
  have hu : eP u = M T := eP.apply_symm_apply _
  refine ⟨P, u, e, ?_⟩
  apply Matrix.ext
  intro i j
  have hentry : e (endPToEnd0 p P u) i j = endPToEnd0 p A (eP u i j) := by
    apply End.ext
    rw [h]
    change comp0 A P A (homToHom0 (ι j))
        (comp0 P P A (homPToHom0 p P P u.val.asHom) (homToHom0 (π i))) =
      homPToHom0 p A A (eP u i j).asHom
    rw [hP]
    rw [homPToHom0_compP, homPToHom0_compP, homPToHom0_homToHomP, homPToHom0_homToHomP]
  rw [hu] at hentry
  change _ = endPToEnd0 p A (algebraMap (PrimeLocalIntegers p) (EndP p A) (T.val i j)) at hentry
  rw [endPToEnd0_algebraMap] at hentry
  rw [Matrix.of_apply, Algebra.smul_def, ← hentry]
  apply End.ext
  rw [End.mul_asHom, h, h, End.mul_asHom]
  change comp0 A P A (homToHom0 (ι j)) (comp0 P P A
      (comp0 P P P (homToHom0 (fieldFrobenius P).asHom) (endPToEnd0 p P u).asHom)
      (homToHom0 (π i))) = comp0 A A A (homToHom0 (fieldFrobenius A).asHom)
      (comp0 A P A (homToHom0 (ι j))
        (comp0 P P A (endPToEnd0 p P u).asHom (homToHom0 (π i))))
  rw [comp0_assoc, ← comp0_assoc, comp0_homToHom0, ← fieldFrobenius_naturality,
    ← comp0_homToHom0, comp0_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount
