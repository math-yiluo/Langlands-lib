import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.Torus.WeilRestrictionBaseChange
import Langlands.GroupScheme.AffineWeilBilinearSpecialFibre
import Mathlib.RingTheory.Etale.Field

/-! # Induced tori from finite étale coefficient algebras -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u

namespace Langlands.GroupScheme

variable (k : Type u) [Field k]

/-- The torus of units of a finite étale algebra is induced. -/
theorem WeilGm.isInducedTorus_of_formallyEtale (B : Type u) [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyEtale k B] :
    IsInducedTorus (WeilGm.commGroupScheme (CommRingCat.of k) B) := by
  classical
  have h : Algebra.Etale k B := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  obtain ⟨I, hi, F, hF, a, e, hf⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k B).mp h
  let := Fintype.ofFinite I
  have : ∀ i, Module.Finite k (F i) := fun i => (hf i).1
  have : ∀ i, Algebra.IsSeparable k (F i) := fun i => (hf i).2
  exact IsInducedTorus.of_iso (WeilGm.congrIso e)
    (WeilGm.isInducedTorus_pi_of_finite_separable k F)

variable (A R P : Type u) [CommRing A] [CommRing R] [CommRing P]
  [Algebra A k] [Algebra A R] [Algebra R P] [Algebra A P] [IsScalarTower A R P]
  [Module.Finite A R] [Module.Projective A R] [Module.Finite R P] [Module.Projective R P]
  [Module.Finite A P] [Module.Projective A P] [Algebra.FormallyEtale A P]
  {G : GroupScheme (Spec (CommRingCat.of R))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsCommMonObj G.X]

set_option maxHeartbeats 800000 in
/-- A restriction of a torus of units becomes induced over any field over the base
when the composite coefficient algebra is finite projective and formally étale. -/
theorem AffineWeil.isInducedTorus_baseChange_of_weilGm
    (e : G ≅ WeilGm.groupScheme (CommRingCat.of R) P) :
    IsInducedTorus ((CommGroupScheme.baseChange (Spec.algebraMap A k)).obj
      (AffineWeil.commGroupScheme A R G)) := by
  let t := AffineWeil.mapIso A R e ≪≫ AffineWeil.WeilGmTransitivity.iso A R P
  exact IsInducedTorus.of_iso
    (((GroupScheme.baseChange (Spec.algebraMap A k)).mapIso t) ≪≫
      WeilGm.algebraBaseChangeIso (CommRingCat.of A) (CommRingCat.of k) P)
    (WeilGm.isInducedTorus_of_formallyEtale k (k ⊗[A] P))

end Langlands.GroupScheme
