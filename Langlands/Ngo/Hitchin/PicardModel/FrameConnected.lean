import Langlands.Ngo.Hitchin.PicardModel.FrameFamilies
import Langlands.Ngo.Hitchin.PicardModel.FrameWeil
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Connected affine Weil restrictions over algebraically closed fields -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.Algebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

namespace Langlands.Ngo.Hitchin.FrameWeil

variable {k D B R W : Type u} [Field k] [CommRing D] [Algebra k D]
  [CommRing B] [Algebra D B] [CommRing R] [Algebra k R] [CommRing W] [Algebra k W]

private theorem fibreFamilies (k : Type u) [Field k] [Algebra k D]
    [GeometricallyConnected (Spec.algebraMap D B)] : FibreFamilies k D B := by
  intro m f g
  let : Algebra D k := m.toRingHom.toAlgebra
  let R := k ⊗[D] B
  have he := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D k B)
  have hc : ConnectedSpace (PrimeSpectrum R) :=
    GeometricallyConnected.geometrically_connectedSpace (f := Spec.algebraMap D B)
      (Spec.algebraMap D k) _ _ he.flip
  let pt (u : B →ₐ[D] D) : R →ₐ[k] k :=
    AlgHom.liftEquiv D k B k ((Algebra.ofId D k).comp u)
  let F : B →ₐ[D] R := Algebra.TensorProduct.includeRight
  refine ⟨R, inferInstance, inferInstance, hc, F.toRingHom, pt f, pt g, ?_, ?_, ?_⟩
  · intro d
    exact (F.commutes d).trans (IsScalarTower.algebraMap_apply D k R d)
  · intro x
    change pt f (1 ⊗ₜ[D] x) = _
    exact one_mul (m (f x))
  · intro x
    change pt g (1 ⊗ₜ[D] x) = _
    exact one_mul (m (g x))

private def prime (f : W →ₐ[k] k) : PrimeSpectrum W :=
  ⟨RingHom.ker f, RingHom.ker_isPrime f⟩

private theorem prime_comp (p : W →ₐ[k] R) (a : R →ₐ[k] k) :
    prime (a.comp p) = PrimeSpectrum.comap p.toRingHom (prime a) := by
  apply PrimeSpectrum.ext
  exact (RingHom.comap_ker a.toRingHom p.toRingHom).symm

private theorem prime_connected [ConnectedSpace (PrimeSpectrum R)]
    (p : W →ₐ[k] R) (a b : R →ₐ[k] k) :
    connectedComponent (prime (a.comp p)) = connectedComponent (prime (b.comp p)) := by
  rw [prime_comp, prime_comp]
  exact connectedComponent_eq ((isPreconnected_range (PrimeSpectrum.continuous_comap p.toRingHom)).subset_connectedComponent
     (Set.mem_range_self _) (Set.mem_range_self _))

private theorem reachesPrime (k : Type u) [Field k] [IsAlgClosed k] [Algebra k W]
    [Algebra.FiniteType k W] (x : PrimeSpectrum W) :
    ∃ f : W →ₐ[k] k, connectedComponent x = connectedComponent (prime f) := by
  obtain ⟨I, hI, hi⟩ := Ideal.exists_le_maximal _ x.isPrime.ne_top
  let : Field (W ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite k (W ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
  let φ : (W ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  let f := φ.comp (Ideal.Quotient.mkₐ k I)
  have hle : x ≤ prime f := by
    intro a ha
    rw [show (prime f).asIdeal = RingHom.ker f from rfl, RingHom.mem_ker, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hi ha), map_zero]
  exact ⟨f, connectedComponent_eq (((PrimeSpectrum.le_iff_specializes _ _).mp hle).mem_closed
    isClosed_connectedComponent mem_connectedComponent)⟩

section Weil
variable [Module.Finite k D] [Module.Projective k D] [Algebra.FiniteType D B]

private def sections (k D B : Type u) [Field k] [CommRing D] [Algebra k D] [CommRing B]
    [Algebra D B] [Module.Finite k D] [Module.Projective k D] [Algebra.FiniteType D B] :
    (WeilRestrictionFiniteType k D B →ₐ[k] k) ≃ (B →ₐ[D] D) :=
  (WeilRestrictionFiniteType.homEquiv k D B k).trans
    (AlgEquiv.arrowCongr (AlgEquiv.refl : B ≃ₐ[D] B) (Algebra.TensorProduct.rid k D D))

private theorem sections_comp (p : WeilRestrictionFiniteType k D B →ₐ[k] R) (a : R →ₐ[k] k) :
    sections k D B (a.comp p) =
      (specialize D a).comp (WeilRestrictionFiniteType.homEquiv k D B R p) := by
  change (Algebra.TensorProduct.rid k D D).toAlgHom.comp
    (WeilRestrictionFiniteType.homEquiv k D B k (a.comp p)) = _
  rw [WeilRestrictionFiniteType.homEquiv_comp, ← AlgHom.comp_assoc]
  congr 1
  ext d
  simp [Algebra.smul_def, mul_comm]

private theorem inFamilies : ConstantInFamilies k
    (fun f : B →ₐ[D] D => connectedComponent (prime ((sections k D B).symm f))) := by
  intro R _ _ _ p a b
  obtain ⟨g, rfl⟩ := (WeilRestrictionFiniteType.homEquiv k D B R).surjective p
  simp only [← sections_comp, Equiv.symm_apply_apply]
  exact prime_connected g a b

private theorem weil_connected [IsAlgClosed k] [Algebra.FormallySmooth D B]
    [GeometricallyConnected (Spec.algebraMap D B)]
    (x : PrimeSpectrum (WeilRestrictionFiniteType k D B)) :
    ConnectedSpace (PrimeSpectrum (WeilRestrictionFiniteType k D B)) := by
  refine connectedSpace_iff_connectedComponent.mpr ⟨x, Set.eq_univ_of_forall fun y => ?_⟩
  obtain ⟨f, hf⟩ := reachesPrime k x
  obtain ⟨g, hg⟩ := reachesPrime k y
  have he := constant_of_fibreFamilies _ (fibreFamilies (D := D) (B := B) k)
    inFamilies (sections k D B f) (sections k D B g)
  simp only [Equiv.symm_apply_apply] at he
  rw [hf, he, ← hg]
  exact mem_connectedComponent

end Weil

/-- The space of sections of a smooth affine morphism with geometrically
connected fibres along a finite scheme over an algebraically closed field
is connected. -/
theorem affine_connected (k D : Type u) [Field k] [IsAlgClosed k] [CommRing D] [Algebra k D]
    [Module.Finite k D] [Module.Projective k D] (V : Over (Spec (.of D))) [IsAffine V.left]
    [Smooth V.hom] [GeometricallyConnected V.hom] :
    ConnectedSpace (affineWeilRestriction k D V).left := by
  have := affineCoordinate_smooth D V
  have : GeometricallyConnected (Spec.algebraMap D (AffineCoordinateRing D V)) := by
    rw [affineCoordinateSpecMap, MorphismProperty.cancel_left_of_respectsIso
      @GeometricallyConnected]
    infer_instance
  have hs := surjective_affine k D V
  obtain ⟨x, _⟩ := (affineWeilRestriction k D V).hom.surjective (IsLocalRing.closedPoint k)
  exact weil_connected (k := k) (D := D) (B := AffineCoordinateRing D V) x

end Langlands.Ngo.Hitchin.FrameWeil
