import Langlands.Endoscopy.Weighted.DiagonalResidue
import Langlands.AlgebraicGeometry.SmoothDomainStalksProof
import Langlands.AlgebraicGeometry.ConnectedLocallyNoetherianDomainStalksIntegralProof
import Langlands.AlgebraicGeometry.DvrAffineReducedFibre.TotalFractions
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! # The descended diagonal curve and its closed points -/

noncomputable section
open AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)

/-- The descended affine chart is integral over an algebraically closed field. -/
theorem isDomain_over (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L] :
    IsDomain (L ⊗[k] P.rationalPatch s) := by
  let B := L ⊗[k] P.rationalPatch s
  have := P.smooth s
  have : Algebra.Smooth L B := inferInstanceAs (Algebra.Smooth L (L ⊗[k] P.rationalPatch s))
  let f := Spec.algebraMap L B
  have hf : Smooth f := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  apply (affine_isIntegral_iff (CommRingCat.of B)).mp
  exact Langlands.AlgebraicGeometry.connectedLocallyNoetherianDomainStalksIntegral
    _ (LocallyOfFiniteType.isLocallyNoetherian f) (P.connected_over s L)
    (Langlands.AlgebraicGeometry.smoothDomainStalks L _ f hf)

omit [Finite k] in
private theorem dedekind_of_geometric_domain {A : Type u} [CommRing A] [Algebra k A]
    (hs : Algebra.Smooth k A) (hd' : IsDomain (AlgebraicClosure k ⊗[k] A))
    {f : k[X] →ₐ[k] A} (hf : f.Finite) : IsDedekindDomain A := by
  let i : A →ₐ[k] AlgebraicClosure k ⊗[k] A := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k (AlgebraicClosure k)).injective
  have hd : IsDomain A := Function.Injective.isDomain i hinj
  have hi := Langlands.AlgebraicGeometry.DvrAffineReducedFibre.isIntegrallyClosed_of_smooth_over_field k A
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite k[X] A := hf
  have hn : IsNoetherianRing A := isNoetherian_of_tower k[X] inferInstance
  have hh := Ring.DimensionLEOne.of_isIntegral k[X] A
  exact { hd, hn, hh, hi with }

instance isDedekindDomain : IsDedekindDomain (P.rationalPatch s) :=
  dedekind_of_geometric_domain (P.smooth s) (P.isDomain_over s (AlgebraicClosure k))
    (P.finite_project s)

theorem parameter_ne_zero : P.parameter s ≠ 0 := by
  rw [← project_X, map_ne_zero_iff _ (P.injective_project s)]
  exact X_ne_zero

namespace FibrePoint
variable {P s} (o : P.FibrePoint s)

/-- The closed point on the descended chart underlying a split branch. -/
def place : Ideal (P.rationalPatch s) := RingHom.ker o.residue

omit [NeZero n] in
theorem parameter_mem_place : P.parameter s ∈ o.place := o.property

theorem place_ne_bot : o.place ≠ ⊥ := by
  intro h
  exact P.parameter_ne_zero s (Ideal.mem_bot.mp (h ▸ o.parameter_mem_place))

instance place_isMaximal : o.place.IsMaximal :=
  (show o.place.IsPrime from RingHom.ker_isPrime _).isMaximal o.place_ne_bot

variable {o}

/-- A free orbit gives a closed point with the full splitting field as residue field. -/
def Free.residueEquiv (ho : o.Free) : (P.rationalPatch s ⧸ o.place) ≃ₐ[k] K :=
  Ideal.quotientKerAlgEquivOfSurjective ho.residue_surjective

@[simp] theorem Free.residueEquiv_mk (ho : o.Free) (x : P.rationalPatch s) :
    ho.residueEquiv (Ideal.Quotient.mk o.place x) = o.residue x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ _

end FibrePoint
end Langlands.Endoscopy.Weighted.DiagonalPencil
