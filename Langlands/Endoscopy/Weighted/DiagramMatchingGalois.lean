import Langlands.Endoscopy.Weighted.DiagramParameterNorm
import Langlands.Endoscopy.Weighted.LiePinnedAction
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Galois comparison from the matching morphism of tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard CentralProjection LocalDuality Langlands.Ngo
open Langlands.LinearAlgebra.RootDatumEllipticDescent DiagramParameter
open scoped _root_.CategoryTheory.MonObj

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F L : Type} [Field F] [NormedField L] [Algebra F L] [IsGalois F L]
  {S T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : LieTorusTwist E (L ≃ₐ[F] L)}

/-- Realization of the composite from the covering torus to the quotient
    by a morphism over the ground field, in the two splitting charts. -/
structure DiagramMatchingTori (R : DiagramRootChart C L S) (Z : U.Coordinates T₀) where
  f : T₀ ⟶ S
  pairing : ∀ χ y, latticePairing _ (R.coord χ)
    ((Z.ident y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T₀)) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F L)).map f) =
    D'.datum.toLinearMap χ (T.π (T.f y))

namespace DiagramMatchingTori

variable {R : DiagramRootChart C L S} {Z : U.Coordinates T₀} (B₀ : DiagramMatchingTori R Z)

include B₀ in
omit [IsGalois F L] in
/-- The rational torus morphism forces compatibility on the cover,
    including in the presence of a finite isogeny kernel. -/
theorem cover (σ : L ≃ₐ[F] L) (y : E.Y) : C.e (U.original σ y) = R.act σ (C.e y) := by
  apply C.inj_g
  apply DiagramIsogeny.π_injOn_fixed T
  · exact (C.fixed _).mp ⟨_, rfl⟩
  · exact (C.fixed _).mp ⟨_, rfl⟩
  apply D'.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change D'.datum.toLinearMap χ _ = D'.datum.toLinearMap χ _
  have hd := R.dual σ⁻¹ χ (C.e y)
  rw [inv_inv, C.lift] at hd
  rw [C.lift, ← hd, ← B₀.pairing, ← B₀.pairing, AddEquiv.apply_symm_apply, Z.transport]
  change latticePairing _ _ (cocharacterLattice.galoisRepresentation F L T₀ σ (Z.ident y) ≫ _) = _
  exact (congrArg (latticePairing _ (R.coord χ))
    (cocharacterLattice.galoisRepresentation_postcompose F L B₀.f σ (Z.ident y)).symm).trans
    (latticePairing_galoisRepresentation_right F L S σ (R.coord χ)
      (Z.ident y ≫ (CommGroupScheme.baseChange (algebraBaseMap F L)).map B₀.f))

omit [IsGalois F L] in
/-- On the first torus one can check the action just on cocharacters
    coming from the connected fixed torus. -/
theorem quotient (σ : L ≃ₐ[F] L) {a₁ : A.datum.Aut} {a₂ : B.datum.Aut}
    {d : D'.datum.Aut} {b : H.datum.Aut} {g : G.datum.Aut}
    (r : DiagramTransport C a₁ a₂ d b g) (hf : ∀ z, r.lift (C.g z) = C.g (R.act σ z))
    (χ : D'.X) : R.coord.symm (characterLattice.galoisRepresentation F L S σ (R.coord χ)) =
      (r.w'.val * d).weightEquiv χ := by
  apply C.character_ext
  intro y
  have he := r.quotient (C.g (R.act σ⁻¹ y))
  rw [hf, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    LinearEquiv.eq_symm_apply] at he
  rw [R.dual, RootPairing.Equiv.toLinearMap_weightEquiv, he]

/-- Diagram transport for the pinned vertices and the ambient torus.
    Only the action on the fixed torus and simple norms is compared. -/
structure Actions (R : DiagramRootChart C L S) (s : D.Y →+ Additive ℂˣ) where
  a₁ : (L ≃ₐ[F] L) →* A.datum.Aut
  a₂ : (L ≃ₐ[F] L) →* B.datum.Aut
  d : (L ≃ₐ[F] L) →* D'.datum.Aut
  b : (L ≃ₐ[F] L) →* H.datum.Aut
  g : (L ≃ₐ[F] L) →* G.datum.Aut
  based : ∀ σ, b σ ∈ basedAutomorphisms H.datum H.base
  tr : ∀ σ, DiagramTransport C (a₁ σ) (a₂ σ) (d σ) (b σ) (g σ)
  ambient : (L ≃ₐ[F] L) →* D.datum.Aut
  lift : ∀ σ y, (tr σ).lift y = (ambient σ).coweightEquiv.symm y
  fixed : ∀ σ z, (tr σ).lift (C.g z) = C.g (R.act σ z)
  twist : T.θ.indexEquiv '' D.simple = D.simple
  norms : ∀ σ i, i ∈ D.simple → s (orbitSum (D := D) T.θ i) =
    s ((ambient σ).coweightEquiv.symm (orbitSum (D := D) T.θ i))

variable {s : D.Y →+ Additive ℂˣ} (J : Actions R s)

/-- Construction of both action comparisons and both parameter corrections. -/
def galois : DiagramLieGalois R U s := by
  have h (σ : L ≃ₐ[F] L) := (norm_iff (D := D) T.θ s (s.comp (J.tr σ).lift.toAddMonoidHom)
    J.twist).mp (fun i hi => (J.norms σ i hi).trans (congrArg s (J.lift σ _).symm))
  choose α t hc hp using h
  exact {
    a₁ := J.a₁
    a₂ := J.a₂
    d := J.d
    b := J.b
    g := J.g
    based := J.based
    tr := J.tr
    ambient := J.ambient
    lift := J.lift
    quotient σ := quotient σ (J.tr σ) (J.fixed σ)
    cover := B₀.cover
    α := α
    t := t
    central := hc
    parameter := hp }

end DiagramMatchingTori
end Langlands.Endoscopy.Weighted
