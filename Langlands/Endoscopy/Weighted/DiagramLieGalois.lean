import Langlands.Endoscopy.Weighted.DiagramFolding
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof
import Langlands.Endoscopy.Weighted.LieMatchingDual

/-! # The Galois action and restricted dual point of a matching diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard CentralProjection LocalDuality Langlands.Ngo
open Langlands.LinearAlgebra.RootDatumEllipticDescent
open scoped _root_.CategoryTheory.MonObj

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F L : Type} [Field F] [NormedField L] [Algebra F L]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C L S}
  {U : LieTorusTwist E (L ≃ₐ[F] L)} {s : D.Y →+ Additive ℂˣ}

/-- Galois actions, torus identifications and the central and coboundary
terms for the transfer parameter in the original torus. -/
structure DiagramLieGalois (R : DiagramRootChart C L S) (U : LieTorusTwist E (L ≃ₐ[F] L))
    (s : D.Y →+ Additive ℂˣ) where
  a₁ : (L ≃ₐ[F] L) →* A.datum.Aut
  a₂ : (L ≃ₐ[F] L) →* B.datum.Aut
  d : (L ≃ₐ[F] L) →* D'.datum.Aut
  b : (L ≃ₐ[F] L) →* H.datum.Aut
  g : (L ≃ₐ[F] L) →* G.datum.Aut
  based : ∀ σ, b σ ∈ basedAutomorphisms H.datum H.base
  tr : ∀ σ, DiagramTransport C (a₁ σ) (a₂ σ) (d σ) (b σ) (g σ)
  ambient : (L ≃ₐ[F] L) →* D.datum.Aut
  lift : ∀ σ y, (tr σ).lift y = (ambient σ).coweightEquiv.symm y
  quotient : ∀ σ χ,
    R.coord.symm (characterLattice.galoisRepresentation F L S σ (R.coord χ)) =
      ((tr σ).w'.val * d σ).weightEquiv χ
  cover : ∀ σ y, C.e (U.original σ y) = R.act σ (C.e y)
  α : (L ≃ₐ[F] L) → D.Y →+ Additive ℂˣ
  t : (L ≃ₐ[F] L) → D.Y →+ Additive ℂˣ
  central : ∀ σ y, y ∈ corootLattice D → α σ y = 0
  parameter : ∀ σ y, s y = α σ y + (t σ y - t σ (diagramTwist (D := D) T.θ y)) +
    s ((tr σ).lift y)

namespace DiagramLieGalois

variable (J : DiagramLieGalois R U s)

/-- The action in the character chart is compatible with transport in
    the original torus. The projection detects equality on fixed points. -/
theorem fixed (σ : L ≃ₐ[F] L) (y : G.Y) : (J.tr σ).lift (C.g y) = C.g (R.act σ y) := by
  apply DiagramIsogeny.π_injOn_fixed T
  · rw [(J.tr σ).fixed]
    exact (C.fixed _).mp ⟨_, rfl⟩
  · exact (C.fixed _).mp ⟨_, rfl⟩
  rw [(J.tr σ).quotient, LinearEquiv.symm_apply_eq]
  apply D'.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  have h := R.dual σ χ (R.act σ y)
  rw [J.quotient, RootPairing.Equiv.toLinearMap_weightEquiv, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
  exact h.symm

include J in
/-- Galois conjugation preserves the set of restricted roots. -/
theorem restriction (σ : L ≃ₐ[F] L) (α : D.I) :
    ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y := by
  obtain ⟨β, rfl⟩ := (J.ambient σ).indexEquiv.surjective α
  refine ⟨β, fun y => ?_⟩
  change D.datum.root' _ (C.g (R.act σ y)) = D.datum.root' β (C.g y)
  rw [← J.fixed, J.lift, RootPairing.Equiv.root'_coweightEquiv]

theorem lift_f (σ : L ≃ₐ[F] L) (y : E.Y) :
    (J.tr σ).lift (T.f y) = T.f (U.original σ y) := by
  rw [← C.lift, J.fixed, ← J.cover, C.lift]

variable (h : DiagramFolding C) (ε : rationalPoints S.toGrp)
  (hc : HasDiagramCentralizerRoots C (R.point ε))

/-- Restriction of the transfer parameter to the covering torus,
    with invariance for the matching action. -/
def kappa (J : DiagramLieGalois R U s) (h : DiagramFolding C) (ε : rationalPoints S.toGrp)
    (hc : HasDiagramCentralizerRoots C (R.point ε)) : fixedDual U.original :=
  ⟨T.dualPoint s, C.dualPoint_fixed s (h.coroot_mem (R := R) ε hc) U.original
    (fun σ => (J.tr σ).lift) J.lift_f J.α J.t J.central J.parameter⟩

end DiagramLieGalois
end Langlands.Endoscopy.Weighted
