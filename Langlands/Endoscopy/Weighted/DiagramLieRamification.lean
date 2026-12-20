import Langlands.Endoscopy.Weighted.DiagramLieGalois
import Langlands.Endoscopy.Weighted.DiagramRootCover
import Langlands.Endoscopy.Weighted.LieIntegralDetection

/-! # Diagram inertia on the covering torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard CentralProjection LocalDuality Langlands.Ngo
open Langlands.LinearAlgebra.RootDatumEllipticDescent
open Ramification.Local ClassFieldTheory.Local StableOrbit
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F L : Type} [Field F] [NormedField L] [Algebra F L]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C L S}
  {U : LieTorusTwist E (L ≃ₐ[F] L)} {s : D.Y →+ Additive ℂˣ}

namespace DiagramLieGalois

variable (J : DiagramLieGalois R U s)

variable (h : DiagramFolding C) (ε : rationalPoints S.toGrp)
  (hc : HasDiagramCentralizerRoots C (R.point ε))

include h hc in
/-- Nontrivial based action rules out membership in the Weyl group of
    the neutral dual roots for any Weyl representative on the cover. -/
theorem obstruction (c : DiagramRootCover C) (hf : HasDiagramFirstRoots C (R.point ε) s)
    (σ : L ≃ₐ[F] L) (hne : J.b σ ≠ 1) (w : E.datum.weylGroup)
    (hw : ∀ y, U.original σ⁻¹ y = w.val.coweightMap y) :
    w ∉ dualRootWeyl E (J.kappa h ε hc).val :=
  C.inertia_obstruction U.original (T.dualPoint s)
    (fun k => (c.neutral_iff h hc hf R.norms R.period k).mp) (J.tr σ) (J.based σ) hne
    σ (J.lift_f σ) w hw

variable (c : DiagramRootCover C) (hf : HasDiagramFirstRoots C (R.point ε) s)

include c h hc hf in
private theorem transport {u : H.datum.Aut} (hu : u ∈ H.datum.weylGroup) :
    ∃ v ∈ dualRootWeyl E (T.dualPoint s), ∀ y,
      v.val.coweightEquiv (C.h y) = C.h (u.coweightEquiv y) := by
  induction hu using RootPairing.weylGroup.induction with
  | mem j =>
    have hm := c.mate_matches h j
    refine ⟨RootPairing.weylGroup.ofIdx E.datum (c.mate j), Subgroup.subset_closure
      ⟨c.mate j, (c.neutral_iff h hc hf R.norms R.period _).mpr ⟨j, hm⟩, rfl⟩, fun y => ?_⟩
    change E.datum.coreflection (c.mate j) (C.h y) = C.h (H.datum.coreflection j y)
    rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, hm.1, hm.2,
      map_sub, map_zsmul]
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul u v _ _ ih₁ ih₂ =>
    obtain ⟨w, hw, hw'⟩ := ih₁
    obtain ⟨z, hz, hz'⟩ := ih₂
    refine ⟨w * z, mul_mem hw hz, fun y => ?_⟩
    change z.val.coweightEquiv (w.val.coweightEquiv (C.h y)) =
      C.h (v.coweightEquiv (u.coweightEquiv y))
    rw [hw', hz']

include c hf in
/-- The test on the barred based action is equivalent to membership
    in the reflection subgroup of the neutral dual roots. -/
theorem barred_eq_one_iff (σ : L ≃ₐ[F] L) (w : E.datum.weylGroup)
    (hw : ∀ y, U.original σ⁻¹ y = w.val.coweightMap y) :
    J.b σ = 1 ↔ w ∈ dualRootWeyl E (J.kappa h ε hc).val := by
  refine ⟨fun he => ?_, fun hm => Classical.byContradiction fun hn =>
    J.obstruction h ε hc c hf σ hn w hw hm⟩
  obtain ⟨v, hv, hv'⟩ := transport h ε hc c hf (J.tr σ).wH.property
  have e : w = v := by
    apply Subtype.ext
    apply RootPairing.Equiv.coweightHom_injective E.datum
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro z
    obtain ⟨y, rfl⟩ := C.h.surjective z
    change w.val.coweightMap (C.h y) = v.val.coweightEquiv (C.h y)
    have hy := (J.tr σ).endoscopic ((J.tr σ).wH.val.coweightEquiv y)
    have hm := (congrArg ((J.tr σ).wH.val * ·) he).trans (mul_one _)
    rw [hm, LinearEquiv.symm_apply_apply, J.lift_f] at hy
    rw [hv', ← hw, ← T.inj_f hy, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact e.symm ▸ hv

variable [ValuativeRel F] [TopologicalSpace F] (O : LocalField.TopologicalData F L)

/-- Restriction of the barred endoscopic based action to inertia. -/
def barredInertia (J : DiagramLieGalois R U s) (O : LocalField.TopologicalData F L) :
    inertia O F →* H.datum.Aut :=
  J.b.comp (inertia O F).subtype

theorem barredInertia_ne_one_iff :
    J.barredInertia O ≠ 1 ↔ ∃ σ : inertia O F, J.b σ.val ≠ 1 := by
  rw [Ne, MonoidHom.ext_iff, not_forall]
  rfl

variable [IsGalois F L] {K : Type} [Field K] [Algebra F K] [Algebra L K]
  [IsScalarTower F L K] [IsAlgClosed K]
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {S₀ V : Type*} [Group S₀] [MulDistribMulAction (K ≃ₐ[F] K) S₀]
  [MulAction (K ≃ₐ[F] K) V] [MulAction S₀ V] [SMulDistribClass (K ≃ₐ[F] K) S₀ V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S₀ x (affinePoints T₀.toGrp (CommAlgCat.of F K))}
  {hz : Subgroup.center S₀ ≤ isotropy S₀ x}
  (Z : LieMatchingChart T₀ U d hz) (hpin : ∀ σ : inertia O F, U.pin σ.val = 1)

include c hf in
/-- Ramification of the barred datum agrees with ramification computed
    from the matching torus and the restricted parameter, for any base. -/
theorem basedInertia_ne_one_iff (r : (kappaRootDatum E (J.kappa h ε hc).val).Base) :
    Z.basedInertia O hpin (J.kappa h ε hc) r ≠ 1 ↔ J.barredInertia O ≠ 1 := by
  rw [J.barredInertia_ne_one_iff, LieMatchingChart.basedInertia, lieBasedAction_ne_one_iff]
  exact exists_congr fun σ => not_congr
    (J.barred_eq_one_iff h ε hc c hf σ.val _ ((Z.matching O hpin).original σ)).symm

end DiagramLieGalois
end Langlands.Endoscopy.Weighted
