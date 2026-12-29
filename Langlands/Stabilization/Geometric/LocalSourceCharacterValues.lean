import Langlands.Stabilization.Geometric.LocalSourceCharacter
import Langlands.Stabilization.Geometric.LocalSourceHeightMaps

/-! # Weighted identities on the projected geometric distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  {G : SourceCentre X} {C : SourceCentre M} {E : H.Evaluations}
  {K : Type*} {R : K → SourceSpace F} {D : ∀ k, SourceLevi M (R k)} {L : SourceLevi X M}

namespace Realizes

variable {A : Type*} [AddCommGroup A] [Module ℂ A]
  {I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A} {θ : A →ₗ[ℂ] C.tests}
  {ε : A →ₗ[ℂ] C.cuspidal E D} {κ : A →ₗ[ℂ] C.compactTests}

theorem ker_le (h : C.Realizes E D L I θ ε κ) :
    LinearMap.ker (C.projectCharacter E) ≤ LinearMap.ker (I.comp (arguments E).subtype) := by
  intro δ hδ
  apply LinearMap.ext
  intro f
  have he : C.form E δ (ε f).val = I δ.val f :=
    (h.singular f ⟨δ.val, δ.property.1⟩ δ.property.2).2
  rw [C.form_eq_zero E hδ] at he
  exact he.symm

/-- Descend the weighted functional on geometric arguments along projection
to the prescribed central character. -/
def descend (h : C.Realizes E D L I θ ε κ) :
    C.characterGeom E →ₗ[ℂ] Module.Dual ℂ A :=
  ((LinearMap.ker (C.projectCharacter E)).liftQ (I.comp (arguments E).subtype) h.ker_le).comp
    (C.projectCharacter E).quotKerEquivRange.symm.toLinearMap

theorem descend_project (h : C.Realizes E D L I θ ε κ) (δ : arguments E) :
    h.descend ((C.projectCharacter E).rangeRestrict δ) = I δ.val := by
  let q := C.projectCharacter E
  change (LinearMap.ker q).liftQ (I.comp (arguments E).subtype) h.ker_le
    (q.quotKerEquivRange.symm ⟨q δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem character_value (h : C.Realizes E D L I θ ε κ) (d : C.characterGeom E) (f : A) :
    C.extendCharacter E d (ε f).val = h.descend d f := by
  obtain ⟨δ, rfl⟩ := LinearMap.range_eq_top.mp (C.projectCharacter E).range_rangeRestrict d
  rw [h.descend_project, C.extendCharacter_project]
  exact (h.singular f ⟨δ.val, δ.property.1⟩ δ.property.2).2

theorem character_basis (h : C.Realizes E D L I θ ε κ) {J : Type*}
    (b : Module.Basis J ℂ (C.characterGeom E)) (f : A) (u : (C.orbitals E).Q) :
    u = (ε f).val ↔ ∀ j, C.extendCharacter E (b j) u = h.descend (b j) f := by
  refine ⟨fun hu j => hu.symm ▸ h.character_value (b j) f, fun hv => ?_⟩
  have he : (C.extendCharacter E).flip u = (C.extendCharacter E).flip (ε f).val :=
    b.ext fun i => (hv i).trans (h.character_value (b i) f).symm
  exact C.character_ext E (LinearMap.congr_fun he)

theorem character_correction (h : C.Realizes E D L I θ ε κ) (d : C.characterGeom E) (f : A) :
    h.descend d f = d.val (κ f) - C.extendCharacter E d ((C.orbitals E).classOf (θ f)) := by
  rw [← h.character_value d f, h.sub_correction f, map_sub, C.extendCharacter_compact]

end Realizes

theorem projected_sub (A : Submodule ℂ G.compactTests) (L : SourceLevi X M) (H : SourceHeight M)
    (I J : Dist M.tests →ₗ[ℂ] Dist X.tests) {δ : Dist M.tests} (hd : δ ∈ sourceGeom M) :
    G.projected H L A (I - J) δ = G.projected H L A I δ - G.projected H L A J δ := by
  rw [projected, projected, projected, H.byHeight_apply (A := A) _ hd,
    H.byHeight_apply (A := A) _ hd, H.byHeight_apply (A := A) _ hd,
    ← finsum_sub_distrib (H.finite_rows (A := A) (G.projectedRow L A I) hd)
      (H.finite_rows (A := A) (G.projectedRow L A J) hd)]
  rfl

variable [CharZero F] {Z J : Type} {T : TranslatedUnipotent X Z J}
  {t : LocalTriplet X}

section Ordinary

variable {a : ComparisonInputs t L}
  {m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
    (fun p => (C.orbitals H.ordinary).orbital p.val)}
  {ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary D}
  {κ : G.zeroTests T →ₗ[ℂ] C.compactTests}

/-- Evaluate on any lift of the character distribution, using the same
lift for both terms of the difference. -/
theorem Realizes.ordinary_lift
    (h : C.Realizes (A := G.zeroTests T) H.ordinary D L
      (G.ordinaryValue H T a) m.correction ε κ)
    (d : C.characterGeom H.ordinary) (δ : arguments H.ordinary)
    (hd : (C.projectCharacter H.ordinary).rangeRestrict δ = d) (f : G.zeroTests T) :
    C.extendCharacter H.ordinary d (ε f).val =
      G.projected H L (G.zeroTests T) (a.E.integral a.stable) δ.val f -
      G.projected H L (G.zeroTests T) a.invariant.integral δ.val f := by
  subst d
  rw [h.character_value, h.descend_project, ordinaryValue, weightedDefect,
    projected_sub _ _ _ _ _ δ.property.2]
  rfl

theorem Realizes.ordinary_character_correction
    (h : C.Realizes (A := G.zeroTests T) H.ordinary D L
      (G.ordinaryValue H T a) m.correction ε κ)
    (d : C.characterGeom H.ordinary) (f : G.zeroTests T) :
    C.extendCharacter H.ordinary d (ε f).val = d.val (κ f) -
      (C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θME f)) -
        C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θM f))) := by
  rw [h.character_value, h.character_correction, OrdinaryCompactModification.correction,
    LinearMap.sub_apply]
  erw [map_sub (C.orbitals H.ordinary).classOf, map_sub (C.extendCharacter H.ordinary d)]

end Ordinary

section Principal

variable {S : StableInputs t L} {B : LocalSystemB X}
  {m : StableCompactModification L.L.regular (G.unsZeroTests T S.ambient) C.tests
    (fun p => (C.orbitals (H.stable S.levi)).orbital p.val)}
  {ε : G.unsZeroTests T S.ambient →ₗ[ℂ] C.cuspidal (H.stable S.levi) D}
  {κ : G.unsZeroTests T S.ambient →ₗ[ℂ] C.compactTests}

theorem Realizes.principal_lift
    (h : C.Realizes (A := G.unsZeroTests T S.ambient) (H.stable S.levi) D L
      (G.principalValue H T S B) m.θM ε κ)
    (d : C.characterGeom (H.stable S.levi)) (δ : arguments (H.stable S.levi))
    (hd : (C.projectCharacter (H.stable S.levi)).rangeRestrict δ = d)
    (f : G.unsZeroTests T S.ambient) :
    C.extendCharacter (H.stable S.levi) d (ε f).val =
      ∑ᶠ y, S.integral B (restrictHeight M y δ.val) (G.sliceClass (leviHeight L.L y) f.val) := by
  subst d
  rw [h.character_value, h.descend_project, principalValue,
    G.projected_apply H L _ _ f δ.property.2]

theorem Realizes.principal_character_correction
    (h : C.Realizes (A := G.unsZeroTests T S.ambient) (H.stable S.levi) D L
      (G.principalValue H T S B) m.θM ε κ)
    (d : C.characterGeom (H.stable S.levi)) (f : G.unsZeroTests T S.ambient) :
    C.extendCharacter (H.stable S.levi) d (ε f).val = d.val (κ f) -
      C.extendCharacter (H.stable S.levi) d ((C.orbitals (H.stable S.levi)).classOf (m.θM f)) :=
  (h.character_value d f).trans (h.character_correction d f)

end Principal

end Langlands.Stabilization.Geometric.SourceCentre
