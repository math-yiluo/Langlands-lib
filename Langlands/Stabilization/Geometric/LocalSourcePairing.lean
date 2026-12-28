import Langlands.Stabilization.Geometric.LocalSourceMaps

/-! # Evaluation of the source compact corrections at singular arguments -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  (C : SourceCentre M) (E : H.Evaluations)

/-- All geometric arguments that factor through the compact row quotient. -/
abbrev arguments : Submodule ℂ (Dist M.tests) := E.dual ⊓ sourceGeom M

theorem finite_components (δ : arguments E) (u : (C.orbitals E).Q) :
    Function.HasFiniteSupport (fun y => C.component E ⟨δ.val, δ.property.1⟩ y u) := by
  classical
  obtain ⟨g, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
  change Function.HasFiniteSupport (fun y => δ.val (sourceComponent M y (C.values g)))
  obtain ⟨S, hs, hS⟩ := sourceGeom_support M H.param.P δ.property.2
  rw [H.parameter.supported_eq_sum hs] at hS
  have hm : δ.val ∈ ⨆ c, geometricAt M.tests (classFilter H.parameter.index c) :=
    (iSup_le fun c => iSup_le fun _ => le_iSup
      (fun c => geometricAt M.tests (classFilter H.parameter.index c)) c) hS
  refine Submodule.iSup_induction (fun c => geometricAt M.tests (classFilter H.parameter.index c))
    (motive := fun d => Function.HasFiniteSupport
      (fun y => d (sourceComponent M y (C.values g)))) hm ?_ ?_ ?_
  · intro c d hd
    apply (finite_singleton (H.height c)).subset
    intro y hy
    by_contra hn
    apply hy
    change d (sourceComponent M y (C.values g)) = 0
    rw [H.slice _ _ hd]
    simp [point, Ne.symm (show y ≠ H.height c from hn)]
  · simp [Function.HasFiniteSupport]
  · exact fun _ _ hd he => hd.add he

/-- The singular evaluation as a bilinear form on geometric arguments
and central almost compact orbital classes. -/
def form : arguments E →ₗ[ℂ] Module.Dual ℂ (C.orbitals E).Q where
  toFun δ :=
    { toFun := C.pairing E ⟨δ.val, δ.property.1⟩
      map_add' := by
        intro u v
        simp only [pairing, map_add]
        exact finsum_add_distrib (C.finite_components E δ u) (C.finite_components E δ v)
      map_smul' := by
        intro a u
        simp only [pairing, map_smul, RingHom.id_apply, smul_finsum] }
  map_add' := by
    intro δ d
    apply LinearMap.ext
    intro u
    obtain ⟨g, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
    exact finsum_add_distrib (C.finite_components E δ ((C.orbitals E).classOf g))
      (C.finite_components E d ((C.orbitals E).classOf g))
  map_smul' := by
    intro a δ
    apply LinearMap.ext
    intro u
    obtain ⟨g, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
    change (∑ᶠ y, a • δ.val (sourceComponent M y (C.values g))) =
      a • ∑ᶠ y, δ.val (sourceComponent M y (C.values g))
    rw [smul_finsum]

theorem form_ext {u v : (C.orbitals E).Q}
    (h : ∀ δ : arguments E, C.form E δ u = C.form E δ v) : u = v := by
  apply (orbitalQuotient (C.orbitals E)).2
  intro i
  exact (C.pairing_row E i u).symm.trans
    ((h ⟨E.row i, (rowArgument E i).property, row_geometric E i⟩).trans (C.pairing_row E i v))

variable {C E} {A : Type*} [AddCommGroup A] [Module ℂ A] {K : Type*}
  {R : K → SourceSpace F} {D : ∀ k, SourceLevi M (R k)} {L : SourceLevi X M}
  {I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A} {θ : A →ₗ[ℂ] C.tests}
  {ε : A →ₗ[ℂ] C.cuspidal E D} {κ : A →ₗ[ℂ] C.compactTests}

theorem Realizes.on_basis (h : C.Realizes E D L I θ ε κ) {J : Type*}
    (b : Module.Basis J ℂ (arguments E)) (f : A) (u : (C.orbitals E).Q) :
    u = (ε f).val ↔ ∀ j, C.form E (b j) u = I (b j).val f := by
  have he (δ : arguments E) : C.form E δ (ε f).val = I δ.val f :=
    (h.singular f ⟨δ.val, δ.property.1⟩ δ.property.2).2
  refine ⟨fun hu j => hu.symm ▸ he (b j), fun hv => ?_⟩
  have heq : (C.form E).flip u = (C.form E).flip (ε f).val :=
    b.ext fun i => (hv i).trans (he (b i)).symm
  exact C.form_ext E (LinearMap.congr_fun heq)

theorem Realizes.sub_correction (h : C.Realizes E D L I θ ε κ) (f : A) :
    (ε f).val = (C.orbitals E).classOf (C.includeCompact (κ f)) -
      (C.orbitals E).classOf (θ f) := eq_sub_iff_add_eq.mpr (h.corrected f)

theorem Realizes.singular_correction (h : C.Realizes E D L I θ ε κ) (f : A)
    (δ : arguments E) :
    I δ.val f = C.form E δ ((C.orbitals E).classOf (C.includeCompact (κ f))) -
      C.form E δ ((C.orbitals E).classOf (θ f)) := by
  rw [← map_sub, ← h.sub_correction f]
  exact (h.singular f ⟨δ.val, δ.property.1⟩ δ.property.2).2.symm

variable [CharZero F] {t : LocalTriplet X} {q : A →ₗ[ℂ] X.tests.Q}

/-- The two corrections in the ordinary identity have opposite signs. -/
theorem ordinary_correction (a : ComparisonInputs t L)
    (m : OrdinaryCompactModification L.L.regular A C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    {ε : A →ₗ[ℂ] C.cuspidal H.ordinary D}
    (h : C.Realizes H.ordinary D L (q.dualMap.comp (weightedDefect a)) m.correction ε κ)
    (f : A) (δ : arguments H.ordinary) :
    a.E.integral a.stable δ.val (q f) - a.invariant.integral δ.val (q f) =
      C.form H.ordinary δ ((C.orbitals H.ordinary).classOf (C.includeCompact (κ f))) -
      (C.form H.ordinary δ ((C.orbitals H.ordinary).classOf (m.θME f)) -
        C.form H.ordinary δ ((C.orbitals H.ordinary).classOf (m.θM f))) := by
  have hc := h.singular_correction f δ
  rw [OrdinaryCompactModification.correction, LinearMap.sub_apply, map_sub, map_sub] at hc
  exact hc

theorem principal_correction (S : StableInputs t L) (B : LocalSystemB X)
    (m : StableCompactModification L.L.regular A C.tests
      (fun p => (C.orbitals (H.stable S.levi)).orbital p.val))
    {ε : A →ₗ[ℂ] C.cuspidal (H.stable S.levi) D}
    (h : C.Realizes (H.stable S.levi) D L (q.dualMap.comp (S.integral B)) m.θM ε κ)
    (f : A) (δ : arguments (H.stable S.levi)) :
    S.integral B δ.val (q f) =
      C.form (H.stable S.levi) δ
        ((C.orbitals (H.stable S.levi)).classOf (C.includeCompact (κ f))) -
      C.form (H.stable S.levi) δ ((C.orbitals (H.stable S.levi)).classOf (m.θM f)) :=
  h.singular_correction f δ

end Langlands.Stabilization.Geometric.SourceCentre
