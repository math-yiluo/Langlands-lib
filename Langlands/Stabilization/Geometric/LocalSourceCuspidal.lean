import Langlands.Stabilization.Geometric.LocalSourceEpsilon
import Langlands.Stabilization.Geometric.LocalSourceInduction

/-! # Cuspidal almost compact classes on the source Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  (C : SourceCentre M) (E : H.Evaluations)
  {K : Type*} {R : K → SourceSpace F} (D : ∀ k, SourceLevi M (R k))

/-- Vanishing of all the rows obtained by regular induction along the
specified Levi inclusions. -/
def cuspidal : Submodule ℂ (C.orbitals E).Q :=
  ⨅ k, ⨅ p : (D k).L.regular, LinearMap.ker ((C.orbitals E).eval ((D k).L.ambient p))

theorem mem_cuspidal (u : (C.orbitals E).Q) : u ∈ C.cuspidal E D ↔
    ∀ k (p : (D k).L.regular), (C.orbitals E).eval ((D k).L.ambient p) u = 0 := by
  simp only [cuspidal, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_iff_slices (g : C.tests) :
    (C.orbitals E).classOf g ∈ C.cuspidal E D ↔
      ∀ k y (p : (D k).L.regular),
        E.row ((D k).L.ambient p) (sourceComponent M y (C.values g)) = 0 := by
  rw [C.mem_cuspidal]
  constructor
  · intro h k y p
    let i := (D k).L.ambient p
    have hz : E.eval i (C.values g) = 0 := h k p
    exact (E.eval_component i _ y).trans (by rw [hz, mul_zero])
  · intro h k p
    exact h k (H.height (H.parameter.index ((D k).L.ambient p))) p

section Constants

variable [CharZero F] (laws : DescentLaws.{0})

theorem ordinary_iff_constant (H : SourceHeight M) (g : C.tests) :
    (C.orbitals H.ordinary).classOf g ∈ C.cuspidal H.ordinary D ↔
      ∀ k y, (D k).constant laws (sourceComponent M y (C.values g)) = 0 := by
  rw [C.mem_iff_slices]
  constructor
  · intro h k y
    apply SourceRestriction.eq_of_eval (L := (D k).L) (R k).d laws.separation
    intro p
    rw [map_zero]
    exact ((D k).eval laws p _).trans (h k y p)
  · intro h k y p
    refine ((D k).eval laws p _).symm.trans ?_
    rw [h, map_zero]

theorem stable_iff_constant (H : SourceHeight M) (S : StableSource M)
    (T : ∀ k, StableSource (R k)) (g : C.tests) :
    (C.orbitals (H.stable S)).classOf g ∈ C.cuspidal (H.stable S) D ↔
      ∀ k y, (D k).constant laws (sourceComponent M y (C.values g)) ∈
        stableKernel (R k).tests (sourceRows (R k) (T k)) := by
  rw [C.mem_iff_slices]
  constructor
  · intro h k y
    refine Equisingular.stable_detect (D k) (T k) _ fun i hi => ?_
    exact (LinearMap.congr_fun (stable_induction (D k) laws S (T k) ⟨i, hi⟩) _).trans
      (h k y ⟨i, hi⟩)
  · intro h k y p
    exact (LinearMap.congr_fun (stable_induction (D k) laws S (T k) p)
      (sourceComponent M y (C.values g))).symm.trans ((Submodule.mem_iInf _).mp (h k y) p.val)

end Constants

variable {A : Type*} [AddCommGroup A] [Module ℂ A] (L : SourceLevi X M)
  (I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A) (θ : A →ₗ[ℂ] C.tests)
  {T : Set (HeightImage M.α)}

/-- Vanishing on induced arguments of the prescribed distribution family
gives a cuspidal linear representative with the full geometric pairing. -/
theorem exists_cuspidal (h : C.Compatible E) (sep : E.Separates L)
    (t : HeightSection (twistedHeight M.α) C.Z T) (hg : E.Germs L I)
    (bound : C.SectionBound E L I θ T)
    (he : ∀ f, C.RegularData L.L.regular (fun p => I (E.row p) f))
    (zero : ∀ f k (p : (D k).L.regular), I (E.row ((D k).L.ambient p)) f = 0) :
    ∃ (ε : A →ₗ[ℂ] C.cuspidal E D) (k : A →ₗ[ℂ] C.compactTests),
      (∀ f, (ε f).val + (C.orbitals E).classOf (θ f) =
        (C.orbitals E).classOf (C.includeCompact (k f))) ∧
      (∀ f (u : (C.orbitals E).Q), u = (ε f).val ↔
        ∀ p ∈ L.L.regular, (C.orbitals E).eval p u = I (E.row p) f) ∧
      ∀ f (δ : E.dual), δ.val ∈ sourceGeom M →
        Function.HasFiniteSupport (fun y => C.component E δ y (ε f).val) ∧
          C.pairing E δ (ε f).val = I δ.val f := by
  obtain ⟨e, k, add, reg, pair⟩ := C.exists_epsilon E L I θ h sep t hg bound he
  have hc (f : A) : e f ∈ C.cuspidal E D := by
    refine (C.mem_cuspidal E D _).mpr fun j p => ?_
    let i := (D j).L.ambient p
    exact (C.pairing_row E i (e f)).symm.trans
      ((pair f (rowArgument E i) (row_geometric E i)).2.trans (zero f j p))
  exact ⟨e.codRestrict _ hc, k, add, reg, pair⟩

end Langlands.Stabilization.Geometric.SourceCentre
