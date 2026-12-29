import Langlands.Stabilization.Geometric.LocalSourcePairing
import Langlands.Stabilization.Geometric.LocalInducedTransfer

/-! # Cuspidality on induced geometric arguments of the source -/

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
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  {H : SourceHeight M} {J : SourceHeight R} {D : SourceLevi M R}
  {E : H.Evaluations} {U : J.Evaluations} {laws : DescentLaws.{0}}

/-- The map of class parameters need only be identified on the common
regular domain of the two source groups. -/
structure ParameterInclusion (D : SourceLevi M R) (H : SourceHeight M) (J : SourceHeight R) where
  incl : J.param.T → H.param.T
  continuous : Continuous incl
  regular : ∀ p : D.L.regular,
    H.parameter.index (D.L.ambient p) = incl (J.parameter.index p.val)

namespace ParameterInclusion

variable (N : ParameterInclusion D H J) (laws : DescentLaws.{0})

theorem project {V : Set H.param.T} (hv : IsClopen V) (x : M.tests.Q) :
    D.constant laws (H.parameter.project hv x) =
      J.parameter.project (hv.preimage N.continuous) (D.constant laws x) := by
  classical
  apply SourceRestriction.eq_of_eval (L := D.L) R.d laws.separation
  intro p
  refine (D.eval laws p _).trans ((H.parameter.eval_project hv x (D.L.ambient p)).trans ?_)
  refine Eq.trans ?_ (J.parameter.eval_project (hv.preimage N.continuous)
    (D.constant laws x) p.val).symm
  simp only [N.regular p, mem_preimage]
  split
  · exact (D.eval laws p x).symm
  · rfl

include N in
theorem geometric {δ : Dist R.tests} (hδ : δ ∈ sourceGeom R) :
    (D.constant laws).dualMap δ ∈ sourceGeom M := by
  obtain ⟨S,hs,hS⟩ := sourceGeom_support R J.param.P hδ
  have h := transpose_supported_image H.parameter J.parameter (D.constant laws)
    N.continuous (fun {_} => N.project laws) hs hS
  rw [H.parameter.supported_eq_sum (hs.image N.incl)] at h
  have aux : ∀ c, geometricAt M.tests (classFilter H.parameter.index c) ≤ sourceGeom M := by
    intro c d hd
    have hm : d ∈ H.parameter.supported {c} := by
      rw [H.parameter.supported_eq_sum (finite_singleton c), iSup_singleton]
      exact hd
    by_cases hc : (H.param.fibre c).Nonempty
    · rw [H.supported ⟨c,hc⟩] at hm
      exact hm.1
    · rw [H.supported_empty hc hm]
      exact Submodule.zero_mem _
  exact (iSup_le fun c => iSup_le fun _ => aux c) h

end ParameterInclusion

/-- Compatibility of two choices of rows with a constant term. -/
structure InductionRows (D : SourceLevi M R) (laws : DescentLaws.{0})
    (E : H.Evaluations) (U : J.Evaluations) : Prop where
  separates : U.Separates D
  induced : ∀ p : D.L.regular,
    (D.constant laws).dualMap (U.row p.val) = E.row (D.L.ambient p)

namespace InductionRows

theorem ordinary (D : SourceLevi M R) (laws : DescentLaws.{0})
    (H : SourceHeight M) (J : SourceHeight R) :
    InductionRows D laws H.ordinary J.ordinary :=
  ⟨Evaluations.ordinary_separates D J, fun p => LinearMap.ext (D.eval laws p)⟩

theorem stable (D : SourceLevi M R) (laws : DescentLaws.{0})
    (H : SourceHeight M) (J : SourceHeight R) (S : StableSource M) (T : StableSource R) :
    InductionRows D laws (H.stable S) (J.stable T) :=
  ⟨Evaluations.stable_separates D J T, stable_induction D laws S T⟩

variable (h : InductionRows D laws E U)

include h in
theorem kill (x : M.tests.Q) (hx : ∀ p : D.L.regular, E.row (D.L.ambient p) x = 0)
    (δ : U.dual) : δ.val (D.constant laws x) = 0 := by
  apply (Submodule.mem_dualAnnihilator _).mp δ.property
  apply (Submodule.mem_iInf _).mpr
  refine h.separates _ fun p hp => ?_
  exact (LinearMap.congr_fun (h.induced ⟨p,hp⟩) x).trans (hx ⟨p,hp⟩)

/-- Induction on the full geometric domains of the two pairings. -/
def induce (N : ParameterInclusion D H J) : arguments U →ₗ[ℂ] arguments E :=
  ((D.constant laws).dualMap.comp (arguments U).subtype).codRestrict _ fun δ =>
    ⟨(Submodule.mem_dualAnnihilator _).mpr fun x hx =>
      h.kill x (fun p => (Submodule.mem_iInf _).mp hx (D.L.ambient p))
        ⟨δ.val,δ.property.1⟩,
      N.geometric laws δ.property.2⟩

end InductionRows

variable {K : Type*} {R' : K → SourceSpace F} {D' : ∀ k, SourceLevi M (R' k)}
  {J' : ∀ k, SourceHeight (R' k)} {U' : ∀ k, (J' k).Evaluations}
  (N : ∀ k, ParameterInclusion (D' k) H (J' k))
  (h : ∀ k, InductionRows (D' k) laws E (U' k)) (C : SourceCentre M)

theorem cuspidal_iff_induced (u : (C.orbitals E).Q) :
    u ∈ C.cuspidal E D' ↔
      ∀ k δ, C.form E ((h k).induce (N k) δ) u = 0 := by
  constructor
  · obtain ⟨g,rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
    intro hu k δ
    have hz := (C.mem_iff_slices E D' g).mp hu
    change (∑ᶠ y, δ.val ((D' k).constant laws (sourceComponent M y (C.values g)))) = 0
    exact finsum_eq_zero_of_forall_eq_zero fun y =>
      (h k).kill _ (hz k y) ⟨δ.val,δ.property.1⟩
  · intro hu
    apply (C.mem_cuspidal E D' u).mpr
    intro k p
    let δ : arguments (U' k) :=
      ⟨_, (rowArgument (U' k) p.val).property, row_geometric (U' k) p.val⟩
    have he : (h k).induce (N k) δ =
        (⟨_, (rowArgument E ((D' k).L.ambient p)).property,
          row_geometric E ((D' k).L.ambient p)⟩ : arguments E) :=
      Subtype.ext ((h k).induced p)
    have ht := hu k δ
    rw [he] at ht
    exact (C.pairing_row E _ u).symm.trans ht

variable {C} {A : Type*} [AddCommGroup A] [Module ℂ A] {L : SourceLevi X M}
  {I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A} {θ : A →ₗ[ℂ] C.tests}
  {ε : A →ₗ[ℂ] C.cuspidal E D'} {κ : A →ₗ[ℂ] C.compactTests}

include N h in
theorem Realizes.induced_zero (r : C.Realizes E D' L I θ ε κ)
    (k : K) (δ : arguments (U' k)) (f : A) :
    I (((D' k).constant laws).dualMap δ.val) f = 0 := by
  let d := (h k).induce (N k) δ
  exact (r.singular f ⟨d.val,d.property.1⟩ d.property.2).2.symm.trans
    ((cuspidal_iff_induced N h C (ε f).val).mp (ε f).property k δ)

end Langlands.Stabilization.Geometric.SourceCentre
