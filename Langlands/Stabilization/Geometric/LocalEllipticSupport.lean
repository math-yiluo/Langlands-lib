import Langlands.Stabilization.Geometric.LocalSourceCharacterInduction
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent
import Langlands.Endoscopy.SimultaneousTransfer.EllipticKernel
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Elliptic support of ordinary and stable almost compact orbital classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private StableLocalization.sum_row StableLocalization.same_sum from
  Langlands.Stabilization.Local.Weighted.StableLocalizationProof
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M R : SourceSpace F}
  {H : SourceHeight M} {J : SourceHeight R}

/-- Stable rows agree on geometrically conjugate regular points even
when the two transversals have been chosen independently. -/
theorem stable_row_geometric (S T : StableSource M) {p q : Regular M.α}
    (h : geometricConjugate M.α p.val q.val) :
    stableRow M.tests (sourceRows M S) p = stableRow M.tests (sourceRows M T) q := by
  let a := T.classes q
  let b : StableRepresentatives M.α p := {
    reps := a.reps
    stable := fun r hr => h.trans (a.stable r hr)
    covers := fun r hr => a.covers r (h.symm.trans hr)
    unique := a.unique }
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  erw [StableLocalization.sum_row, StableLocalization.sum_row, LinearMap.sum_apply,
    LinearMap.sum_apply]
  exact StableLocalization.same_sum S p b f

namespace SourceCentre

variable (C : SourceCentre M) (E : H.Evaluations)
  {K : Type*} {Y : K → SourceSpace F} {D : ∀ k, SourceLevi M (Y k)}

/-- The subspace vanishing at every nonelliptic regular point of the
Levi, defined independently of the choice of a family of parabolics. -/
def ellipticSupport : Submodule ℂ (C.orbitals E).Q :=
  ⨅ q : {q : Regular M.α // ¬ EllipticAt M.α q.val}, LinearMap.ker ((C.orbitals E).eval q.val)

theorem mem_ellipticSupport (u : (C.orbitals E).Q) :
    u ∈ C.ellipticSupport E ↔
      ∀ q : Regular M.α, ¬ EllipticAt M.α q.val → (C.orbitals E).eval q u = 0 := by
  simp only [ellipticSupport, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h q hq => h ⟨q,hq⟩, fun h q => h q.val q.property⟩

theorem ellipticSupport_le_cuspidal (hp : ∀ k, (D k).L.IsProper) :
    C.ellipticSupport E ≤ C.cuspidal E D := by
  intro u hu
  exact (C.mem_cuspidal E D u).mpr fun k p =>
    (C.mem_ellipticSupport E u).mp hu _ ((D k).L.not_elliptic (hp k) p.val.val)

variable [CharZero F]

theorem cuspidal_eq_ellipticSupport (cov : M.LeviCover Y D)
    (conj : ∀ (p q : Regular M.α) (g : rationalPoints M.G),
      (rationalTwist M.α).conj g p.val = q.val → ∀ x, E.row q x = 0 → E.row p x = 0) :
    C.cuspidal E D = C.ellipticSupport E := by
  apply le_antisymm _ (C.ellipticSupport_le_cuspidal E cov.proper)
  intro u hu
  obtain ⟨f,rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
  apply (C.mem_ellipticSupport E _).mpr
  intro p hp
  obtain ⟨k,r,g,hg⟩ := cov.meets leviSemisimpleDescent p hp
  exact conj p _ g hg _ ((C.mem_iff_slices E D f).mp hu k (H.height (H.parameter.index p)) r)

theorem ordinary_cuspidal_eq (H : SourceHeight M) (cov : M.LeviCover Y D)
    (coh : M.D.Coherent) (laws : RowLaws.{0}) :
    C.cuspidal H.ordinary D = C.ellipticSupport H.ordinary := by
  apply C.cuspidal_eq_ellipticSupport H.ordinary cov
  intro p q g hg x hx
  have h := Source.eval_conj coh M.d laws.conjugacy orbitalCharacter p q g hg x
  exact (mul_eq_zero.mp (h.symm.trans hx)).resolve_left (Units.ne_zero _)

theorem stable_cuspidal_eq (H : SourceHeight M) (S : StableSource M) (cov : M.LeviCover Y D) :
    C.cuspidal (H.stable S) D = C.ellipticSupport (H.stable S) := by
  apply C.cuspidal_eq_ellipticSupport (H.stable S) cov
  intro p q g hg x hx
  have h : geometricConjugate M.α p.val q.val := by
    apply (H.param.classes _ _ (M.D.model p).semisimple (M.D.model q).semisimple).mp
    rw [← hg, H.param.P.invariant]
  exact (LinearMap.congr_fun (stable_row_geometric S S h) x).trans hx

variable {C E} {B : SourceCentre R} {U : J.Evaluations} {laws : DescentLaws.{0}}
  {L : SourceLevi M R}

/-- The inducing Levi may be any proper Levi with the indicated
character and parameter data, including one outside the chosen cover. -/
theorem ellipticSupport_inducedCharacter (hp : L.L.IsProper)
    (i : Inclusion C B L) (n : ParameterInclusion L H J)
    (r : InductionRows L laws E U) (hs : Function.Surjective i.lift)
    (hc : C.Compatible E) (hb : B.Compatible U)
    {u : (C.orbitals E).Q} (hu : u ∈ C.ellipticSupport E) (d : B.characterGeom U) :
    C.extendCharacter E (r.induceCharacter i n hs hc hb d) u = 0 := by
  have h : u ∈ C.cuspidal E (fun _ : Unit => L) :=
    C.ellipticSupport_le_cuspidal E (D := fun _ : Unit => L) (fun _ => hp) hu
  exact (cuspidal_iff_inducedCharacter (fun _ : Unit => i) (fun _ => n) (fun _ => r)
    (fun _ => hs) hc (fun _ => hb) u).mp h () d

end SourceCentre
end Langlands.Stabilization.Geometric
