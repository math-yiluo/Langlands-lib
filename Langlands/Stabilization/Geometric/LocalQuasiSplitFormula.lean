import Langlands.Stabilization.Geometric.LocalProjectedTransfer
import Langlands.Stabilization.Geometric.LocalAuxiliaryFormula

/-! # The full quasi-split ordinary formula at fixed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {G : SourceCentre X}
  {C : SourceCentre M} {H : SourceHeight M} {L : SourceLevi X M}
  {A : Submodule ℂ G.compactTests}

def characterRow (C : SourceCentre M) (E : H.Evaluations) (p : Regular M.α) :
    C.characterGeom E :=
  (C.projectCharacter E).rangeRestrict ⟨_, (rowArgument E p).property, row_geometric E p⟩

variable [CharZero F] {a : InvariantInputs L} {e : Inclusion G C L}
  (r : e.RecursionTranslation a)

def Inclusion.RecursionTranslation.integral (r : e.RecursionTranslation a)
    (H : SourceHeight M) (A : Submodule ℂ G.compactTests) :
    C.characterGeom H.ordinary →ₗ[ℂ] Module.Dual ℂ A :=
  characterIntegral (r.translates.ker_le H A)

theorem Inclusion.RecursionTranslation.integral_row (H : SourceHeight M)
    (A : Submodule ℂ G.compactTests) (p : Regular M.α) (f : A) :
    r.integral H A (C.characterRow H.ordinary p) f =
      a.integral (M.tests.eval p) (G.inputAt L p f.val) := by
  rw [integral, characterRow, characterIntegral_project]
  exact G.projected_regular H L A a.integral H.ordinary f p

variable {Δ : Type*} (hq : IsQuasiSplit X.G)
  (b : Module.Basis Δ ℂ (C.characterGeom H.ordinary)) (R : Δ → Module.Dual ℂ A)

/-- The distinguished residual in the quasi-split prescription, with
proper ambient sum `R` in the full extended basis `b`. -/
def distinguishedResidual (_hq : IsQuasiSplit X.G)
    (b : Module.Basis Δ ℂ (C.characterGeom H.ordinary)) (R : Δ → Module.Dual ℂ A)
    (j : Δ) : Module.Dual ℂ A :=
  r.integral H A (b j) - R j

/-- Invert the full extended prescription, including its residual. -/
def fullEndoscopic : C.characterGeom H.ordinary →ₗ[ℂ] Module.Dual ℂ A :=
  b.constr ℂ (fun j => R j + distinguishedResidual r hq b R j)

theorem fullEndoscopic_eq : fullEndoscopic r hq b R = r.integral H A := by
  refine b.ext fun j => ?_
  rw [fullEndoscopic, Module.Basis.constr_basis, distinguishedResidual, add_sub_cancel]

theorem fullEndoscopic_project (δ : arguments H.ordinary) :
    fullEndoscopic r hq b R ((C.projectCharacter H.ordinary).rangeRestrict δ) =
      G.projected H L A a.integral δ.val := by
  rw [fullEndoscopic_eq]
  exact characterIntegral_project _ δ

theorem distinguishedResidual_unique (U : Δ → Module.Dual ℂ A)
    (eqs : ∀ j, R j + U j = r.integral H A (b j)) :
    U = distinguishedResidual r hq b R := by
  funext j
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (eqs j))

variable {Z J : Type} (T : TranslatedUnipotent X Z J)
  {K : Type*} {Y : K → SourceSpace F} (D : ∀ k, SourceLevi M (Y k))
  (R' : Δ → Module.Dual ℂ (G.zeroTests T))

section Transfer

open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary

variable {B B' : Type} [AddCommGroup B] [AddCommGroup B']
  {l : LocalWeightedDatum M (WeilAt F)} {H' : AuxiliaryHeight l.Y B} {Z' : FullCentre l.Y}
  (π : AuxiliaryProjection L G l H' Z') {A' : AmbientTransfers X l} {n : ℕ}
  (data : ArthurIndividualData A' n)
  {IE U : stableGeom l.Y →ₗ[ℂ] Dist X.tests}
  (eqs : data.Equations a.integral IE U)

include eqs in
theorem Inclusion.RecursionTranslation.individual (δ : stableGeom l.Y) :
    r.integral π.source (G.zeroTests T)
      ((C.projectCharacter π.source.ordinary).rangeRestrict (π.transferArgument δ)) =
      H'.byStableHeight (π.input T) data.properSum δ + H'.byStableHeight (π.input T) U δ := by
  refine H'.induction_fibre (fun d => r.integral π.source (G.zeroTests T)
    ((C.projectCharacter π.source.ordinary).rangeRestrict (π.transferArgument d)) =
      H'.byStableHeight (π.input T) data.properSum d + H'.byStableHeight (π.input T) U d)
    δ ?_ (by simp) ?_
  · intro c d hd
    apply LinearMap.ext
    intro f
    rw [integral, characterIntegral_project, LinearMap.add_apply,
      H'.byStableHeight_fibre _ _ d hd, H'.byStableHeight_fibre _ _ d hd,
      ← LinearMap.add_apply, ← (eqs d).1, (eqs d).2]
    change G.projected π.source L (G.zeroTests T) a.integral (l.transfer.dualMap d.val) f = _
    have hm := π.transfer_fibre c hd
    by_cases hc : (π.source.param.fibre (π.transfer.norm c)).Nonempty
    · rw [π.source.supported ⟨_,hc⟩] at hm
      rw [G.projected_fibre π.source L (G.zeroTests T) a.integral f ⟨_,hc⟩ hm]
      change _ = a.integral _ (G.sliceClass (leviHeight L.L (π.project (H'.height c))) f.val)
      rw [π.norm_height]
    · rw [π.source.supported_empty hc hm]
      simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
    abel

variable {k : Type} [Field k] [NumberField k] {E : Setting k} {d : E.Datum}
  {v : FinitePlace k} {s : SupplementaryDatum d v l}
  [TotallyDisconnectedSpace (rationalPoints l.Y.J)]
  {chart : HeightChart (rationalPoints l.Y.J) B'} {h : H'.HeightComparison chart}
  {Ω : Set (Regular l.Y.φ)}
  {m : StableCompactModification Ω (G.zeroTests T) H'.orbital (fun p => H'.eval p.val)}
  {V : Submodule ℂ H'.orbital}

include eqs in
/-- Identify a residual on a transferred extended basis vector with the
actual supplementary character integral of a corrected pair of maps. -/
theorem distinguishedResidual_transfer (w : s.Corrected T h π U m V)
    (b' : Module.Basis Δ ℂ (C.characterGeom π.source.ordinary))
    (j : Δ) (δ : stableGeom l.Y)
    (hb : b' j = (C.projectCharacter π.source.ordinary).rangeRestrict (π.transferArgument δ))
    (hp : R' j = H'.byStableHeight (π.input T) data.properSum δ) :
    distinguishedResidual r hq b' R' j =
      w.integral ((Z'.projectCharacter h).rangeRestrict δ) := by
  have he := (congrArg (r.integral π.source (G.zeroTests T)) hb).trans
    (r.individual (C := C) T π data eqs δ)
  exact (congrArg₂ (· - ·) he hp).trans ((add_sub_cancel_left _ _).trans (w.project δ).symm)

end Transfer

theorem quasiSplit_evaluates_iff (ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary D) :
    (∀ d f, C.extendCharacter H.ordinary d (ε f).val =
      fullEndoscopic r hq b R' d f - r.integral H (G.zeroTests T) d f) ↔ ε = 0 := by
  rw [fullEndoscopic_eq]
  constructor
  · intro hε
    exact LinearMap.ext fun f => Subtype.ext (C.character_ext H.ordinary fun d => by
      simp [hε])
  · rintro rfl d f
    simp

set_option maxHeartbeats 800000 in
/-- With the full quasi-split prescription the ordinary cuspidal map
is zero. Its correction is represented by a compact test, even if the
two unmodified correction maps have different representatives. -/
theorem quasiSplit_formula
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = a.integral (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (he : ∀ f p, m.IE f p = fullEndoscopic r hq b R' (C.characterRow H.ordinary p.val) f)
    (hZ : Function.Surjective e.lift)
    (bo : e.CompactRow H (G.zeroTests T) m.Ihat)
    (be : e.CompactRow H (G.zeroTests T) m.IhatE) :
    (∃! ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary D,
      ∀ d f, C.extendCharacter H.ordinary d (ε f).val =
        fullEndoscopic r hq b R' d f - r.integral H (G.zeroTests T) d f) ∧
    ∃ κ : G.zeroTests T →ₗ[ℂ] C.compactTests,
      C.Realizes (A := G.zeroTests T) H.ordinary D L (G.projected H L (G.zeroTests T) 0)
        m.correction 0 κ ∧
      ∀ d : C.characterGeom H.ordinary, ∀ f,
        fullEndoscopic r hq b R' d f - r.integral H (G.zeroTests T) d f = d.val (κ f) -
          (C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θME f)) -
            C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θM f))) := by
  constructor
  · exact ⟨0, (quasiSplit_evaluates_iff r hq b T D R' 0).mpr rfl, fun ε hε =>
      (quasiSplit_evaluates_iff r hq b T D R' ε).mp hε⟩
  rw [fullEndoscopic_eq]
  have hreg (f : G.zeroTests T) (p : L.L.regular) :
      (0 : Dist M.tests →ₗ[ℂ] Dist X.tests) (H.ordinary.row p.val) (G.inputAt L p.val f.val) +
        H.ordinary.eval p.val (C.values (m.correction f)) = m.supplementary f p := by
    have h := m.add_eval_correction f p
    rw [he, ho, fullEndoscopic_eq, r.integral_row, sub_self] at h
    exact h
  obtain ⟨ε, ⟨κ, h⟩, _⟩ := G.existsUnique_projected C H e hZ H.ordinary D
    (G.zeroTests T) 0 m.correction (selectedHeight_section (twistedHeight M.α) C.Z)
    (C.ordinary_compatible H) (Evaluations.ordinary_separates L H)
    (fun _ f _ => ⟨0, fun _ _ _ => by simp, Eventually.of_forall fun _ => by simp⟩)
    m.supplementary (be.sub bo) hreg (fun _ _ _ => rfl)
  have hε : ε = 0 := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    symm
    refine (h.regular f _).mpr fun p _ => ?_
    rw [G.projected_regular H L _ _ H.ordinary]
    simp
  subst ε
  refine ⟨κ, h, fun d f => ?_⟩
  have hc := congrArg (C.extendCharacter H.ordinary d) (h.corrected f)
  rw [LinearMap.zero_apply, Submodule.coe_zero, zero_add, C.extendCharacter_compact] at hc
  rw [sub_self, eq_comm, sub_eq_zero, ← hc]
  exact map_sub ((C.extendCharacter H.ordinary d).comp (C.orbitals H.ordinary).classOf)
    (m.θME f) (m.θM f)

end Langlands.Stabilization.Geometric.SourceCentre
