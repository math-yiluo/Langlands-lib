import Langlands.Stabilization.Geometric.CoefficientRange
import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Geometric.UnipotentComparison

/-! # Equal place sets and the parts seen by admissible tests -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange GlobalCentralTorus.UnramifiedProduct

/-- A selection of semisimple parts on which the invariant coefficient input
already has the elliptic value, closed under contributing proper preimages. -/
structure AdmissibleCoefficientRange (F : Type u) [Field F] [NumberField F]
    (S : Finset (Place F)) where
  selected : ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T},
    CoefficientFamilies.{u,v,w,r} D → ζ.Part S → Prop
  invariant : ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) (p : ζ.Part S), selected C p →
    C.invariant orbital p = C.invariant elliptic p
  closed : ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) (p : ζ.Part S), selected C p →
    ∀ x : C.proper.Fibre p, C.lower orbital x.val.1 ≠ 0 ∨ C.lower elliptic x.val.1 ≠ 0 →
      let E := C.proper.aux x.val.1.1
      ∃ L : CoefficientFamilies.{u,v,w,r} E.basis,
        selected L x.val.1.2.val.1 ∧ ∀ k, C.lower k x.val.1 = L.stable k E.quasiSplit x.val.1.2

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} (C : CoefficientFamilies.{u,v,w,r} D)

namespace AdmissibleCoefficientRange

variable (P : AdmissibleCoefficientRange.{u,v,w,r} F S)

/-- The selected parts include those detected by admissible tests. -/
def Covers : Prop :=
  ∀ f ∈ T.adm, (∀ γ, D.invariant γ f ≠ 0 → P.selected C γ.1) ∧
    ∀ δ, D.endoscopic δ f ≠ 0 → P.selected C δ.1

theorem terms_eq (hrange : CoefficientRangeStatement.{u,v,w,r}) (hP : P.Covers C)
    (f : T.space) (hf : f ∈ T.adm) :
    C.invariantTerm orbital f = C.invariantTerm elliptic f ∧
    C.endoscopicTerm orbital f = C.endoscopicTerm elliptic f ∧
    C.residualTerm orbital f = C.residualTerm elliptic f := by
  have h := (hrange P.selected P.invariant P.closed C).1
  refine ⟨?_, ?_, ?_⟩
  · funext γ
    unfold CoefficientFamilies.invariantTerm
    by_cases he : D.invariant γ f = 0
    · simp [he]
    rw [P.invariant C γ.1 ((hP f hf).1 γ he)]
  · funext γ
    unfold CoefficientFamilies.endoscopicTerm
    by_cases he : D.invariant γ f = 0
    · simp [he]
    rw [(h γ.1 ((hP f hf).1 γ he)).2.2]
  · funext δ
    unfold CoefficientFamilies.residualTerm
    by_cases he : D.endoscopic δ f = 0
    · simp [he]
    rw [(h δ.1 ((hP f hf).2 δ he)).2.1]

end AdmissibleCoefficientRange

namespace CoefficientFamilies

/-- Use the elliptic input in both slots of the two coefficient recursions. -/
def ellipticOnly : CoefficientFamilies.{u,v,w,r} D where
  proper := C.proper
  invariant _ := C.invariant elliptic
  lower _ := C.lower elliptic
  lowerEll := C.lowerEll
  finite _ := C.finite elliptic

/-- Support convention for extending the elliptic input by zero. -/
def AdmissibleParts : Prop :=
  ∀ p, ((∀ j, D.admissibleΓ ⟨p,j⟩) ∧ (∀ j, D.admissibleΔE ⟨p,j⟩)) ∨
    (C.invariant elliptic p = 0 ∧ C.lowerFibre elliptic p = 0)

theorem zero_part {p : ζ.Part S} (hz : C.invariant elliptic p = 0 ∧ C.lowerFibre elliptic p = 0) :
    C.endoscopicCoordinates elliptic p = 0 ∧ C.residualCoordinates elliptic p = 0 := by
  have hp : C.properSum elliptic p = 0 := by rw [properSum, hz.2, CoefficientFibre.proper, map_zero]
  have hb : C.residualCoordinates elliptic p = 0 := by
    rw [residualCoordinates, CoefficientFibre.stableCoeff, CoefficientFibre.residual,
      hp, hz.1, map_zero, sub_zero, map_zero]
  refine ⟨?_, hb⟩
  simp [endoscopicCoordinates, CoefficientFibre.endoscopicCoeff, hp, hb]

variable [DecidableEq (Place F)]

theorem ellipticOnly_difference (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hC : C.EllipticInputs) (γ : D.Γ) :
    C.ellipticOnly.aEnd γ - C.ellipticOnly.a γ =
      C.ΓEell.indicator ((emptyIndexed D).aEndEllS C (emptyUnit D)) γ -
      D.Γell.indicator ((emptyIndexed D).aEllS C (emptyUnit D)) γ := by
  change C.aEndEll γ - C.aEll γ = _
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases he : γ ∈ C.ΓEell
    · rw [Set.indicator_of_mem he, aEndEllS_emptyUnit D C γ he]
    rw [Set.indicator_of_notMem he]
    exact not_ne_iff.mp (fun hn => he (((hrec C).2.2.2.2.2.2 hC).2 γ hn))
  · by_cases he : γ ∈ D.Γell
    · rw [Set.indicator_of_mem he, aEllS_emptyUnit D C γ he]
    rw [Set.indicator_of_notMem he]
    exact not_ne_iff.mp (fun hn => he (hC.1 γ hn).1)

theorem ellipticOnly_residual (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hC : C.EllipticInputs) (h : G.toMultipleGroup.IsQuasiSplit) (δ : D.ΔE) :
    C.ellipticOnly.b h δ = C.ΔEell.indicator ((emptyIndexed D).bEllS C h (emptyUnit D)) δ := by
  change C.bEll h δ = _
  by_cases he : δ ∈ C.ΔEell
  · rw [Set.indicator_of_mem he, bEllS_emptyUnit D C h δ he]
  rw [Set.indicator_of_notMem he]
  exact not_ne_iff.mp (fun hn => he (((hrec C).2.2.2.2.2.2 hC).1 δ hn))

end CoefficientFamilies
end Langlands.Stabilization.Geometric
