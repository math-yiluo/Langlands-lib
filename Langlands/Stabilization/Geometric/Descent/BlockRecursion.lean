import Langlands.Stabilization.Geometric.Descent.BlockSupport
import Langlands.Stabilization.Geometric.Descent.Induction
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! # The geometric coefficient comparisons after assembling semisimple blocks -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (L : ∀ p c, D.Block p c)

def AuxiliaryTransfer.onBlocks (E : AuxiliaryTransfer D) (L : ∀ p c, D.Block p c) :
    AuxiliaryTransfer (assemble L) where
  base := E.base
  quasiSplitBase := E.quasiSplitBase
  H := E.H
  quasiSplit := E.quasiSplit
  extension := E.extension
  smaller := E.smaller
  innerAtEquality := E.innerAtEquality
  center := E.center
  character := E.character
  tests := E.tests
  basis := E.basis
  weight := E.weight
  image := E.image
  Match := E.Match

theorem AuxiliaryTransfer.onBlocks_matches (E : AuxiliaryTransfer D) :
    (E.onBlocks L).MatchesBasis ↔ E.MatchesBasis := by
  unfold MatchesBasis
  refine forall_congr' fun f => forall_congr' fun t =>
    imp_congr Iff.rfl (forall_congr' fun d => ?_)
  have he : (E.onBlocks L).image d = E.image d := rfl
  cases h : E.image d with
  | none =>
    have hn : (E.onBlocks L).image d = none := he.trans h
    rw [hn]
    exact Iff.rfl
  | some b =>
    have hb : (E.onBlocks L).image d = some b := he.trans h
    rw [hb]
    exact Iff.rfl

namespace CoefficientFamilies

variable (C : CoefficientFamilies.{u,v,w,r} D)

/-- Express the same input distributions in a new family of semisimple blocks. -/
def onBlocks (C : CoefficientFamilies.{u,v,w,r} D) (L : ∀ p c, D.Block p c) :
    CoefficientFamilies.{u,v,w,r} (assemble L) where
  proper := ⟨C.proper.reps, fun e => (C.proper.aux e).onBlocks L⟩
  invariant k p := (basis L p).repr ((D.A p).repr.symm (C.invariant k p))
  lower := C.lower
  lowerEll := C.lowerEll
  finite := C.finite

theorem onBlocks_matches : (C.onBlocks L).proper.Matches ↔ C.proper.Matches :=
  forall_congr' fun i => and_congr Iff.rfl ((C.proper.aux i).onBlocks_matches L)

theorem onBlocks_properSum (k : GeometricRange) (p : ζ.Part S) :
    (C.onBlocks L).properSum k p = C.properSum k p := rfl

theorem onBlocks_input (k : GeometricRange) (p : ζ.Part S) :
    ((assemble L).A p).repr.symm ((C.onBlocks L).invariant k p) =
      (D.A p).repr.symm (C.invariant k p) :=
  (basis L p).repr.symm_apply_apply _

theorem onBlocks_residual (k : GeometricRange) (p : ζ.Part S) :
    (C.onBlocks L).residualCoordinates k p = C.residualCoordinates k p := by
  unfold residualCoordinates CoefficientFibre.stableCoeff CoefficientFibre.residual
  rw [onBlocks_input]
  rfl

theorem onBlocks_output (k : GeometricRange) (p : ζ.Part S) :
    ((assemble L).A p).repr.symm ((C.onBlocks L).endoscopicCoordinates k p) =
      (D.A p).repr.symm (C.endoscopicCoordinates k p) := by
  unfold endoscopicCoordinates CoefficientFibre.endoscopicCoeff
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, onBlocks_residual]
  rfl

theorem onBlocks_bEll (h : G.toMultipleGroup.IsQuasiSplit) (d : D.ΔE) :
    (C.onBlocks L).bEll h d = C.bEll h d := by
  unfold bEll
  erw [onBlocks_residual]
  rfl

private theorem inverse_orbital (a : ζ.OrbitalClass S) (d : D.ΔE) :
    (assemble L).inverse ((assemble L).orbital a) d = D.inverse (D.orbital a) d := by
  have he : basis L (D.orbital a).1 (label L a).2 = D.A (D.orbital a).1 (D.orbital a).2 :=
    Subtype.ext (label_form L a)
  change (Finsupp.embDomain (Function.Embedding.sigmaMk (D.orbital a).1)
    ((D.B (D.orbital a).1).repr (basis L (D.orbital a).1 (label L a).2))) d = _
  rw [he]
  rfl

theorem onBlocks_mem_ΔEell (d : D.ΔE) : d ∈ (C.onBlocks L).ΔEell ↔ d ∈ C.ΔEell := by
  unfold ΔEell
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (inverse_orbital L a d) ▸ he⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (inverse_orbital L a d).symm ▸ he⟩

theorem onBlocks_mem_Δell (d : D.ΔE) : d ∈ (C.onBlocks L).Δell ↔ d ∈ C.Δell :=
  and_congr (C.onBlocks_mem_ΔEell L d) Iff.rfl

private theorem elliptic_support_iff :
    (∀ g : D.Γ, C.invariant .elliptic g.1 g.2 ≠ 0 → g ∈ D.Γell ∧ D.admissibleΓ g) ↔
    ∀ p, let v := (D.A p).repr.symm (C.invariant .elliptic p)
         v.val ∈ D.orbitalSpan p {a | GlobalCentralTorus.IsGlobalElliptic G S a.val} ∧
         v.val ∈ D.overClasses p {c | G.AdmissibleSet S c.val} := by
  simp only [DistributionBasis.mem_orbitalSpan, DistributionBasis.mem_overClasses,
    LinearEquiv.apply_symm_apply, Set.mem_ofPred_eq]
  exact ⟨fun h p => ⟨fun i hi => (h ⟨p,i⟩ hi).1, fun i hi => (h ⟨p,i⟩ hi).2⟩,
    fun h g hg => ⟨(h g.1).1 g.2 hg, (h g.1).2 g.2 hg⟩⟩

theorem onBlocks_inputs : (C.onBlocks L).EllipticInputs ↔ C.EllipticInputs := by
  unfold EllipticInputs
  refine and_congr ?_ Iff.rfl
  rw [elliptic_support_iff, elliptic_support_iff]
  refine forall_congr' fun p => ?_
  dsimp only
  rw [onBlocks_input, assemble_orbitalSpan, assemble_overClasses]

/-- Difference of the two elliptic distributions in the actual part. -/
def ellipticDifference (p : ζ.Part S) : D.U p :=
  (D.A p).repr.symm (C.endoscopicCoordinates .elliptic p) -
    (D.A p).repr.symm (C.invariant .elliptic p)

theorem onBlocks_difference (p : ζ.Part S) :
    (C.onBlocks L).ellipticDifference p = C.ellipticDifference p := by
  unfold ellipticDifference
  rw [onBlocks_output, onBlocks_input]

theorem comparison_iff_overClasses (h : C.EllipticInputs) (P : ζ.SS S → Prop) :
    (∀ g ∈ C.ΓEell, D.admissibleΓ g → P (D.semisimple g) → C.aEndEll g = C.aEll g) ↔
    ∀ p, (C.ellipticDifference p).val ∈
      D.overClasses p {c | G.AdmissibleSet S c.val → P c → False} := by
  simp only [DistributionBasis.mem_overClasses, ellipticDifference, map_sub,
    LinearEquiv.apply_symm_apply, Finsupp.sub_apply, Set.mem_ofPred_eq]
  constructor
  · intro he p i hi ha hp
    have hm : (⟨p,i⟩ : D.Γ) ∈ C.ΓEell := by
      have hc := (coefficientRecursion C).2.2.2.2.2
      by_cases hz : C.aEll ⟨p,i⟩ = 0
      · apply (hc.2 h).2
        intro hn
        exact hi (sub_eq_zero.mpr (hn.trans hz.symm))
      · exact hc.1 (h.1 ⟨p,i⟩ hz).1
    exact hi (sub_eq_zero.mpr (he _ hm ha hp))
  · intro he g _ ha hp
    by_contra hn
    exact he g.1 g.2 (sub_ne_zero.mpr hn) ha hp

theorem onBlocks_comparison_on (h : C.EllipticInputs) (P : ζ.SS S → Prop) :
    (∀ g ∈ (C.onBlocks L).ΓEell, (assemble L).admissibleΓ g → P ((assemble L).semisimple g) →
      (C.onBlocks L).aEndEll g = (C.onBlocks L).aEll g) ↔
    ∀ g ∈ C.ΓEell, D.admissibleΓ g → P (D.semisimple g) → C.aEndEll g = C.aEll g := by
  rw [(C.onBlocks L).comparison_iff_overClasses ((C.onBlocks_inputs L).mpr h) P,
    C.comparison_iff_overClasses h P]
  refine forall_congr' fun p => ?_
  rw [onBlocks_difference, assemble_overClasses]

theorem onBlocks_comparison (h : C.EllipticInputs) :
    (C.onBlocks L).EllipticComparison ↔ C.EllipticComparison := by
  unfold EllipticComparison
  apply and_congr
  · simpa only [true_implies] using C.onBlocks_comparison_on L h (fun _ => True)
  · refine forall_congr' fun hG => forall_congr' fun d => imp_congr (C.onBlocks_mem_ΔEell L d)
      (imp_congr (assemble_admissibleΔE L d)
        (imp_congr (not_congr (C.onBlocks_mem_Δell L d)) ?_))
    erw [C.onBlocks_bEll]

end CoefficientFamilies

namespace Descent

variable (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {V : GeometricTests χ S} {A : DistributionBasis χ S V}
    (C : CoefficientFamilies.{u,v,w,r} A) (B : ∀ p c, A.Block p c)

theorem onBlocks_noncentral (h : C.EllipticInputs) :
    NoncentralComparison q (C.onBlocks B) ↔ NoncentralComparison q C := by
  unfold NoncentralComparison
  apply and_congr
  · exact C.onBlocks_comparison_on B h (fun c => ¬ (quotientClass q c).Central)
  · refine forall_congr' fun hG => forall_congr' fun d => imp_congr (C.onBlocks_mem_ΔEell B d)
      (imp_congr (assemble_admissibleΔE B d)
        (imp_congr (not_congr (assemble_centralΔE q B d))
          (imp_congr (not_congr (C.onBlocks_mem_Δell B d)) ?_)))
    erw [C.onBlocks_bEll]

theorem onBlocks_central (h : C.EllipticInputs) :
    CentralComparison q (C.onBlocks B) ↔ CentralComparison q C := by
  unfold CentralComparison
  apply and_congr
  · exact C.onBlocks_comparison_on B h (fun c => (quotientClass q c).Central)
  · refine forall_congr' fun hG => forall_congr' fun d => imp_congr (C.onBlocks_mem_ΔEell B d)
      (imp_congr (assemble_admissibleΔE B d)
        (imp_congr (assemble_centralΔE q B d)
          (imp_congr (not_congr (C.onBlocks_mem_Δell B d)) ?_)))
    erw [C.onBlocks_bEll]

end Descent
end Langlands.Stabilization.Geometric
