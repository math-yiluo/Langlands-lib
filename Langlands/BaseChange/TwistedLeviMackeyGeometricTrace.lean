import Langlands.BaseChange.RelativeGeometricTransferSum
import Langlands.BaseChange.TwistedLeviJacquetExactness
import Langlands.BaseChange.TwistedLeviMackeyExpansion
import Langlands.BaseChange.TwistedLeviMackeyTraceTransfer

/-! # Geometric expansion for the relative descent transfers -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v z w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] {K : PadicField.{v} p} [Algebra F K.Carrier]

local notation "E" => K.Carrier
local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

set_option maxHeartbeats 2200000 in
/-- The geometric expansion of descent of a relative induction uses refinements
of its source. The refinements are independent of the inducing pair. For descent
to the source itself at least one term has the whole source as its refinement. -/
theorem exists_leviDescent_geometricTraceSum (T : K.TopologicalData)
    (hAssoc : TwistedLeviAssociatedInductionStatement.{u, v, w}) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ), IsCyclicAlgebra σ l →
    ∀ [∀ B : BlockShape n, MeasurableSpace (B.Levi E)]
      [∀ B : BlockShape n, BorelSpace (B.Levi E)]
      [∀ B : BlockShape n, T2Space (B.Levi E)]
      [∀ B : BlockShape n, LocallyCompactSpace (B.Levi E)]
      [∀ B : BlockShape n, TotallyDisconnectedSpace (B.Levi E)]
      (μs : ∀ B : BlockShape n, Measure (B.Levi E)) [∀ B, (μs B).IsHaarMeasure]
      (B : BlockShape n) (C D : ProperRefinement E B)
      (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E))
      (L : SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)),
      IsLeviInductionTransfer.{u, v, z} σ B (μs B) C.1 (μs C.1) CT →
      IsLeviJacquetTransfer.{u, v, z} σ C.2.1 (μs B) (μs C.1) L →
    ∃ (b : ℕ) (R : Fin b → BlockRefinement D.1),
      HasLeviDescentGeometricExpansion.{u, v, w} σ (μs B) C D (L ∘ₗ CT) R := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : CharZero E := Algebra.charZero_of_charZero F E
  intro _ σ l n hcyc _ _ _ _ _ μs _ B C D CT L hCT hL
  obtain ⟨Q, hQ⟩ := Aubert.exists_refinement_of_cuts_subset B D.1
    (cuts_subset_of_parabolic_le D.2.1)
  obtain ⟨S, hS⟩ := Aubert.exists_refinement_of_cuts_subset B C.1
    (cuts_subset_of_parabolic_le C.2.1)
  rcases D with ⟨D, hDB, hlenD⟩
  rcases C with ⟨C, hCB, hlenC⟩
  change B.flatten Q = D at hQ
  change B.flatten S = C at hS
  subst D C
  have hn := hlenD.trans_le (B.flatten Q).length_le
  have hn' := Nat.zero_lt_of_lt hn
  obtain ⟨b, e, R, hR, hsum⟩ :=
    exists_relativeGeometricJacquetTraceSum.{u, v, w} (F := F) T B Q S hn' hCB hAssoc
  refine ⟨b, R, ⟨?_, ?_⟩⟩
  · intro h
    have heq : B.flatten S = B.flatten Q := congrArg Subtype.val h
    let j := blockMinimalRepresentativeOne B Q S
    let i := e.symm j
    have hi : (e i).val.val = 1 :=
      congrArg (fun x : BlockMinimalRepresentatives B Q S => x.val.val) (e.apply_symm_apply j)
    have hRi := hR i
    rw [hi, heq] at hRi
    exact ⟨i, Subtype.ext (flatten_eq_of_identityIntersection (B.flatten Q) (R i) hRi)⟩
  · intro X _ _ Ξ hΞ hΞlen a hI J aJ
    let Y : Type (max v w) := SmoothFunctions (relParabolic E B (B.flatten Q))
      (Ξ.comp (relProjection E B (B.flatten Q)))
    let I : Representation ℂ (B.Levi E) Y := Ind[B,B.flatten Q] Ξ
    let aI : I.Equiv (I.comp (leviAut σ B).toMonoidHom) :=
      relInducedSigmaIntertwiner σ B (B.flatten Q) Ξ a
    have hIlen : (SmoothRep.of I hI.1).HasFiniteLength :=
      relInduced_finiteLength.{v, w} hDB Ξ hΞ.1 hΞlen
    let J' := relJacquet hCB I
    let aJ' := relJacquetSigmaIntertwiner σ hCB aI
    have hJ : IsAdmissible J' :=
      relJacquet_isAdmissible T B S hCB (ρ := I) hI
    have hJac : twistedDistribution (μs B) I hI aI.toLinearMap ∘ₗ L =
        twistedDistribution (μs (B.flatten S)) J' hJ aJ'.toLinearMap :=
      twistedDistribution_comp_leviJacquetTransfer_eq.{u, v, z, max v w}
        (B := B) (C := B.flatten S) (X := Y)
        σ (μs B) (μs (B.flatten S)) hCB (L := L) hL I hI hIlen aI hJ
    have hCT' := isLeviInductionTransfer_changeUniverse.{u, v, z, max v w}
      (B := B) (C := B.flatten S)
      σ (μs B) (μs (B.flatten S)) CT hCT
    have hprecomp :
        twistedDistribution (μs B) I hI aI.toLinearMap ∘ₗ (L ∘ₗ CT) =
          twistedDistribution (μs B) I hI aI.toLinearMap ∘ₗ L ∘ₗ CT :=
      (LinearMap.comp_assoc _ _ _).symm
    have hcompare :
        relativeInducedDistribution (B := B) (C := B.flatten Q) σ (μs B) Ξ a hI ∘ₗ
          (L ∘ₗ CT) = twistedDistribution (μs (B.flatten S)) J' hJ aJ'.toLinearMap ∘ₗ CT :=
      hprecomp.trans (congrArg (fun d : Distribution ((B.flatten S).Levi E) => d ∘ₗ CT) hJac)
    have hfin : IsFiniteLength (MonoidAlgebra ℂ ((B.flatten Q).Levi E)) Ξ.asModule :=
      hΞlen
    have hGeo := hsum (μs B) (μs (B.flatten S)) σ l hcyc CT hCT' X Ξ hΞ hfin a hJ
    exact hGeo.imp fun _ h => hcompare.trans h

end Langlands.BaseChange.TwistedLeviPaleyWiener
