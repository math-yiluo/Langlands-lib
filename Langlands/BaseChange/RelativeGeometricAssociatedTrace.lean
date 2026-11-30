import Langlands.BaseChange.RelativeGeometricSourceCoefficient
import Langlands.BaseChange.TwistedLeviAssociatedInductionStatement
import Langlands.BaseChange.TwistedLeviInductionFiniteLength
import Langlands.Representation.Aubert.CutTransitionMaps

/-! # Comparing the two inductions attached to a relative geometric cell -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric CuspidalSupport HarmonicAnalysis Induction MeasureTheory
open NestedInductionProof (leviCast)
open scoped MonoidAlgebra

universe u v z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)
  (L : BlockRefinement (B.flatten Q)) (R : BlockRefinement (B.flatten S))
  (w : Equiv.Perm (Fin n))
  {V : Type z} [AddCommGroup V] [Module ℂ V]

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
local notation "K" => B.flatten S
set_option quotPrecheck false in
local notation "C" => (B.flatten S).flatten R
local notation "U" => B.composeRefinement Q L
local notation "U'" => B.composeRefinement S R
local notation "M" => B.flatten U
local notation "N" => B.flatten U'
local notation "eN" => leviCast E (B.flatten_composeRefinement S R)
local notation "χS" => relativeLeviHalfModulus T B S
local notation "χR" => relativeLeviHalfModulus T K R
local notation "χU" => relativeLeviHalfModulus T B U
local notation "χN" => relativeLeviHalfModulus T B U'
local notation "Ind[" X "," Y "]" ξ =>
  smoothInduced (relParabolic E X Y) (MonoidHom.comp ξ (relProjection E X Y))

set_option quotPrecheck false in
local notation "geometricCoefficient[" hL "," hR "]" ρ =>
  MonoidHom.comp (refinedIntersectionTransport E H K w L R hL hR (T.normalizedRefinedJacquet H L ρ))
    (flattenedLeviEquiv E K R).toMonoidHom

/-- The normalized source and composite target inductions of a geometric
coefficient have equal twisted traces by the associated-induction identity. -/
private theorem twistedDistribution_geometricDirect
    (hAssoc : TwistedLeviAssociatedInductionStatement.{u, v, z})
    (hwB : w ∈ blockWeyl B)
    (hL : sourceLevi E H K w = refinedLevi E H L)
    (hR : sourceLevi E K H w⁻¹ = refinedLevi E K R) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    ∀ [TotallyDisconnectedSpace (B.Levi E)] [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
      (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
      [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (ρ : Representation ℂ ((H).Levi E) V), IsAdmissible ρ →
      IsFiniteLength ℂ[(H).Levi E] ρ.asModule →
    ∀ (a : ρ.Equiv (ρ.comp (leviAut σ H).toMonoidHom)),
    let J := RefinedJacquetModule H L ρ
    let ρM := geometricSourceCoefficient T B Q L ρ
    let aM := geometricSourceSigmaEquiv T B Q L ρ σ a
    let ω : Representation ℂ ((C).Levi E) J := geometricCoefficient[hL,hR] ρ
    let aω : ω.Equiv (ω.comp (leviAut σ C).toMonoidHom) :=
      geometricCoefficientSigmaEquiv T H L ρ K R w hL hR σ a
    let ψ := twist χN (ω.comp (eN).symm.toMonoidHom)
    let c := twistTwistedIntertwiner (leviAut σ N) χN
      (relativeLeviHalfModulus_entrywise T B U' σ)
      (compLeviSigmaEquiv σ (eN).symm.toMonoidHom
        (leviCast_symm_leviAut σ (B.flatten_composeRefinement S R)) aω)
    let ξM := twist χU ρM
    let b := twistTwistedIntertwiner (leviAut σ M) χU
      (relativeLeviHalfModulus_entrywise T B U σ) aM
    ∀ hN : IsAdmissible (Ind[B,N] ψ),
      ∃ hM : IsAdmissible (Ind[B,M] ξM),
        twistedDistribution μ (Ind[B,N] ψ) hN (relInducedSigmaIntertwiner σ B N ψ c).toLinearMap =
          twistedDistribution μ (Ind[B,M] ξM) hM
            (relInducedSigmaIntertwiner σ B M ξM b).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space B
  let := T.leviLocallyCompactSpace B
  intro _ _ _ μ _ _ σ l hcyc ρ hρ hρfin a J ρM aM ω aω ψ c ξM b hN
  let hw : ConjugatesLevi (F := E) M N w := conjugatesLevi_geometricComposed B Q S L R w hL hR
  let e := leviConjugation M N w hw
  let ξN : Representation ℂ ((N).Levi E) J := twist χN (ρM.comp e.symm.toMonoidHom)
  have hψ : ψ = ξN :=
    congrArg (twist χN) (geometricComposedCoefficient_eq T B Q L ρ S R w hL hR)
  let aN : ξN.Equiv (ξN.comp (leviAut σ N).toMonoidHom) :=
    Representation.Equiv.mk c.toLinearEquiv (fun m => by
      rw [← hψ]
      exact c.isIntertwining' m)
  let d : ψ.Equiv (ξN.comp (leviCast E (rfl : N = N)).toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ J) (fun m => by
      change LinearMap.id ∘ₗ ψ m = ξN m ∘ₗ LinearMap.id
      rw [hψ, LinearMap.id_comp, LinearMap.comp_id])
  obtain ⟨hN', hsame⟩ := twistedDistribution_relInduced_congr μ σ (rfl : N = N)
    ψ ξN c aN d (fun _ => rfl) hN
  obtain ⟨hρM, hρMfin⟩ := geometricSourceCoefficient_admissible_finiteLength T B Q L ρ hρ hρfin
  have hMB : (M).parabolic E ≤ B.parabolic E :=
    Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten B U)
  have hξM : IsAdmissible ξM :=
    (isAdmissible_twist_iff χU ρM (isOpen_ker_relativeLeviHalfModulus T B U)).mpr hρM
  have hM : IsAdmissible (Ind[B,M] ξM) := relInduced_isAdmissible hMB ξM hξM
  have haN : ∀ x, aN x = aM x := by
    intro x
    change aω x = aM x
    exact (geometricCoefficientSigmaEquiv_apply T H L ρ K R w hL hR σ a x).trans
      (geometricSourceSigmaEquiv_apply T B Q L ρ σ a x).symm
  have hassoc :
      twistedDistribution μ (Ind[B,M] ξM) hM (relInducedSigmaIntertwiner σ B M ξM b).toLinearMap =
        twistedDistribution μ (Ind[B,N] ξN) hN'
          (relInducedSigmaIntertwiner σ B N ξN aN).toLinearMap := by
    exact hAssoc F p D T σ l hcyc n B U U' w hwB hw μ J ρM hρM hρMfin aM b aN
      (fun _ => rfl) haN hM hN'
  exact ⟨hM, hsame.trans hassoc.symm⟩

set_option maxHeartbeats 150000 in
/-- The trace of the staged target induction of one geometric cell equals the
trace of normalized induction of its source coefficient, assuming the trace
identity for normalized induction from associated Levi factors. -/
theorem twistedDistribution_geometricInductionStages
    (hAssoc : TwistedLeviAssociatedInductionStatement.{u, v, z})
    (hwB : w ∈ blockWeyl B)
    (hL : sourceLevi E H K w = refinedLevi E H L)
    (hR : sourceLevi E K H w⁻¹ = refinedLevi E K R)
    (hS : (K).parabolic E ≤ B.parabolic E) (hC : (C).parabolic E ≤ (K).parabolic E) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    ∀ [TotallyDisconnectedSpace (B.Levi E)] [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
      (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
      [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (ρ : Representation ℂ ((H).Levi E) V), IsAdmissible ρ →
      IsFiniteLength ℂ[(H).Levi E] ρ.asModule →
    ∀ (a : ρ.Equiv (ρ.comp (leviAut σ H).toMonoidHom)),
    let ω : Representation ℂ ((C).Levi E) (RefinedJacquetModule H L ρ) :=
      geometricCoefficient[hL,hR] ρ
    let aω := geometricCoefficientSigmaEquiv T H L ρ K R w hL hR σ a
    let η := relativeCharacterRestriction hC χS
    let ξ := twist η (twist χR ω)
    let I := Ind[K,C] ξ
    let J := Ind[B,K] I
    let ρM := geometricSourceCoefficient T B Q L ρ
    let ξM := twist χU ρM
    let aM := twistTwistedIntertwiner (leviAut σ M) χU
      (relativeLeviHalfModulus_entrywise T B U σ) (geometricSourceSigmaEquiv T B Q L ρ σ a)
    ∀ (hησ : ∀ m, η (leviAut σ C m) = η m)
      (hJ : IsAdmissible J),
      let b := twistTwistedIntertwiner (leviAut σ C) η hησ
        (twistTwistedIntertwiner (leviAut σ C) χR (relativeLeviHalfModulus_entrywise T K R σ) aω)
      ∃ hM : IsAdmissible (Ind[B,M] ξM),
        twistedDistribution μ J hJ (relInducedSigmaIntertwiner σ B K I
          (relInducedSigmaIntertwiner σ K C ξ b)).toLinearMap =
        twistedDistribution μ (Ind[B,M] ξM) hM (relInducedSigmaIntertwiner σ B M ξM aM).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space B
  let := T.leviLocallyCompactSpace B
  intro _ _ _ μ _ _ σ l hcyc ρ hρ hρfin a ω aω η ξ I J ρM ξM aM hησ hJ b
  have hcomparison := twistedDistribution_relInductionStages_halfModulus
    (F := F) (V := RefinedJacquetModule H L ρ) T B S R hS hC μ σ ω aω
  have hcomparison' := hcomparison hησ
  have hresult := hcomparison' hJ
  obtain ⟨hN, hstage⟩ := hresult
  have hd := twistedDistribution_geometricDirect (F := F) (V := V)
    T B Q S L R w hAssoc hwB hL hR μ σ l hcyc ρ hρ hρfin a
  have hd' := hd hN
  obtain ⟨hM, hdirect⟩ := hd'
  exact ⟨hM, hstage.trans hdirect⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
