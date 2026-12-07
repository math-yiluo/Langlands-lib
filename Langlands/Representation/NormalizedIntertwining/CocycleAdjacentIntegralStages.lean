import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentMergedSection

/-! # The adjacent weak integral in the tensor model -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory Parabolic RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)
  (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "R" => B.adjacentRefinement i.val bound
local notation "e" => B.adjacentBlockEquiv i.val bound
local notation "hs" => B.adjacentBlock_size i.val bound
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "z" => adjacentPairParameter B hij s
local notation "Q'" => permutedShape (Q) (τ)
local notation "ρ'" => permutedBlocks (T := T) (B := Q) (τ) (ρ)
local notation "z'" => permutedParameter (B := Q) (τ) (z)

private def adjacentNestedToEmbedded :
    letI := T.topology
    (∀ a, (R a).Levi F.Carrier) ≃ₜ* B.leviSubgroup F.Carrier :=
  letI := T.topology
  letI := isTopologicalRing T
  (B.nestedLeviEquivContinuous D R e hs F.Carrier).symm.trans (B.leviEquivContinuous F.Carrier)

private def adjacentRegroupBack :
    letI := T.topology
    let η := adjacentNestedToEmbedded (T := T) B hij
    Representation.IntertwiningMap
      (FiniteTensor.external (fun a => (adjacentTensorFactors B i.val bound π s a).representation))
      ((embeddedInducing T B π s).representation.comp η.toMonoidHom) := by
  let := T.topology
  let := T.leviTopologicalGroup D
  let A := adjacentTensorFactors B i.val bound π s
  let E := adjacentTensorRegroup B i.val bound π s
  let η := adjacentNestedToEmbedded (T := T) B hij
  refine ⟨E.symm.toLinearEquiv.toLinearMap, ?_⟩
  intro g
  let φ := refinedLeviEquiv F.Carrier D R
  let G := B.nestedLeviEquiv D R e hs F.Carrier
  have hg := E.symm.isIntertwining' (φ g)
  change E.symm.toLinearEquiv.toLinearMap.comp
      (FiniteTensor.external (fun a => (A a).representation) (φ.symm (φ g))) =
    ((leviTensor T B π s).representation (G.symm (φ.symm (φ g)))).comp
      E.symm.toLinearEquiv.toLinearMap at hg
  rw [MulEquiv.symm_apply_apply] at hg
  change E.symm.toLinearEquiv.toLinearMap.comp
      (FiniteTensor.external (fun a => (A a).representation) g) =
    ((leviTensor T B π s).representation
      ((B.leviEquiv F.Carrier).symm ((B.leviEquiv F.Carrier) (G.symm g)))).comp
      E.symm.toLinearEquiv.toLinearMap
  rw [MulEquiv.symm_apply_apply]
  exact hg

/-- The two-block operator followed by evaluation at the identity and
transport back to the source coefficients of the merged slot. -/
def adjacentMergedIntegralEval
    (A₂ : InducedMap T (Q) (ρ) (z) (ρ') (z')) :
    RefinedInductionTensor.BlockFunctions F T D R
        (adjacentTensorFactors B i.val bound π s) m →ₗ[ℂ]
      (adjacentTensorFactors B i.val bound π s m).obj :=
  letI := T.topology
  let ev := Induction.FiniteProductTensorBijective.evalLinear ((Q').parabolic F.Carrier)
    (twist (T.parabolicHalfModulus (Q'))
      (((Q').blockTensor (fun a => (twistedBlocks T (Q') (ρ') (z') a).representation)).comp
        ((Q').leviProjection F.Carrier))) 1
  (adjacentMergedValueEquiv B hij π s).toLinearMap ∘ₗ
    (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm.toLinearMap ∘ₗ
    ev ∘ₗ A₂.toLinearMap ∘ₗ (adjacentMergedInducedEquiv B hij π s).symm.toLinearMap

/-- In the tensor model the adjacent weak integral uses the two-block
operator in the merged slot and identity evaluation in every other slot. -/
theorem adjacentIntegralStages_eval
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    let t : Equiv.Perm (Fin B.length) := Equiv.swap i j
    ∀ {A : InducedMap T B π s (permutedBlocks (T := T) (B := B) t π)
        (permutedParameter (B := B) t s)}
      {A₂ : InducedMap T (Q) (ρ) (z) (ρ') (z')},
      IsIntertwiningIntegral (T := T) (B := B) ν.measure t π s A →
      IsIntertwiningIntegral (T := T) (B := Q) ν.measure (τ) (ρ) (z) A₂ →
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
        adjacentTensorRegroup B i.val bound π s
            ((tensorReindex (T := T) (B := B) π t).symm
              (inducedEval (T := T) (B := permutedShape B t)
                (π := permutedBlocks (T := T) (B := B) t π)
                (s := permutedParameter (B := B) t s) (A f) g)) =
          PiTensorProduct.map (Function.update
            (fun a => adjacentBlockEvalLinear B i.val bound π s a 1) m
            (adjacentMergedIntegralEval B hij π s A₂))
            (adjacentTensorStagesEval B i.val bound π s f g) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearTopologicalGroup N
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let M := B.leviSubgroup F.Carrier
  let : LocallyCompactSpace M := (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : NonarchimedeanGroup M :=
    Aubert.General.CorrectedFiltration.nonarchimedeanGroup_of_isInducing M.subtype
      Topology.IsInducing.subtypeVal
  intro t A A₂ hA hA₂ f g
  let E := adjacentTensorRegroup B i.val bound π s
  let L := adjacentRegroupBack B hij π s
  let η := adjacentNestedToEmbedded (T := T) B hij
  let Rect := Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier
  let ev (a : Fin (D).length) := adjacentBlockEvalLinear B i.val bound π s a 1
  let ev₂ := adjacentMergedIntegralEval B hij π s A₂
  let ρD (a : Fin (D).length) := (adjacentTensorFactors B i.val bound π s a).representation
  let input (Y : Rect) := PiTensorProduct.map
    (fun a => adjacentBlockEvalLinear B i.val bound π s a (adjacentInversionLeviPoint B hij Y a))
  let output := PiTensorProduct.map (Function.update ev m ev₂)
  let x₀ := adjacentTensorStagesEval B i.val bound π s f g
  have ht (x : PiTensorProduct ℂ (fun a => RefinedInductionTensor.BlockFunctions F T D R
      (adjacentTensorFactors B i.val bound π s) a)) :
      SmoothWeakIntegral.HasIntegral (FiniteTensor.external ρD)
        (rectangularMeasure ν (B.size j) (B.size i))
        (fun Y => input Y x) (output x) := by
    refine SmoothWeakIntegral.hasIntegral_tensor_of_tprod input output ?_ x
    intro x
    let w (a : Fin (D).length) := ev a (x a)
    let x₂ := adjacentMergedInducedEquiv B hij π s
    have hm := adjacentMergedPoint_hasIntegral B hij π s ν hν hA₂ (x₂.symm (x m))
    change SmoothWeakIntegral.HasIntegral (ρD m) _
      (fun Y => adjacentBlockEval B i.val bound π s m (x₂ (x₂.symm (x m)))
        (adjacentInversionLeviPoint B hij Y m)) (ev₂ (x m)) at hm
    rw [x₂.apply_symm_apply] at hm
    have hp := hm.tprod_update ρD m w
    have hin (Y : Rect) :
        input Y (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (Function.update w m
            (adjacentBlockEval B i.val bound π s m (x m) (adjacentInversionLeviPoint B hij Y m))) := by
      dsimp only [input]
      rw [PiTensorProduct.map_tprod]
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext a
      by_cases ha : a = m
      · subst a
        rw [Function.update_self]
      · rw [Function.update_of_ne ha, adjacentInversionLeviPoint_apply_of_ne B hij Y a ha]
    have hout : output (PiTensorProduct.tprod ℂ x) =
        PiTensorProduct.tprod ℂ (Function.update w m (ev₂ (x m))) := by
      dsimp only [output]
      rw [PiTensorProduct.map_tprod]
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext a
      by_cases ha : a = m
      · subst a
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    rw [funext hin, hout]
    exact hp
  have hb := (ht x₀).map_of_comp η.toMonoidHom η.continuous L
  let arg (Y : Rect) :=
    inducedEval (T := T) (B := B) (π := π) (s := s) f
      ((weylRepresentative B t)⁻¹ * adjacentRectangleRadical B hij Y * g)
  have harg (Y : Rect) : E (arg Y) = input Y x₀ :=
    adjacentTensorStages_eval_inversionPoint_map B π s hij f g Y
  let back (Y : Rect) := E.symm (input Y x₀)
  change SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation _ back
    (E.symm (output x₀)) at hb
  have hback : back = arg := by
    funext Y
    exact congrArg E.symm (harg Y).symm |>.trans (E.symm_apply_apply _)
  rw [hback] at hb
  have ha := intertwiningIntegral_adjacentRectangle B ν hν hij π s hA f g
  have hv := SmoothWeakIntegral.HasIntegral.unique
    (Aubert.General.compactOpenCofinal_of_nonarchimedean M)
    (embeddedInducing T B π s).isSmooth ha hb
  exact (congrArg E hv).trans (E.apply_symm_apply _)

end Langlands.NormalizedIntertwining
