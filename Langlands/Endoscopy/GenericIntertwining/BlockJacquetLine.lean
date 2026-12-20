import Langlands.Endoscopy.GenericIntertwining.BlockReduction
import Langlands.Endoscopy.GenericIntertwining.RationalEvaluation

/-! # The operator evaluations from flat Jacquet families -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Classification BlockModels

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} {B : BlockShape N}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

local notation "T₀" => F.canonicalTopologicalData
local notation "K₀" => maximalCompact T₀ N

section Flat

variable {r : ℂ → Fin B.length → ℂ}

/-- Flatness on the standard induced model gives a fixed input for the
compact chart of a rational presentation. -/
theorem compactRestriction_source_symm
    {f : ∀ z, (standard F B).sections (leviAction F B π (r z))}
    (hf : Flat (standard F B) K₀ (fun z => leviAction F B π (r z)) f) (z : ℂ) :
    compactRestriction ((source F B π (r z)).symm (f z)) =
      compactRestriction ((source F B π (r 0)).symm (f 0)) := by
  have he (t : ℂ) (k : K₀) : compactRestriction ((source F B π (r t)).symm (f t)) k =
      (standard F B).eval (leviAction F B π (r t)) (f t) k := by
    change inducedEval ((source F B π (r t)).symm (f t)) k = _
    rw [← source_eval, Representation.Equiv.apply_symm_apply]
  funext k
  rw [he, he]
  exact hf z k k.property

/-- Transport from parameter zero, followed by the source equivalence,
gives a flat family for every choice of parameter map. -/
theorem flat_source_extend (r : ℂ → Fin B.length → ℂ) (v : induced T₀ B π 0) :
    Flat (standard F B) K₀ (fun z => leviAction F B π (r z))
      (fun z => source F B π (r z) (extendParameterEquiv π 0 (r z) v)) := by
  intro z k hk
  have he (t : ℂ) : inducedEval (extendParameterEquiv π 0 (r t) v) k = inducedEval v k :=
    congrFun (compactRestriction_extendParameterEquiv 0 (r t) v) ⟨k, hk⟩
  exact (source_eval F B π _ _ k).trans ((he z).trans
    ((he 0).symm.trans (source_eval F B π _ _ k).symm))

end Flat

variable {U : Subgroup (GeneralLinear N F.Carrier)} {χ : U →* ℂˣ}
    {d : Fin B.length → ℂ} {S A : Set ℂ}

local notation "E" => standard F (permutedShape B w)
local notation "ρ" z => leviAction F B π (parameter d z)
local notation "η" z => leviAction F (permutedShape B w) (permutedBlocks w π)
  (permutedParameter w (parameter d z))

/-- Pull a functional on the permuted block tensor back to the target of
the actual lift, which has the original tensor as value space. -/
def reindexedTarget (Ω' : ∀ z, Whittaker.functionals U χ ((E).ind (η z))) (z : ℂ) :
    Whittaker.functionals U χ ((E).ind ((weyl F B w).act (ρ z))) :=
  Whittaker.functionalsComap ((E).map (reindex F B w π (parameter d z))) (Ω' z)

private theorem regularEvaluation_permuted (Ω' : ∀ z, Whittaker.functionals U χ ((E).ind (η z)))
    (ha : ∀ g : ∀ z, (E).sections (η z), Flat E K₀ (fun z => η z) g →
      AnalyticOnNhd ℂ (fun z => (Ω' z).val (g z)) S)
    (P : Family.{u,v} w π)
    (g : ∀ z, induced T₀ B π (parameter d z))
    (hg : ∀ z, compactRestriction (g z) = compactRestriction (g 0)) :
    RegularEvaluation d P S (fun z => (Ω' z).val
      (source F (permutedShape B w) (permutedBlocks w π) (permutedParameter w (parameter d z))
        (P.value (parameter d z) (g z)))) := by
  let r (z : ℂ) := permutedParameter w (parameter d z)
  let e (z : ℂ) := source F (permutedShape B w) (permutedBlocks w π) (r z)
  let L (z : ℂ) := (Ω' z).val.comp (e z).toLinearEquiv.toLinearMap
  have hL (v : induced T₀ (permutedShape B w) (permutedBlocks w π) 0) :
      AnalyticOnNhd ℂ (fun z => L z (extendParameterEquiv (permutedBlocks w π) 0 (r z) v)) S :=
    ha _ (flat_source_extend (F := F) (π := permutedBlocks w π) (B := permutedShape B w) r v)
  exact regularEvaluation_of_flat (T := T₀) («ρ» := π) («η» := permutedBlocks w π)
    (θ := id) (θ' := permutedParameter w) d P g hg L hL

/-- The two opposite tensor maps cancel before applying the target functional. -/
theorem reindexedTarget_atParameter (Ω' : ∀ z, Whittaker.functionals U χ ((E).ind (η z)))
    (P : Family.{u,v} w π) (z : ℂ) (f : (standard F B).sections (ρ z)) :
    (reindexedTarget.{u,v} (F := F) (B := B) (U := U) (χ := χ) (w := w) (π := π) (d := d) Ω' z).val
      (atParameter P (parameter d z) f) = (Ω' z).val
      (source F (permutedShape B w) (permutedBlocks w π) (permutedParameter w (parameter d z))
        (P.value (parameter d z) ((source F B π (parameter d z)).symm f))) := by
  let x := source F (permutedShape B w) (permutedBlocks w π) (permutedParameter w (parameter d z))
    (P.value (parameter d z) ((source F B π (parameter d z)).symm f))
  let a := reindex F B w π (parameter d z)
  exact congrArg (Ω' z).val ((E).map_map_symm a x)

set_option backward.isDefEq.respectTransparency.types true in
/-- Meromorphic evaluation on the original tensor and analyticity at every
regular parameter follow from flat target evaluations. -/
theorem regularEvaluation_atParameter (Ω' : ∀ z, Whittaker.functionals U χ ((E).ind (η z)))
    (ha : ∀ g : ∀ z, (E).sections (η z), Flat E K₀ (fun z => η z) g →
      AnalyticOnNhd ℂ (fun z => (Ω' z).val (g z)) S)
    (P : Family.{u,v} w π)
    (f : ∀ z, (standard F B).sections (ρ z))
    (hf : Flat (standard F B) K₀ (fun z => ρ z) f) :
    RegularEvaluation d P S (fun z => (reindexedTarget.{u,v} (F := F) (B := B)
      (U := U) (χ := χ) (w := w) (π := π) (d := d) Ω' z).val
      (atParameter P (parameter d z) (f z))) := by
  let g (z : ℂ) := (source F B π (parameter d z)).symm (f z)
  have hg : ∀ z, compactRestriction (g z) = compactRestriction (g 0) :=
    compactRestriction_source_symm.{u,v} (F := F) (B := B) (π := π) (r := parameter d) (f := f) hf
  have h := regularEvaluation_permuted.{u,v} (F := F) (B := B) (w := w) (π := π) (d := d)
    (χ := χ) (U := U) (S := S) Ω' ha P g hg
  have hpoint (z : ℂ) := reindexedTarget_atParameter.{u,v} (F := F) (B := B) (w := w)
    (π := π) (d := d) (χ := χ) (U := U) Ω' P z (f z)
  have heq := funext hpoint
  rw [heq]
  exact h

namespace Operators

variable [MeasurableSpace (GeneralLinear N F.Carrier)]

/-- Construct the analytic operator data from source continuation and
analytic evaluations of flat sections of the permuted target. -/
def lineOfJacquet (X : Operators.{u,v} ν w π)
    (Ω' : ∀ z, Whittaker.functionals U χ ((E).ind (η z)))
    (ha : ∀ g : ∀ z, (E).sections (η z), Flat E K₀ (fun z => η z) g →
      AnalyticOnNhd ℂ (fun z => (Ω' z).val (g z)) S)
    (cell : JacquetCell U)
    (ω : Module.Dual ℂ (BlockTensor T₀ B π))
    (Ω : ∀ z, Whittaker.functionals U χ ((standard F B).ind (ρ z)))
    (hΩ : cell.Continues χ (standard F B) K₀ (fun z => ρ z) ω Ω S A) : X.Line d where
  U := U
  χ := χ
  K := K₀
  cell := cell
  ω := ω
  Ω := Ω
  Ωw := reindexedTarget.{u,v} (F := F) (B := B) (U := U) (χ := χ) (w := w) (π := π) (d := d) Ω'
  S := S
  A := A
  source := hΩ
  mero f hf := (regularEvaluation_atParameter.{u,v} (F := F) (B := B) (w := w)
      (π := π) (d := d) (χ := χ) (U := U) (S := S) Ω' ha X.J f hf).1
  regular f hf := by
    have h : X.R.IsRegularAt (parameter d 0) := by
      have hz : parameter d 0 = 0 := by ext i; simp [parameter]
      rw [hz]
      exact X.presentation.regular
    exact ((regularEvaluation_atParameter.{u,v} (F := F) (B := B) (w := w)
      (π := π) (d := d) (χ := χ) (U := U) (S := S) Ω' ha X.R f hf).2 0 hΩ.zero h).continuousAt

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
