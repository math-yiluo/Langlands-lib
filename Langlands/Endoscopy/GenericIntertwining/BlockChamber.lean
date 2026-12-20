import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetLine
import Langlands.Endoscopy.GenericIntertwining.PinnedPairTransportProof

/-! # From a product of local coefficients in a chamber to the value at zero -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open Filter GeneralLinear NormalizedIntertwining RankinSelberg HarmonicAnalysis _root_.Polynomial
open Classification BlockModels Whittaker MeasureTheory
open scoped _root_.Topology

universe u v z

/-- The open inequalities on all the inversions of a block permutation. -/
def Chamber {m : ℕ} (w : Equiv.Perm (Fin m)) (c : ℝ) (s : Fin m → ℂ) : Prop :=
  ∀ a ∈ permutationInversions m w, c < (s a.1 - s a.2).re

theorem Chamber.mono {m : ℕ} {w : Equiv.Perm (Fin m)} {c b : ℝ} {s : Fin m → ℂ}
    (h : Chamber w c s) (hb : b ≤ c) : Chamber w b s :=
  fun a ha => lt_of_le_of_lt hb (h a ha)

theorem Positive.chamber {m : ℕ} {w : Equiv.Perm (Fin m)} {d : Fin m → ℂ}
    (hd : Positive w d) (c : ℝ) : ∃ t : ℂ, ∀ᶠ z in 𝓝[≠] t, Chamber w c (parameter d z) := by
  obtain ⟨t, ht⟩ := (hd.eventually c).exists
  refine ⟨t, (Filter.eventually_all_finset _).mpr fun a ha => ?_⟩
  have hc : Continuous (fun z => (parameter d z a.1 - parameter d z a.2).re) := by
    unfold parameter
    fun_prop
  exact (hc.continuousAt.eventually (lt_mem_nhds (ht a ha))).filter_mono nhdsWithin_le_nhds

/-- A direction suitable for both the Jacquet continuation and the integral. -/
def descending (m : ℕ) (i : Fin m) : ℂ := -(i.val : ℂ)

theorem descending_anti (m : ℕ) : StrictAnti fun i => (descending m i).re := by
  intro i j hij
  simp only [descending, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
  exact_mod_cast (show i.val < j.val from hij)

theorem descending_positive {m : ℕ} (w : Equiv.Perm (Fin m)) : Positive w (descending m) := by
  intro a ha
  rw [Complex.sub_re, sub_pos]
  exact descending_anti m ((mem_permutationInversions_iff _ w a).mp ha).1

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local notation "T₀" => F.canonicalTopologicalData
local notation "U₀" => upperUnipotent N F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex N
local notation "E" => permutedShape B w
local notation "π'" => permutedBlocks w π

/-- The individual factors depend only on the original labeled pair. -/
def pairGamma (F : PadicField.{u} p) {m : ℕ} (L D : Fin m → Fin m → ℂ[X])
    (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) (a : Fin m × Fin m) : ℂ :=
  polynomialGammaExpression F.canonicalTopologicalData.residueCardinality
    (e a.1 a.2).1 (e a.1 a.2).2 (L a.1 a.2) (D a.1 a.2) (s a.1 - s a.2)

namespace Operators

/-- Coefficient identity on all actual integrals sufficiently far in the chamber. -/
def ChamberEquation (X : Operators.{u,v} ν w π)
    (Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s)))
    (Ω' : ∀ s, functionals U₀ χ₀ ((standard F E).ind (leviAction F E π' s))) : Prop :=
  ∃ c : ℝ, ∀ s, Chamber w c s →
    ∀ J : InducedMap T₀ B π s π' (permutedParameter w s),
      IsIntertwiningIntegral ν.val.measure w π s J →
      ∀ f : induced T₀ B π s,
        (∏ a ∈ permutationInversions B.length w, pairGamma F X.L X.D X.e s a) *
          (Ω' (permutedParameter w s)).val (source F E π' (permutedParameter w s) (J f)) =
          (Ω s).val (source F B π s f)

variable {X : Operators.{u,v} ν w π}
    {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
       ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
       ((standard F (permutedShape B w)).ind (leviAction F (permutedShape B w) (permutedBlocks w π) s))}
    {d : Fin B.length → ℂ}

local notation "targetLine" => fun z => Ω' (permutedParameter w (parameter d z))
theorem ChamberEquation.on_line (h : X.ChamberEquation Ω Ω') (hd : Positive w d)
    {l : List (Fin B.length × Fin B.length)} (hl : l.Nodup)
    (hi : l.toFinset = permutationInversions B.length w) :
    ∃ t : ℂ, ∀ᶠ z in 𝓝[≠] t, ∀ f : (standard F B).sections (leviAction F B π (parameter d z)),
      (l.map (fun a => coefficient F d X.L X.D X.e a z)).prod *
        (reindexedTarget.{u,v} (F := F) (B := B) (w := w) (π := π)
          (U := U₀) (χ := χ₀) (d := d) (targetLine) z).val (atParameter X.J (parameter d z) f) = (Ω (parameter d z)).val f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb⟩ := X.presentation.integral
  obtain ⟨t, ht⟩ := hd.chamber (max c b)
  refine ⟨t, ht.mono fun z hz f => ?_⟩
  rw [reindexedTarget_atParameter, ← List.prod_toFinset _ hl, hi]
  have hJ := (hb _ (hz.mono (le_max_right _ _))).2
  have hC := hc _ (hz.mono (le_max_left _ _)) _ hJ ((source F B π (parameter d z)).symm f)
  rw [Representation.Equiv.apply_symm_apply] at hC
  exact hC

/-- The normalized comparison in the actual induced models. -/
def ValueEquation (X : Operators.{u,v} ν w π)
    (Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s)))
    (Ω' : ∀ s, functionals U₀ χ₀ ((standard F E).ind (leviAction F E π' s))) (r : ℂ) : Prop :=
  ∀ f : induced T₀ B π 0,
    r * (Ω' (permutedParameter w 0)).val
      (source F E π' (permutedParameter w 0) (X.R.value 0 f)) = (Ω 0).val (source F B π 0 f)

private theorem value_of_scaled {r : ℂ} (hd : parameter d 0 = 0)
    (h : ∀ f : (standard F B).sections (leviAction F B π (parameter d 0)),
      r * (reindexedTarget.{u,v} (F := F) (B := B) (w := w) (π := π)
        (U := U₀) (χ := χ₀) (d := d) (targetLine) 0).val (atParameter X.R (parameter d 0) f) =
      (Ω (parameter d 0)).val f) : X.ValueEquation Ω Ω' r := by
  have hh (f : induced T₀ B π (parameter d 0)) :
      r * (Ω' (permutedParameter w (parameter d 0))).val
        (source F E π' (permutedParameter w (parameter d 0)) (X.R.value (parameter d 0) f)) =
        (Ω (parameter d 0)).val (source F B π (parameter d 0) f) := by
    have he := h (source F B π (parameter d 0) f)
    rw [reindexedTarget_atParameter, Representation.Equiv.symm_apply_apply] at he
    exact he
  rw [hd] at hh
  exact hh

variable {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
    {ω' : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData (permutedShape B w)
      (permutedBlocks w π))}

/-- The integral identity suffices for the normalized value, with the full
inversion scalar and without any matching assumption on the blocks. -/
theorem ChamberEquation.scaled (h : X.ChamberEquation Ω Ω')
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F E π' ψ ν.val.measure ω' Ω')
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered (π i).representation) :
    X.ValueEquation Ω Ω' (∏ a ∈ permutationInversions B.length w, blockRatio F X.L X.D a) := by
  let d := descending B.length
  have hd := descending_positive w
  let I := permutationInversions B.length w
  obtain ⟨A, hA, _⟩ := hΩ.continues_origin d (descending_anti _)
  let x := X.lineOfJacquet (d := d) (χ := χ₀) (U := U₀) (S := Set.univ) (A := A)
    (fun z => Ω' (permutedParameter w (parameter d z)))
    (hΩ'.analytic_origin (permutedParameter w d)) (jacquetCell F B ν.val.measure) ω
    (fun z => Ω (parameter d z)) hA
  obtain ⟨t, ht⟩ := h.on_line hd I.nodup_toList I.toList_toFinset
  let y : X.Evaluations d I.toList :=
    ⟨x.U, x.χ, x.K, x.cell, x.ω, x.Ω, x.Ωw, x.S, x.A, t, x.source, Set.mem_univ _,
      ht, x.mero, x.regular⟩
  have hs := Operators.scaled (X := X) y I.nodup_toList I.toList_toFinset hd hπ
  refine value_of_scaled (d := d) (funext fun i => mul_zero (d i)) ?_
  intro f
  exact DFunLike.congr_fun hs f

/-- Ordinary matching makes the residual product one. -/
theorem ChamberEquation.stable (h : X.ChamberEquation Ω Ω')
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F E π' ψ ν.val.measure ω' Ω')
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (π (w i))) : X.ValueEquation Ω Ω' 1 := by
  have hsc := h.scaled hΩ hΩ' hπ
  rw [PairTable.stable hπ hw X.presentation.factors X.dual] at hsc
  exact hsc

/-- The same conclusion for the reversed pinned matching. -/
theorem ChamberEquation.twisted (h : X.ChamberEquation Ω Ω') {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c)
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F E π' ψ ν.val.measure ω' Ω')
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev))) :
    X.ValueEquation Ω Ω' 1 := by
  have hsc := h.scaled hΩ hΩ' hπ
  rw [PairTable.twisted pinnedPairTransport c hc hcont hπ hw X.presentation.factors X.dual] at hsc
  exact hsc

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
