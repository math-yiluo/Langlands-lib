import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeHolomorphy
import Langlands.Representation.NormalizedIntertwining.NormalizedRangeChain
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramImage

/-!
# Equality of the images of `A₂` and `A₃` in the generic segment diagram (MW §I.11)
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- The image of every value of `N(β, yZ, yz)` lies in the image of every value of
`N(βy, Z, z)`. -/
def ChainRangeLe {N : ℕ} {B : BlockShape N}
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (z : Fin B.length → ℂ)
    (y β : Equiv.Perm (Fin B.length)) : Prop :=
  ∀ A A', IsNormalizedValue F ψ ν (B := permutedShape B y) β (permutedBlocks y Z)
      (permutedParameter y z) A →
    IsNormalizedValue F ψ ν (β * y) Z z A' → ∀ f, ∃ g, A' g = A f

/-- `ChainRangeLe` is invariant under heterogeneous equality of all its data, also when the
rank changes. -/
theorem chainRangeLe_transport {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B')
    {Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {Z' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hZ : HEq Z Z')
    {z : Fin B.length → ℂ} {z' : Fin B'.length → ℂ} (hz : HEq z z')
    {y β : Equiv.Perm (Fin B.length)} {y' β' : Equiv.Perm (Fin B'.length)}
    (hy : HEq y y') (hβ : HEq β β') :
    ChainRangeLe ψ ν Z z y β → ChainRangeLe ψ ν Z' z' y' β' := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hβ
  exact id

omit [Fact p.Prime] in
/-- Within one segment, the copies are listed in increasing positions. -/
theorem segmentPosition_lt_of_lt {m : ℕ} (k : Fin m → ℕ) (i : Fin m) {c₁ c₂ : Fin (k i + 1)}
    (h : c₁ < c₂) : segmentPosition k ⟨i, c₁⟩ < segmentPosition k ⟨i, c₂⟩ := by
  rw [segmentPosition_symm_lt_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Or.inr ⟨rfl, h⟩

set_option maxHeartbeats 4000000 in
/-- The square-integrable case of MW §I.8, Lemma, in the form
`SquareIntegrableSegmentDiagramStatement`, for full values: for square-integrable segments
satisfying its hypotheses (a) and (c) with `σ` the identity, the image of `N(w, w'π', w'λ'(s))` lies
in the image of `N(ww', π', λ'(s))`. The heads `J` required by
`SquareIntegrableSegmentDiagramStatement` are the images of the segment reversals. -/
theorem squareIntegrableSegment_chainRangeLe
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    {m : ℕ} (n k : Fin m → ℕ)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n l + 1) F.Carrier))
    (hδ : ∀ l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ l).representation ∧ IsUnitarizable (δ l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -1 < (s i - s j).re) :
    ChainRangeLe ψ ν (B := permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k δ))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s)) w'
      (segmentReversal k) := by
  intro A A' hA hA' f
  let T := F.canonicalTopologicalData
  let _ := T.topology
  -- The heads: images of the segment reversals.
  have hJex (i : Fin m) : ∃ A₀, IsNormalizedValue F ψ ν
      (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
      Fin.revPerm (fun _ => δ i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A₀ := by
    refine IsNormalizedHolomorphicAt.exists_value
      (normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) (fun _ => δ i)
        (fun _ => ⟨(hδ i).1, (hδ i).2.2.isAdmissible, (hδ i).2.1, (hδ i).2.2⟩) Fin.revPerm _ ?_)
    intro ij hij
    have hlt : ij.1 < ij.2 := ((mem_permutationInversions_iff _ _ _).mp hij).1
    have hlt' : ((ij.1 : ℕ) : ℝ) < ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  choose A₀ hA₀ using hJex
  let J : Blocks.{uF, max uF uV} T (segmentBlockShape n k) := fun i =>
    SmoothRep.subrepresentation _ (A₀ i).range
  have hJ (i : Fin m) : ∃ A₁, IsNormalizedValue F ψ ν
      (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
      Fin.revPerm (fun _ => δ i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A₁ ∧
      Nonempty (A₁.range.toRepresentation.Equiv (J i).representation) :=
    ⟨A₀ i, hA₀ i, ⟨Representation.Equiv.refl _⟩⟩
  -- Affine forms of the parameter maps.
  let c (i : Fin (segmentShape n k).length) : ℂ :=
    let x := (segmentPosition k).symm (w' i)
    (((k x.1 : ℝ) / 2 - (x.2 : ℕ) : ℝ) : ℂ)
  let e (i : Fin (segmentShape n k).length) (j : Fin m) : ℤ :=
    if ((segmentPosition k).symm (w' i)).1 = j then 1 else 0
  let lam' := fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)
  have haff (t : Fin m → ℂ) : lam' t = fun i => c i + ∑ j, (e i j : ℂ) * t j := by
    funext i
    let l := ((segmentPosition k).symm (w' i)).1
    change c i + t l = c i + ∑ j, (e i j : ℂ) * t j
    apply congrArg (c i + ·)
    symm
    rw [Finset.sum_eq_single l]
    · simp [e, l]
    · intro j _ hj
      simp [e, show l ≠ j from Ne.symm hj, l]
    · simp
  let lam := fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w' (lam' t)
  have haff₂ (t : Fin m → ℂ) :
      lam t = fun i => c (w'⁻¹ i) + ∑ j, (e (w'⁻¹ i) j : ℂ) * t j := by
    funext i
    exact congrFun (haff t) (w'⁻¹ i)
  obtain ⟨P, hP, hreg, rfl⟩ := hA
  obtain ⟨P', hP', hreg', rfl⟩ := hA'
  have hres₂ := isValueAt_restricted_of_isRegularAt hP lam (fun i => c (w'⁻¹ i))
    (fun i j => e (w'⁻¹ i) j) haff₂ (s := s) hreg
  have hres₃ := isValueAt_restricted_of_isRegularAt hP' lam' c e haff (s := s) hreg'
  unfold SquareIntegrableSegmentDiagramStatement at hD
  have hDiagram := @hD p ‹Fact p.Prime› F ψ ν m n k δ hδ J hJ 1 w' s
  have hOut := hDiagram ha (fun i _ _ h => segmentPosition_lt_of_lt k i h) hc
  rcases hOut with ⟨E, _, _, hrange, _, _, _, _, _, _, hN, hsmall⟩
  obtain ⟨Aσ, hAσ⟩ := exists_valueAt hN
  obtain ⟨_, honto, _⟩ := hsmall _ Aσ hres₃ hAσ
  have hmem : P.value (lam s) f ∈ (E s).range.toSubmodule := by
    rw [hrange s _ hres₂]
    exact ⟨f, rfl⟩
  obtain ⟨h, hh⟩ := hmem
  obtain ⟨g, hg⟩ := honto h
  exact ⟨g, (inducedEval_ext fun x => (hg x).symm).trans hh⟩

set_option maxHeartbeats 4000000 in
/-- The chain of `NormalizedRangeChain` with the composite permutations given by equations:
if `σ₂ = γβα` and `σ₃ = σ₂μ`, an equivalence of the target representations carries the image of
`N(σ₂, μZ, μz)` into the image of `N(σ₃, Z, z)`. -/
theorem normalized_rangeEquiv_of_chain (hcoc : NormalizedCocycleStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hZ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z i).representation ∧ (Z i).IsAdmissible)
    (z : Fin B.length → ℂ) (μ α β γ y₁ σ₂ σ₃ : Equiv.Perm (Fin B.length))
    (hy₁ : y₁ = α * μ) (hσ₂ : σ₂ = γ * β * α) (hσ₃ : σ₃ = σ₂ * μ)
    (hα : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B μ) α (permutedBlocks μ Z)
      (permutedParameter μ z))
    (hγβ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B y₁) (γ * β)
      (permutedBlocks y₁ Z) (permutedParameter y₁ z))
    (hβ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B y₁) β
      (permutedBlocks y₁ Z) (permutedParameter y₁ z))
    (hγ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (permutedShape B y₁) β) γ
      (permutedBlocks (B := permutedShape B y₁) β (permutedBlocks y₁ Z))
      (permutedParameter (B := permutedShape B y₁) β (permutedParameter y₁ z)))
    (hβy : IsNormalizedHolomorphicAt F ψ ν (β * y₁) Z z)
    (hSI : ChainRangeLe ψ ν Z z y₁ β)
    (Y₂ : InducedMap F.canonicalTopologicalData (permutedShape B μ) (permutedBlocks μ Z)
      (permutedParameter μ z)
      (permutedBlocks (B := permutedShape B μ) σ₂ (permutedBlocks μ Z))
      (permutedParameter (B := permutedShape B μ) σ₂ (permutedParameter μ z)))
    (Y₃ : InducedMap F.canonicalTopologicalData B Z z (permutedBlocks σ₃ Z)
      (permutedParameter σ₃ z))
    (hY₂ : IsNormalizedValue F ψ ν (B := permutedShape B μ) σ₂ (permutedBlocks μ Z)
      (permutedParameter μ z) Y₂)
    (hY₃ : IsNormalizedValue F ψ ν σ₃ Z z Y₃) :
    letI := F.canonicalTopologicalData.topology
    ∃ dst : (induced F.canonicalTopologicalData (permutedShape (permutedShape B μ) σ₂)
        (permutedBlocks (B := permutedShape B μ) σ₂ (permutedBlocks μ Z))
        (permutedParameter (B := permutedShape B μ) σ₂ (permutedParameter μ z))).representation.Equiv
      (induced F.canonicalTopologicalData (permutedShape B σ₃) (permutedBlocks σ₃ Z)
        (permutedParameter σ₃ z)).representation,
      ∀ f, ∃ g, Y₃ g = dst (Y₂ f) := by
  subst hσ₃ hσ₂
  exact ⟨Representation.Equiv.refl _, normalized_range_le_of_chain hcoc Z hZ z μ α β γ y₁ hy₁
    hα hγβ hβ hγ hβy hSI Y₂ Y₃ hY₂ hY₃⟩

end Langlands.NormalizedIntertwining
