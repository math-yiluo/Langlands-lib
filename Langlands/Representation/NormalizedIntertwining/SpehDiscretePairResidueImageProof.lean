import Langlands.Representation.NormalizedIntertwining.ThreeBlockMoveLastScaling
import Langlands.Representation.NormalizedIntertwining.RefinementScaledValue
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairOuterVanishing
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairOuterKernel
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueInduction
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitAssembly
import Langlands.Representation.NormalizedIntertwining.DiscretePairSimplePoleProof
import Langlands.Representation.Classification.TadicLengthOneParameters
import Langlands.Correspondence.AutomorphicGammaGerm

/-!
# The residue image for a Speh block and a square-integrable block

The split embedding carries the residue of the coarse swap into the
scaled value for three blocks. The latter factors through the product
of the replacement segment heads with the shorter Speh block.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis Shahidi Parabolic Classification
  PadicField.TopologicalData QuotientImage

universe uF uV

section

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

local notation "T" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T).topology

private abbrev polarFactor {ι : Type} (q : ℕ) (i j : ι) (z : ℂ) (v : ι → ℂ) : ℂ :=
  1 - RankinSelberg.spectralPoint q ((v i - v j) - z)

private theorem polarFactor_entire {ι : Type} [Fintype ι] (i j : ι) (z : ℂ) :
    IsEntire (polarFactor (T).residueCardinality i j z) := by
  have harg : IsEntire (fun v : ι → ℂ => (v i - v j) - z) :=
    ((IsEntire.coord i).sub (IsEntire.coord j)).sub (IsEntire.const z)
  refine (IsEntire.const 1).sub ?_
  intro v hv
  have h := RankinSelberg.analyticAt_polynomial_spectralPoint (T).residueCardinality
    (T).residueCardinality_gt_one Polynomial.X ((v i - v j) - z)
  simpa only [Function.comp_def, Polynomial.eval_X] using
    h.comp (f := fun w : ι → ℂ => w i - w j - z) (x := v) (harg v hv)

private theorem isSegmentHead_of_rankCast {m n : ℕ} (h : m = n)
    (Δ : (T).Segment.{max uF uV, uF}) (hΔ : Δ.degree = n) (hΔ₀ : Δ.degree = m)
    (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (e : (h ▸ A) ≅ D) (hhead : (T).IsSegmentHead Δ (hΔ.symm ▸ D)) :
    (T).IsSegmentHead Δ (hΔ₀.symm ▸ A) := by
  subst h
  subst hΔ
  exact hhead.of_equiv (SmoothRep.equivOfIso e.symm)

private theorem segmentProperties_spehZero {n : ℕ} (hn : 0 < n)
    {δ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hδ : Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
      (T).IsSquareIntegrable δ.representation)
    {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((0 + 1) * n) F.Carrier)}
    (hA : IsSpehBlock F ψ ν hn δ 0 A)
    (Δ : (T).Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (hhead : (T).IsSegmentHead Δ (hΔ.symm ▸ δ)) (hΔ₀ : Δ.degree = (0 + 1) * n) :
    (Representation.IsIrreducible A.representation ∧ IsUnitarizable A.representation ∧
      (T).IsSquareIntegrable A.representation) ∧ (T).IsSegmentHead Δ (hΔ₀.symm ▸ A) := by
  have hS := isSpeh_of_isSpehBlock ψ ν hn hδ hA
  refine ⟨blockProperties_lengthOneSpeh F T (spehBlockDatum hn δ 0) A hS rfl, ?_⟩
  have hn₀ : (spehBlockDatum hn δ 0).degree = (spehBlockDatum hn δ 0).rank := by
    exact one_mul n
  obtain ⟨e⟩ := (spehLengthOneComparison F T (spehBlockDatum hn δ 0) hn₀ A rfl hS.1).mp hS
  exact isSegmentHead_of_rankCast hn₀ Δ hΔ hΔ₀ A δ e hhead

set_option maxHeartbeats 6000000 in
private theorem outerPair_scaledValueFactors {n n' m m' : ℕ}
    (hm : m = n) (hm' : m' = n') (h₀ : 0 < m) (h₁ : 0 < m')
    (J : Blocks.{uF, max uF uV} T (twoBlocks m m' h₀ h₁))
    (hJ : IsUnitarySquareIntegrableBlocks.{uF, uV} T J)
    (Δ Δ' : (T).Segment.{max uF uV, uF}) (hΔ : Δ.degree = m) (hΔ' : Δ'.degree = m')
    (hhead : (T).IsSegmentHead Δ (hΔ.symm ▸ J 0))
    (hhead' : (T).IsSegmentHead Δ' (hΔ'.symm ▸ J 1))
    (ρ : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (hρu : IsUnitarizable ρ.obj.representation) (hρ'u : IsUnitarizable ρ'.obj.representation)
    (a : ℕ) (s : Fin 2 → ℂ) (hs : IsSpehDiscretePairPoint F Δ Δ' ρ ρ' (a + 1) s)
    (hle : a + 1 ≤ min Δ.length Δ'.length)
    (e : (T).SegmentProductDatum.{max uF uV, uF} (n + n'))
    (he : e.multisegment =
      (↑(complexTwistSegment T (s 0 + ((a : ℂ) + 1) / 2) (spehDiscreteResidueUnion Δ Δ' a) ::
        ((spehDiscreteResidueOptionalIntersection F Δ Δ' a).map
          (complexTwistSegment T (s 0 + ((a : ℂ) + 1) / 2))).toList) :
        (T).Multisegment.{max uF uV, uF}))
    (heHeads : e.HasSegmentHeads)
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + m') F.Carrier))
    (hE : HEq e.induced E) :
    let t : Fin 2 → ℂ := ![s 0 - ((a : ℂ) + 1) / 2, s 1]
    HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν) (Equiv.swap 0 1) J
      (polarFactor (T).residueCardinality 0 1 (t 0 - t 1)) t E := by
  subst m m'
  obtain rfl := eq_of_heq hE
  have hcast : ((a + 1 : ℕ) : ℂ) = (a : ℂ) + 1 := by push_cast; rfl
  obtain ⟨P, Q, hP, hQ, hscale, hreverse⟩ :=
    spehDiscretePairOuterVanishing.{uF, uV} discretePairSimplePole p F ψ ν n n' h₀ h₁
      J hJ Δ Δ' hΔ hΔ' hhead hhead' ρ ρ' hρ hρ' hρu hρ'u (a + 1) s hs a.succ_pos hle
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let B' := permutedShape (twoBlocks n n' h₀ h₁) σ
  have hrev : (Fin.revPerm : Equiv.Perm (Fin B'.length)) = Equiv.swap (0 : Fin 2) 1 := by
    change (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1
    decide
  rw [hrev] at hreverse
  obtain ⟨R, hR, hRreg, hzero⟩ := hreverse
  dsimp only at hQ hscale hRreg hzero
  rw [hcast] at hQ hscale hRreg hzero
  let t : Fin 2 → ℂ := ![s 0 - ((a : ℂ) + 1) / 2, s 1]
  let t' := permutedParameter (B := twoBlocks n n' h₀ h₁) σ t
  obtain ⟨_, hker⟩ := spehDiscretePairReverseOuterKernel.{uF, uV} (ψ := ψ) (ν := ν) F
    h₀ h₁ J hJ Δ Δ' hΔ hΔ' hhead hhead' ρ ρ' hρ hρ' a s hs hle
  obtain ⟨w⟩ := hker (R.value t') ⟨R, hR, hRreg, rfl⟩ e he heHeads
  let d : (induced T (twoBlocks n n' h₀ h₁) J t).representation.IntertwiningMap
      (R.value t').ker.toRepresentation :=
    { toLinearMap := (Q.value t).toLinearMap.codRestrict (R.value t').ker.toSubmodule fun x => by
        change R.value t' (Q.value t x) = 0
        exact congrArg (fun k => k x) hzero
      isIntertwining' := fun b => LinearMap.ext fun x =>
        Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (Q.value t) b x) }
  refine ⟨P, Q, hP, hQ, hscale, w.toIntertwiningMap.comp d,
    (subrepresentationSubtype (R.value t').ker).comp w.symm.toIntertwiningMap, ?_⟩
  apply DFunLike.ext
  intro x
  exact congrArg Subtype.val (w.symm_apply_apply (d x)).symm

private def EmbeddedScaledValueFactors {N : ℕ} {B : BlockShape N}
    (σ : Equiv.Perm (Fin B.length)) (J : Blocks.{uF, max uF uV} T B)
    (g : (Fin B.length → ℂ) → ℂ) (s : Fin B.length → ℂ)
    (W : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)) : Prop :=
  ∀ P Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ),
    IsNormalizedPresentation F ψ ν σ J P → Q.IsRegularAt s →
    (∀ v, P.denAt v • Q.num v = (Q.denAt v * g v) • P.num v) →
    ∃ (Y : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
      (D : (induced T (permutedShape B σ) (permutedBlocks σ J)
        (permutedParameter σ s)).representation.IntertwiningMap Y.representation)
      (j : W.representation.IntertwiningMap Y.representation)
      (d : (induced T B J s).representation.IntertwiningMap W.representation),
      Function.Injective D ∧ D.comp (Q.value s) = j.comp d

private theorem embeddedScaledValueFactors_congr {N N' : ℕ} (hN : N = N')
    {B : BlockShape N} {B' : BlockShape N'} (hB : HEq B B')
    {J : Blocks.{uF, max uF uV} T B} {J' : Blocks.{uF, max uF uV} T B'} (hJ : HEq J J')
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)} (hσ : HEq σ σ')
    {g : (Fin B.length → ℂ) → ℂ} {g' : (Fin B'.length → ℂ) → ℂ} (hg : HEq g g')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {W : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {W' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)} (hW : HEq W W') :
    EmbeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) σ J g s W →
      EmbeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) σ' J' g' s' W' := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hW
  exact id

private theorem groupedProduct_congr {m m' q N N' : ℕ}
    (hm : m = m') (hN : N = N') (h₀ : 0 < m) (h₀' : 0 < m') (hq : 0 < q)
    (h : m + q = N) (h' : m' + q = N')
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (E' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier)) (hE : HEq E E')
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    HEq (induced T (spehDiscreteResidueBoundaryShape m q h₀ hq h) (pairSmoothFamily T E C) 0)
      (induced T (spehDiscreteResidueBoundaryShape m' q h₀' hq h') (pairSmoothFamily T E' C) 0) := by
  subst hm hN
  obtain rfl := eq_of_heq hE
  rfl

set_option maxHeartbeats 6000000 in
private theorem embeddedScaledValueFactors_of_refinement {N : ℕ} {B : BlockShape N}
    (S : BlockRefinement B) {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} T B} {ξ : Blocks.{uF, max uF uV} T (B.flatten S)}
    (v : Fin (B.flatten S).length → ℂ)
    (f : FixedRefinementStageMaps T (B.flatten S) B S (B.flattenBlockEquiv S)
      (flatten_size_symm S) (J := π) (ξ := ξ) (v := v))
    (hf : ∀ i, Function.Injective (f i))
    (hchamber : ∀ r : ℝ, ∃ d : ℝ, ∀ t ∈ convergenceChamber σ d,
      affineExponents (flattenOuter S) v t ∈ convergenceChamber (refinedPermutation B S σ) r)
    (hfac : ∀ L e Lf ef, IsInversionPairFactors F ψ ν σ π L e →
      IsInversionPairFactors F ψ ν (refinedPermutation B S σ) ξ Lf ef →
      ∃ d : ℝ, ∀ t ∈ convergenceChamber σ d, normalizingNumerator T σ L t ≠ 0 ∧
        normalizingNumerator T (refinedPermutation B S σ) Lf (affineExponents (flattenOuter S) v t) =
          normalizingNumerator T σ L t ∧
        normalizingDenominator T (refinedPermutation B S σ) Lf ef
            (affineExponents (flattenOuter S) v t) = normalizingDenominator T σ L e t)
    (g : (Fin (B.flatten S).length → ℂ) → ℂ) (hg : IsEntire g) (s : Fin B.length → ℂ)
    (W : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (h : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (refinedPermutation B S σ) ξ g (affineExponents (flattenOuter S) v s) W) :
    EmbeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) σ π
      (fun t => g (affineExponents (flattenOuter S) v t)) s W := by
  intro P Q hP hQ hscale
  obtain ⟨R, V, hR, hV, hsc, d, j, hfactor⟩ := h
  have hcomparison := refinementScaledValue.{uF, uV} (ψ := ψ) (ν := ν) (π := π)
    (ξ := ξ) (σ := σ) S
  unfold RefinementScaledValueStatement at hcomparison
  obtain ⟨A, D, hD, hcomm⟩ := hcomparison v f hf hchamber hfac
    P Q R V g hg hP hR hscale hsc s hQ hV
  refine ⟨_, D, j, d.comp A, hD, ?_⟩
  rw [hcomm, hfactor]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem firstSplit_embeddedScaledValueFactors {m q n : ℕ}
    (hm : 0 < m) (hq : 0 < q) (hn : 0 < n)
    (π : Blocks.{uF, max uF uV} T (twoBlocks (m + q) n (Nat.add_pos_left hm q) hn))
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks m q hm hq))
    (hπ₁ : Representation.IsIrreducible (π 1).representation ∧ (π 1).IsAdmissible)
    (hρ : ∀ i, Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x s : Fin 2 → ℂ)
    (f : letI := (T).topology
      (π 0).representation.IntertwiningMap
        ((T).normalizedParabolicInduced (twoBlocks m q hm hq)
          (FiniteTensor.externalSmoothObject (twistedBlocks T (twoBlocks m q hm hq) ρ x)).representation))
    (hf : Function.Injective f)
    (hfac : IsPairFactorSplitting.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1)
      (ρ 0) (contragredientBlock π 1) (ρ 1) (contragredientBlock π 1) (x 0) (x 1))
    (hshort : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1)
      (pairBlocks hq hn (ρ 1) (π 1)) ![s 0 + x 1, s 1])
    (g : (Fin 2 → ℂ) → ℂ) (hg : IsEntire (fun v : Fin 3 → ℂ => g ![v 0, v 2]))
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + n) F.Carrier))
    (hpair : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν) (Equiv.swap 0 1)
      (pairBlocks hm hn (ρ 0) (π 1)) g ![s 0 + x 0, s 1] E) :
    let hN : m + n + q = m + q + n := by omega
    let B := spehDiscreteResidueBoundaryShape (m + n) q (Nat.add_pos_left hm n) hq hN
    let w := s 0 + x 1
    let C := (ρ 1).twist ((T).determinantComplexPower q w) ((T).isOpen_ker_determinantComplexPower q w)
    let W := induced T B (pairSmoothFamily T E C) 0
    EmbeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) (Equiv.swap 0 1) π
      (fun t => g ![t 0 + x 0, t 1 + 0]) s W := by
  intro hN B w C W
  let B₀ := twoBlocks (m + q) n (Nat.add_pos_left hm q) hn
  let R₁ : BlockRefinement B₀ := rightRefinement m q n hm hq hn
  let δ := firstSplitBlocks m q n hm hq hn π ρ
  let ξ := flattenedSmoothFamily F T B₀ R₁ δ
  let y := firstSplitParameter m q n hm hq hn x
  let v := flattenedParameter R₁ y
  let b₀ := firstSplitStageMaps.{uF, uV} m q n hm hq hn π ρ x f hf
  let fs := flattenedStageMaps.{uF, max uF uV} T R₁ (π := π) δ y b₀.1 b₀.2
  have h := firstSplit_scaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) hm hq hn π ρ hπ₁ hρ
    (pairBlocks hm hn (ρ 0) (π 1)) rfl rfl (pairBlocks hq hn (ρ 1) (π 1)) rfl rfl
    x s hshort g E hpair
  let gFine : (Fin (B₀.flatten R₁).length → ℂ) → ℂ := fun t : Fin 3 → ℂ => g ![t 0, t 2]
  have hgFine : IsEntire gFine := hg
  have hFine : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (refinedPermutation B₀ R₁ (Equiv.swap (0 : Fin 2) 1)) ξ gFine
      (affineExponents (flattenOuter R₁) v s) W := h
  have hresult : EmbeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) (Equiv.swap 0 1) π
      (fun t => gFine (affineExponents (flattenOuter R₁) v t)) s W := by
    with_reducible
      exact embeddedScaledValueFactors_of_refinement.{uF, uV} (ψ := ψ) (ν := ν)
        (B := B₀) (π := π) (ξ := ξ) (σ := Equiv.swap (0 : Fin 2) 1) R₁ v fs.1 fs.2
        (firstSplit_chamber m q n hm hq hn x)
        (firstSplit_factors.{uF, uV} m q n hm hq hn π ρ x hfac) gFine hgFine s W hFine
  have hscalar : (fun t => gFine (affineExponents (flattenOuter R₁) v t)) =
      (fun t : Fin 2 → ℂ => g ![t 0 + x 0, t 1 + 0]) := by
    funext t
    apply congrArg g
    funext i
    fin_cases i <;> rfl
  rw [← hscalar]
  exact hresult

end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 35000000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The residue of MW §I.6.2 (i), after the split target embedding, factors through
the replacement segment heads induced with the shorter Speh block. -/
theorem spehDiscretePairResidueImage : SpehDiscretePairResidueImageStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρ'u hhead'
    k J hJ₀ hJ₁ hbelow s hs a hk hle σ P Q hP hQ hscale
  let T := F.canonicalTopologicalData
  let := T.topology
  subst k
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  let m := (0 + 1) * (n₀ + 1)
  let b := (a + 1) * (n₀ + 1)
  let c := (0 + 1) * n'
  have hm : 0 < m := Nat.mul_pos (Nat.succ_pos 0) hn
  have hb : 0 < b := Nat.mul_pos a.succ_pos hn
  have hc : 0 < c := Nat.mul_pos (Nat.succ_pos 0) hn'
  have hJpos : 0 < (a + 1 + 1) * (n₀ + 1) := Nat.mul_pos (a + 1).succ_pos hn
  have hm₀ : m = n₀ + 1 := one_mul _
  have hc₀ : c = n' := one_mul _
  have hsplit : (a + 1 + 1) * (n₀ + 1) = m + b := by
    change (a + 1 + 1) * (n₀ + 1) = (0 + 1) * (n₀ + 1) + (a + 1) * (n₀ + 1)
    rw [Nat.add_mul, add_comm]
  have hst : (a + 1 + 1) * (n₀ + 1) = (0 + a + 1 + 1) * (n₀ + 1) := by
    rw [zero_add]
  obtain ⟨V, hV⟩ := exists_heq_smoothRep hst (J 0)
  obtain ⟨V', hV'⟩ := exists_heq_smoothRep hsplit (J 0)
  have hVs : IsSpehBlock F ψ ν hn δ (0 + a + 1) V :=
    isSpehBlock_of_heq F ψ ν (by rw [zero_add]) hV hJ₀
  have hVV' : HEq V V' := hV.symm.trans hV'
  obtain ⟨ξ, hξ₀, hξ₁, f, hf⟩ :=
    exists_spehBlock_split_embedding.{uF, uV} ψ ν n₀ 0 a δ hδ V hVs V' hVV'
  let π := pairBlocks (Nat.add_pos_left hm b) hc V' (J 1)
  let L := pairBlocks hm hc (ξ 0) (J 1)
  let H := pairBlocks hb hc (ξ 1) (J 1)
  let x := spehSplitShift 0 a
  have hx₀ : x 0 = -(((a : ℂ) + 1) / 2) := by
    change ((-(((a : ℝ) + 1) / 2) : ℝ) : ℂ) = _
    push_cast
    rfl
  have hx₁ : x 1 = (1 : ℂ) / 2 := by norm_num [x, spehSplitShift]
  have hirr₁ := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn' hδ' hJ₁
  have hξ : ∀ i, Representation.IsIrreducible (ξ i).representation ∧ (ξ i).IsAdmissible := by
    intro i
    fin_cases i
    · exact isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hξ₀
    · exact isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hξ₁
  have hfac := (isPairFactorSplitting_spehLeft ψ ν hn hn'
    (isSpeh_of_isSpehBlock ψ ν hn hδ hVs) (isSpeh_of_isSpehBlock ψ ν hn hδ hξ₀)
    (isSpeh_of_isSpehBlock ψ ν hn hδ hξ₁) (isSpeh_of_isSpehBlock ψ ν hn' hδ' hJ₁)).congr_left
      (hst.symm.trans hsplit) hVV'
  let sShort : Fin 2 → ℂ := ![s 0 + x 1, s 1]
  have hsShort : IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' a sShort := by
    have him : (sShort 0 - sShort 1).im = (s 0 - s 1).im := by
      change (s 0 + x 1 - s 1).im = _
      rw [hx₁]
      norm_num [Complex.sub_im, Complex.add_im, Complex.div_im]
    refine ⟨?_, ?_⟩
    · simp only [him]
      exact hs.1
    · change (s 0 + x 1).re + (a : ℝ) / 2 + _ = (s 1).re
      have he := hs.2
      change (s 0).re + ((a + 1 : ℕ) : ℝ) / 2 + _ = (s 1).re at he
      rw [hx₁]
      norm_num [Nat.cast_add, Complex.add_re, Complex.div_re] at he ⊢
      linarith only [he]
  have hshort : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) H sShort :=
    hbelow a (Nat.lt_succ_self a) H hξ₁ hJ₁ sShort hsShort
  have hRank : Δ'.rank = Δ.rank := by
    obtain ⟨h, _⟩ := hs.1
    exact h
  let N := (a + 1 + 1) * (n₀ + 1) + c
  have hN : ((n₀ + 1) + n') + b = N := by
    change (n₀ + 1) + n' + b = (a + 1 + 1) * (n₀ + 1) + c
    rw [hsplit, hm₀, hc₀]
    ac_rfl
  obtain ⟨e, B, K, u, he, heHeads, hImage, ⟨eProd⟩⟩ :=
    spehDiscretePairResidueInduction.{uF, uV} p F ψ ν (n₀ + 1) n' hn δ Δ Δ' a s (ξ 1)
      hΔ hΔ' hRank hle hξ₁ hN
  have hmc : (n₀ + 1) + n' = m + c := (congrArg₂ Nat.add hm₀ hc₀).symm
  obtain ⟨E, hE⟩ := exists_heq_smoothRep hmc e.induced
  have hΔ₀ : Δ.degree = m := hΔ.trans hm₀.symm
  have hΔ₁ : Δ'.degree = c := hΔ'.trans hc₀.symm
  obtain ⟨hL₀, hhead₀⟩ := segmentProperties_spehZero hn hδ hξ₀ Δ hΔ hhead hΔ₀
  obtain ⟨hL₁, hhead₁⟩ := segmentProperties_spehZero hn' hδ' hJ₁ Δ' hΔ' hhead' hΔ₁
  have hL : IsUnitarySquareIntegrableBlocks.{uF, uV} T L := by
    intro i
    fin_cases i
    · exact ⟨hL₀.1, (hξ 0).2, hL₀.2⟩
    · exact ⟨hL₁.1, hirr₁.2, hL₁.2⟩
  let t : Fin 2 → ℂ := ![s 0 - ((a : ℂ) + 1) / 2, s 1]
  let g := polarFactor T.residueCardinality (0 : Fin 2) 1 (t 0 - t 1)
  have ht : (![s 0 + x 0, s 1] : Fin 2 → ℂ) = t := by
    simp only [t, hx₀, sub_eq_add_neg]
  have hPair : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν) (Equiv.swap 0 1)
      L g ![s 0 + x 0, s 1] E := by
    rw [ht]
    exact outerPair_scaledValueFactors.{uF, uV} hm₀ hc₀ hm hc L hL Δ Δ' hΔ₀ hΔ₁
      hhead₀ hhead₁ ρ ρ' hρ hρ' hρu hρ'u a s hs hle e he heHeads E hE
  have hg : IsEntire (fun v : Fin 3 → ℂ => g ![v 0, v 2]) :=
    polarFactor_entire (F := F) (0 : Fin 3) 2 (t 0 - t 1)
  have hFine := firstSplit_embeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν)
    hm hb hc π ξ hirr₁ hξ x s f hf hfac hshort g hg E hPair
  let w := s 0 + x 1
  let w₀ := s 0 + ((a : ℂ) + 1) / 2 - (a : ℂ) / 2
  have hw : w = w₀ := by
    change s 0 + x 1 = s 0 + ((a : ℂ) + 1) / 2 - (a : ℂ) / 2
    rw [hx₁]
    ring
  let C := (ξ 1).twist (T.determinantComplexPower b w) (T.isOpen_ker_determinantComplexPower b w)
  let C₀ := (ξ 1).twist (T.determinantComplexPower b w₀) (T.isOpen_ker_determinantComplexPower b w₀)
  have hC : C = C₀ := by dsimp only [C, C₀]; rw [hw]
  have hNf : m + b + c = N := congrArg (· + c) hsplit.symm
  have hNb : m + c + b = m + b + c := by omega
  let Bf := spehDiscreteResidueBoundaryShape (m + c) b (Nat.add_pos_left hm c) hb hNb
  let B₀ := spehDiscreteResidueBoundaryShape ((n₀ + 1) + n') b (Nat.add_pos_left hn n') hb hN
  let W := induced T Bf (pairSmoothFamily T E C) 0
  let W₀ := induced T B₀ (pairSmoothFamily T e.induced C₀) 0
  have hW : HEq W W₀ := by
    change HEq (induced T Bf (pairSmoothFamily T E C) 0) W₀
    rw [hC]
    exact groupedProduct_congr hmc.symm hNf (Nat.add_pos_left hm c) (Nat.add_pos_left hn n') hb
      hNb hN E e.induced hE.symm C₀
  have hBf := (twoBlocks_heq hJpos hc (Nat.add_pos_left hm b) hc hsplit rfl).symm
  have hπJ : HEq π J := ((heq_of_eq (eq_pairBlocks hJpos hc J)).trans
    (pairBlocks_heq hJpos hc (Nat.add_pos_left hm b) hc hsplit rfl hV' HEq.rfl)).symm
  let g₀ := polarFactor T.residueCardinality (0 : Fin 2) 1 (s 0 - s 1)
  have hscalar : (fun v : Fin 2 → ℂ => g ![v 0 + x 0, v 1 + 0]) = g₀ := by
    funext v
    change 1 - RankinSelberg.spectralPoint T.residueCardinality
      ((v 0 + x 0 - (v 1 + 0)) - (s 0 - ((a : ℂ) + 1) / 2 - s 1)) = g₀ v
    rw [hx₀, add_zero]
    exact congrArg (fun z => 1 - RankinSelberg.spectralPoint T.residueCardinality z) (by ring)
  have hCoarse : EmbeddedScaledValueFactors.{uF, uV} (ψ := ψ) (ν := ν) σ J g₀ s W₀ :=
    embeddedScaledValueFactors_congr hNf hBf hπJ HEq.rfl (heq_of_eq hscalar) HEq.rfl hW hFine
  obtain ⟨Y, D, j, d, hD, hcomm⟩ := hCoarse P Q hP hQ hscale
  refine ⟨B, K, u, hImage, Y, D, j.comp eProd.toIntertwiningMap,
    eProd.symm.toIntertwiningMap.comp d, hD, ?_⟩
  rw [hcomm]
  apply DFunLike.ext
  intro v
  exact congrArg j (eProd.apply_symm_apply (d v)).symm

end Langlands.NormalizedIntertwining
