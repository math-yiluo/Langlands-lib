import Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement
import Langlands.Shimura.PEL.HarrisPacketSummandCochainRootWeight
import Langlands.Shimura.PEL.HarrisPacketSummandCochainSourceLie
import Langlands.Shimura.PEL.HarrisCoefficientLieIrreducible

/-! # The Harris summand cohomology from the lowest compact type -/

noncomputable section

open Algebra NumberField Module
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura

open Langlands.Archimedean
open private offBlockIndices lastIndex from Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I]

/-- The positive noncompact root sum of the matrix-unit description agrees with the one indexed
by the off-block coordinates of the tangent quotient, and vanishes away from the distinguished
factor. -/
theorem harrisPositiveNoncompactRootSum_eq (d : I) (hn : 1 < n) (c : I → Fin n → ℤ) (i : I)
    (j : Fin n) :
    Langlands.RealReductive.Bridge.harrisPositiveNoncompactRootSum d c i j =
      if i = d then harrisUnitaryPositiveNoncompactRootSum hn (c d) j else 0 := by
  classical
  unfold Langlands.RealReductive.Bridge.harrisPositiveNoncompactRootSum
  by_cases hi : i = d
  · subst hi
    rw [ite_eq_left rfl]
    have hmem (a b : Fin n) : Langlands.RealReductive.Bridge.harrisRootVector i a b ∉
        harrisUnitaryCompactLie n I i ↔ ¬ (harrisUnitaryBlock a ↔ harrisUnitaryBlock b) := by
      change harrisUnitaryUnit i a b ∉ harrisUnitaryCompactLie n I i ↔ _
      rw [harrisUnitaryUnit_mem_compactLie_iff]
      simp
    let g : Fin n × Fin n → ℤ := fun p => (if j = p.1 then 1 else 0) - (if j = p.2 then 1 else 0)
    have hinj : Function.Injective (offBlockIndices hn) := by
      rintro (k | k) (k' | k') h
      · have := congrArg (fun p => (p.1 : Fin n).val) h
        simp only [offBlockIndices, Fin.val_castLE] at this
        exact congrArg Sum.inl (Fin.ext this)
      · have := congrArg (fun p => (p.1 : Fin n).val) h
        simp only [offBlockIndices, Fin.val_castLE, lastIndex] at this
        exact absurd this (Nat.ne_of_lt k.isLt)
      · have := congrArg (fun p => (p.1 : Fin n).val) h
        simp only [offBlockIndices, Fin.val_castLE, lastIndex] at this
        exact absurd this.symm (Nat.ne_of_lt k'.isLt)
      · have := congrArg (fun p => (p.2 : Fin n).val) h
        simp only [offBlockIndices, Fin.val_castLE] at this
        exact congrArg Sum.inr (Fin.ext this)
    have himage : (Finset.univ.filter fun p : Fin n × Fin n =>
        c i p.2 < c i p.1 ∧ ¬ (harrisUnitaryBlock p.1 ↔ harrisUnitaryBlock p.2)) =
        (positiveWeightIndices (harrisUnitaryTangentWeight hn (c i))).image (offBlockIndices hn) := by
      ext p
      obtain ⟨a, b⟩ := p
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, positiveWeightIndices, Finset.mem_filter,
        harrisUnitaryTangentWeight, sub_pos, harrisUnitaryBlock]
      constructor
      · rintro ⟨hlt, hblk⟩
        by_cases ha : a.val < n - 1
        · have hb : b.val = n - 1 := by
            have := b.isLt
            have : ¬ b.val < n - 1 := fun hb => hblk ⟨fun _ => hb, fun _ => ha⟩
            omega
          refine ⟨Sum.inl ⟨a.val, ha⟩, ?_, ?_⟩
          · have he : offBlockIndices hn (Sum.inl ⟨a.val, ha⟩) = (a, b) := by
              simp only [offBlockIndices, lastIndex, Prod.mk.injEq]
              exact ⟨Fin.ext rfl, Fin.ext hb.symm⟩
            rw [he]
            exact hlt
          · simp only [offBlockIndices, lastIndex, Prod.mk.injEq]
            exact ⟨Fin.ext rfl, Fin.ext hb.symm⟩
        · have hb : b.val < n - 1 := by
            by_contra hb
            exact hblk ⟨fun h => absurd h ha, fun h => absurd h hb⟩
          have ha' : a.val = n - 1 := by
            have := a.isLt
            omega
          refine ⟨Sum.inr ⟨b.val, hb⟩, ?_, ?_⟩
          · have he : offBlockIndices hn (Sum.inr ⟨b.val, hb⟩) = (a, b) := by
              simp only [offBlockIndices, lastIndex, Prod.mk.injEq]
              exact ⟨Fin.ext ha'.symm, Fin.ext rfl⟩
            rw [he]
            exact hlt
          · simp only [offBlockIndices, lastIndex, Prod.mk.injEq]
            exact ⟨Fin.ext ha'.symm, Fin.ext rfl⟩
      · rintro ⟨r, hr, he⟩
        rw [he] at hr
        refine ⟨hr, ?_⟩
        rcases r with k | k
        · simp only [offBlockIndices, lastIndex, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [Fin.val_castLE]
          intro h
          exact absurd (h.mp k.isLt) (lt_irrefl _)
        · simp only [offBlockIndices, lastIndex, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [Fin.val_castLE]
          intro h
          exact absurd (h.mpr k.isLt) (lt_irrefl _)
    have hlhs : (∑ a, ∑ b, if c i b < c i a ∧
        Langlands.RealReductive.Bridge.harrisRootVector i a b ∉ harrisUnitaryCompactLie n I i then
          ((if j = a then 1 else 0) - (if j = b then 1 else 0)) else (0 : ℤ)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
          c i p.2 < c i p.1 ∧ ¬ (harrisUnitaryBlock p.1 ↔ harrisUnitaryBlock p.2)), g p := by
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hmem]
      rfl
    rw [hlhs, himage, Finset.sum_image (fun r _ s _ h => hinj h)]
    rfl
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨-, hnot⟩
    exact absurd ((harrisUnitaryUnit_mem_compactLie_iff d i a b).mpr fun h => absurd h hi) hnot

end Langlands.Shimura

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] {n : I → ℕ} {V : Type*} [AddCommGroup V]
  [Module ℂ V]

/-- In an irreducible representation, two highest weight vectors for a regular grading have the
same pairing with the grading. -/
theorem pairing_eq_of_isProductHighestWeightVectorFor (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : IsIrreducibleLieRepresentation ξ) {c : ∀ i, Fin (n i) → ℝ}
    (hc : ∀ i, Function.Injective (c i)) {wt wt' : ∀ i, Fin (n i) → ℂ} {v v' : V}
    (hv : IsProductHighestWeightVectorFor ξ c wt v) (hv' : IsProductHighestWeightVectorFor ξ c wt' v')
    {l l' : ℤ} (hl : ∑ i, ∑ p, wt i p * (c i p : ℂ) = l)
    (hl' : ∑ i, ∑ p, wt' i p * (c i p : ℂ) = l') : l = l' := by
  have hdiag : ∀ (i : I) (a b : Fin (n i)), a ≠ b → productDiagonalGrading c i a b = 0 :=
    fun i a b hab => Matrix.diagonal_apply_ne _ hab
  have heig {w : ∀ i, Fin (n i) → ℂ} {x : V} (hx : IsProductHighestWeightVectorFor ξ c w x) :
      ξ (productDiagonalGrading c) x = (∑ i, ∑ p, w i p * (c i p : ℂ)) • x := by
    have h := hx.2.2 (productDiagonalGrading c) hdiag
    simp only [productDiagonalGrading, Matrix.diagonal_apply_eq] at h
    exact h
  have hle {w w' : ∀ i, Fin (n i) → ℂ} {x x' : V} (hx : IsProductHighestWeightVectorFor ξ c w x)
      (hx' : IsProductHighestWeightVectorFor ξ c w' x') {k k' : ℤ}
      (hk : ∑ i, ∑ p, w i p * (c i p : ℂ) = k) (hk' : ∑ i, ∑ p, w' i p * (c i p : ℂ) = k') :
      k' ≤ k := by
    by_contra hlt
    have hbot := (productDiagonalGrading_eigenspaces ξ hirr hc hx).2 (k' : ℂ)
      (by rw [hk]; simp only [Complex.intCast_re]; exact_mod_cast lt_of_not_ge hlt)
    have hmem : x' ∈ (ξ (productDiagonalGrading c)).eigenspace (k' : ℂ) := by
      rw [Module.End.mem_eigenspace_iff, heig hx', hk']
    rw [hbot] at hmem
    exact hx'.1 ((Submodule.mem_bot ℂ).mp hmem)
  exact le_antisymm (hle hv' hv hl' hl) (hle hv hv' hl hl')

end Langlands.Archimedean.Kostant

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n Places d₀
local notation "Kc" => harrisUnitaryCompact n Places d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "𝔨" => harrisUnitaryCompactLie n Places d₀
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "κᵤ" => (restrictCompactAction P.compactAction S hK).comp (ι).groupHom
local notation "ρS" => ((restrictLieAction P.lie S hL).comp (ι).lieHom).comp (𝔨).incl

local instance harrisPacketSummandLowestTypePlacesFintype : Fintype Places :=
  Fintype.ofFinite Places

/-- The compact Lie algebra action on a stable summand differentiates the compact group action
along tangent curves. -/
theorem hasDerivAt_harrisPacketSummandCompact (γ : ℝ → Kc) (X : 𝔲) (hX : X ∈ 𝔨)
    (hγ : (Q).IsTangent γ X) (x : S) (ℓ : S →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (κᵤ (γ t) x)) (ℓ (ρS ⟨X, hX⟩ x)) 0 := by
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend (p := S) ℓ
  have he (y : S) : ℓ y = ℓ' y := (LinearMap.congr_fun hℓ' y).symm
  simp only [he]
  exact P.isGKModule.2.2.1 _ _ (isTangent_actualUnitaryPairInclusion D C hγ)
    (x : P.finitePart.toSubmodule) ℓ'

/-- Every vector of a stable summand is finite for the compact group. -/
theorem isFiniteVector_harrisPacketSummandCompact (x : S) :
    FiniteVectors.IsFiniteVector κᵤ x := by
  have hfin : FiniteVectors.IsFiniteVector P.compactAction (x : P.finitePart.toSubmodule) :=
    P.isGKModule.1 x
  have : FiniteDimensional ℂ
      (FiniteVectors.orbitSpan P.compactAction (x : P.finitePart.toSubmodule)) := hfin
  have hle : (FiniteVectors.orbitSpan κᵤ x).map S.subtype ≤
      FiniteVectors.orbitSpan P.compactAction (x : P.finitePart.toSubmodule) := by
    rw [FiniteVectors.orbitSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan P.compactAction ((ι).groupHom g) x
  have : FiniteDimensional ℂ ((FiniteVectors.orbitSpan κᵤ x).map S.subtype) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.equiv
    ((FiniteVectors.orbitSpan κᵤ x).equivMapOfInjective S.subtype S.injective_subtype).symm

/-- Membership in the compact highest weight space of the lowest-type statement is the highest
weight condition for the compact Lie algebra. -/
theorem mem_harrisCompactHighestWeightSpace_iff (c : Places → Fin n → ℤ)
    (μ : Places → Fin n → ℂ) (x : S) :
    x ∈ Langlands.RealReductive.Bridge.harrisCompactHighestWeightSpace D C P S hL c μ ↔
      IsHarrisCompactHighest d₀ ρS c μ x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun X hX => h1 X X.2 hX, fun X hX => h2 X hX⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun X hXk hX => h1 ⟨X, hXk⟩ hX,
      fun X hX => h2 ⟨X, mem_harrisUnitaryCompactLie_of_diagonal d₀ hX⟩ hX⟩

/-! ## The compact source in coordinates -/

local notation "T" => HarrisUnitaryLieAlgebra n Places ⧸ LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "Vd" => Module.Dual ℂ (ℂ ⊗[L] W)


variable [FiniteDimensional L W]

set_option maxHeartbeats 4000000 in
/-- **The Harris summand cohomology from the lowest compact type.** Borel–Wallach II.5.2 for the
Harris summands (`HarrisDiscreteSeriesLowestKTypeStatement`) implies the cohomology formula
`HarrisPacketSummandCohomologyStatement` (Borel–Wallach II.5.3). -/
theorem harrisPacketSummandCohomology_of_lowestKType :
    Langlands.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement.{u,v,w,a,h} D C coeff →
      HarrisPacketSummandCohomologyStatement.{u,v,w,a,h} D C coeff := by
  intro hLK hirr χ hχ μ hμ P hP S hK hL hSirr q
  let κu := (restrictCompactAction P.compactAction S hK).comp (harrisPacketUnitaryPairInclusion D C).groupHom
  let ρs := ((restrictLieAction P.lie S hL).comp (harrisPacketUnitaryPairInclusion D C).lieHom).comp
    (harrisUnitaryCompactLie n (E →+* ℝ) C.distinguished).incl
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨⟨hPu, -⟩, hPχ, hπ⟩ := id hP
  obtain ⟨c, hc, hLKc⟩ := hLK hirr χ hχ μ hμ P hP S hK hL hSirr
  obtain ⟨v, weight, l, hv, hl, himp⟩ :=
    exists_harrisPacketSummandCohomology_finrank_of_compactTypeMatch D C coeff P S hK hL hirr χ
      hχ hPχ hPu hπ c hc
  refine himp ?_ q
  obtain ⟨v', weight', l', hv', hl', hline', habove'⟩ :=
    exists_harrisPacketCoefficientDualCircle_topWeight (L := L) (W := W) D C coeff hirr (c := c) hc
  have hcR : ∀ i, Function.Injective (fun j => (c i j : ℝ)) :=
    fun i a b h => hc i (by exact_mod_cast (show ((c i a : ℤ) : ℝ) = ((c i b : ℤ) : ℝ) from h))
  have hll : l = l' := Kostant.pairing_eq_of_isProductHighestWeightVectorFor _
    (isIrreducibleLieRepresentation_harrisUnitaryDualCoefficient D C coeff hirr) hcR hv hv'
    (by simpa only [Complex.ofReal_intCast] using hl)
    (by simpa only [Complex.ofReal_intCast] using hl')
  subst hll
  let μ₀ : Places → Fin n → ℂ := fun i j =>
    weight i j + (Langlands.RealReductive.Bridge.harrisPositiveNoncompactRootSum d₀ c i j : ℂ)
  let m : ℤ := harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l
  have hroot (i : Places) (j : Fin n) : (weight i j + if i = d₀ then
      (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) else 0) = μ₀ i j := by
    simp only [μ₀, harrisPositiveNoncompactRootSum_eq d₀ C.rank_gt_one c i j]
    split_ifs <;> push_cast <;> ring
  have hm : ∑ i, ∑ a, μ₀ i a * (c i a : ℂ) = m := by
    have hs : (∑ j, (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) *
        (c d₀ j : ℂ)) = (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) : ℂ) := by
      exact_mod_cast harrisUnitaryPositiveNoncompactRootSum_eval C.rank_gt_one (c d₀) (c d₀)
    have hadd :
        (∑ i, ∑ j, (if i = d₀ then (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ)
          else 0) * (c i j : ℂ)) = (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) : ℂ) := by
      calc
        _ = ∑ i, if i = d₀ then ∑ j, (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) *
          (c i j : ℂ) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = d₀
            · simp only [ite_eq_left hi]
            · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero]
        _ = _ := by simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hs
    simp only [← hroot, add_mul, Finset.sum_add_distrib, hl, hadd, m, Int.cast_add, add_comm]
  -- the summand
  obtain ⟨hdim, hbound⟩ := hLKc v weight hv
  have : Module.Free ℂ (Langlands.RealReductive.Bridge.harrisCompactHighestWeightSpace D C P S hL c μ₀) :=
    Module.Free.of_divisionRing ℂ
      (Langlands.RealReductive.Bridge.harrisCompactHighestWeightSpace D C P S hL c μ₀)
  obtain ⟨x₀', hx₀'0, hx₀'span⟩ := (finrank_eq_one_iff' (K := ℂ)
    (V := Langlands.RealReductive.Bridge.harrisCompactHighestWeightSpace D C P S hL c μ₀)).mp hdim
  let x₀ : S := x₀'
  have hx₀ : x₀ ≠ 0 := fun h => hx₀'0 (Subtype.ext h)
  have hx₀h : IsHarrisCompactHighest d₀ ρs c μ₀ x₀ :=
    (mem_harrisCompactHighestWeightSpace_iff D C P S hL c μ₀ x₀).mp x₀'.2
  have hline : ∀ y, IsHarrisCompactHighest d₀ ρs c μ₀ y → y ∈ Submodule.span ℂ {x₀} := by
    intro y hy
    obtain ⟨t, ht⟩ := hx₀'span ⟨y, (mem_harrisCompactHighestWeightSpace_iff D C P S hL c μ₀ y).mpr hy⟩
    exact Submodule.mem_span_singleton.mpr ⟨t, congrArg Subtype.val ht⟩
  have hbound' : ∀ (μ' : Places → Fin n → ℂ) (y : S), y ≠ 0 →
      IsHarrisCompactHighest d₀ ρs c μ' y →
      ∃ N : Places → Fin n → Fin n → ℕ, (∀ i a b, c i a ≤ c i b → N i a b = 0) ∧
        ∀ i j, μ' i j = μ₀ i j +
          ∑ a, ∑ b, (N i a b : ℂ) * ((if j = a then 1 else 0) - (if j = b then 1 else 0)) := by
    intro μ' y hy0 hy
    exact hbound μ' y hy0 ((mem_harrisCompactHighestWeightSpace_iff D C P S hL c μ' y).mpr hy)
  have hκS := fun γ X hX hγ x ℓ => hasDerivAt_harrisPacketSummandCompact D C P S hK hL γ X hX hγ x ℓ
  obtain ⟨hTa, hTf, hTline, hother⟩ := harrisLowestCompactType hn κu ρs hκS
    (isFiniteVector_harrisPacketSummandCompact D C P S hK) hc hm hx₀ hx₀h hline hbound'
  -- the compact source in coordinates
  obtain ⟨x', hx'0, hx'⟩ := exists_harrisPacketSummandCochainSourceModel_vector D C coeff (hc d₀) hv
  have hx'' : ∀ c' : Places → Fin n → ℤ, ∃ k : ℤ, (∑ i, ∑ j, μ₀ i j * (c' i j : ℂ)) = k ∧
      x' ∈ circleWeightSpace (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
        (harrisUnitaryCompactDiagonalCircle d₀ c' z)) k := by
    intro c'
    obtain ⟨k, hk, hxk⟩ := hx' c'
    refine ⟨k, ?_, hxk⟩
    rw [← hk]
    simp only [hroot]
  obtain ⟨hmtop, habm⟩ := harrisPacketSummandCochainSourceModel_topWeight D C coeff hc hv'.1
    hline' habove'
  have x'h := isHarrisCompactHighest_harrisPacketSummandCochainSourceModel D C coeff hm hx'' habm
  obtain ⟨k, hk, hxk⟩ := hx'' c
  have hkm : k = m := by exact_mod_cast hk.symm.trans hm
  subst hkm
  have hU'a := isAtom_orbitSpan_of_circleWeightSpace_finrank_eq_one
    (isSemisimple_harrisPacketSummandCochainSourceModel D C coeff (n - 1))
    (harrisUnitaryCompactDiagonalCircle d₀ c) m hxk hx'0 hmtop
  have := hTf
  obtain ⟨e'⟩ := nonempty_equiv_of_isHarrisCompactHighest hn
    (harrisPacketSummandCochainSourceModel D C coeff (n - 1))
    (harrisPacketSummandCochainSourceModelLie D C coeff (n - 1))
    (hasDerivAt_harrisPacketSummandCochainSourceModel' D C coeff (n - 1)) κu ρs hκS
    (Cyclic.orbitSpan (harrisPacketSummandCochainSourceModel D C coeff (n - 1)) x')
    (Cyclic.orbitSpan κu x₀) hU'a hTa hc (Cyclic.mem_orbitSpan _ x') hx'0 x'h
    (Cyclic.mem_orbitSpan κu x₀) hx₀ hx₀h
  obtain ⟨U, ⟨eU⟩⟩ := exists_harrisPacketSummandCochainSource_equiv_model D C coeff (n - 1)
    (Cyclic.orbitSpan (harrisPacketSummandCochainSourceModel D C coeff (n - 1)) x')
  unfold HarrisPacketSummandCompactTypeMatch
  intro γ
  exact ⟨Cyclic.orbitSpan κu x₀, hTa, hTf, hTline, hother, U, ⟨eU.trans e'⟩⟩

end Langlands.Shimura.KottwitzReal
