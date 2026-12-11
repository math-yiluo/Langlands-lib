import Langlands.Global.GeneralLinearResidualBlockSwapGlobalNormalizedHolomorphy
import Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanHolomorphy
import Langlands.Global.GeneralLinearResidualBlockSwapFiniteNormalizationAssembly
import Langlands.Automorphic.CuspidalFiniteBlockSwapHolomorphyProof

/-! # Local holomorphy of the normalized block swap on the closed right half-plane

At a finite place `v`, the normalized operator of the interchange of the two blocks formed by
the local factors at `v` of two spectral presentations is holomorphic, and nonzero, on a
half-plane `-ε < Re z` of the balanced parameter. Together with the archimedean result for the
standard pair blocks, all local normalized operators of the global normalized block-swap value
are holomorphic at every `z` with `0 ≤ Re z`. See the paired Markdown. -/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open _root_.CategoryTheory NumberField Langlands.Automorphic InfinitePlaceFamily
open CompletionPadic (padicField)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open LocalFactor.Archimedean HarmonicAnalysis

open private padicSmooth from
  Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
open Langlands.Global.GeneralLinearResidual (blockSwapFiniteRationalAddCommGroup
  blockSwapFiniteContinuousAddCommGroup blockSwapFiniteSmoothAddCommGroup
  blockSwapFiniteFormsAddCommGroup blockSwapFiniteLocalSpaceAddCommGroup)

attribute [local instance] blockSwapFiniteRationalAddCommGroup blockSwapFiniteContinuousAddCommGroup
  blockSwapFiniteSmoothAddCommGroup blockSwapFiniteFormsAddCommGroup
  blockSwapFiniteLocalSpaceAddCommGroup

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

set_option quotPrecheck false in
local notation "canonRep" v:max k:max P:max h:max =>
  @CategoryTheory.ObjectProperty.FullSubcategory.mk _ _
    (@smoothRepProperty ℂ (Langlands.GeneralLinear k (padicField v).Carrier) _ _
      ((padicField v).canonicalTopologicalData.generalLinearTopology k)) P h

variable [CompactSpace (AdeleQuotient F)]

/-- The local factor at `v` of a spectral presentation, read for the canonical topology, is
isomorphic in the smooth category to the p-adic object of its local component. -/
theorem nonempty_canonRep_iso_padicObject {n : ℕ} {S : CuspidalOperatorRealization F n}
    (D : CuspidalSpectralPresentation.{u, u} S) (v : FinitePlace F)
    (hI : (D.localComponent v).IsIrreducible) (hA : (D.localComponent v).IsAdmissible) :
    letI := (padicField v).canonicalTopologicalData.topology
    Nonempty (canonRep v (n + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)) ≅
      ((D.localComponent v).padicObject hI hA).obj) := by
  let := (padicField v).canonicalTopologicalData.topology
  have hex := nonempty_canonRep_equiv_localComponent D v
  obtain ⟨e⟩ := hex
  exact ⟨SmoothRep.mkIso e⟩

set_option maxHeartbeats 8000000 in
/-- **Finite holomorphy of the normalized block swap.** Let `D` and `Dd` be spectral
presentations of cuspidal realizations `T₀` of rank `r + 1` and `T₁` of rank `t + 1`, both with
unitary central characters, whose local components at the finite place `v` are irreducible and
admissible, and let `c₀`, `c₁` be smooth representations isomorphic to the p-adic objects of
these local components. Assume the cocycle relation and the tempered holomorphy of the
normalized operators at `v` (`NormalizedCocycleStatement`, `TemperedHolomorphyStatement`). Then
there is `ε > 0` such that for every `z` with `-ε < Re z` the normalized operator of the
interchange of the two blocks `c₀`, `c₁` is holomorphic at the balanced parameter of `z`, and its
value there is nonzero. -/
theorem twoBlockFactors_normalizedHolomorphicAt_of_iso
    (hcoc : Langlands.NormalizedIntertwining.NormalizedCocycleStatement.{u, u})
    (htemp : Langlands.NormalizedIntertwining.TemperedHolomorphyStatement.{u, u})
    {T₀ : CuspidalOperatorRealization F r} {T₁ : CuspidalOperatorRealization F t}
    (hT₀ : HasUnitaryCentralCharacter T₀) (hT₁ : HasUnitaryCentralCharacter T₁)
    (D : CuspidalSpectralPresentation.{u, u} T₀) (Dd : CuspidalSpectralPresentation.{u, u} T₁)
    (v : FinitePlace F)
    (hI₀ : (D.localComponent v).IsIrreducible) (hA₀ : (D.localComponent v).IsAdmissible)
    (hI₁ : (Dd.localComponent v).IsIrreducible) (hA₁ : (Dd.localComponent v).IsAdmissible)
    (ψ : letI := (padicField v).canonicalTopologicalData.topology
      UnitaryAdditiveCharacter (padicField v).Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData ψ)
    (c₀ : letI := (padicField v).canonicalTopologicalData.topology
      SmoothRep.{0, u, u} ℂ (Langlands.GeneralLinear (r + 1) (padicField v).Carrier))
    (c₁ : letI := (padicField v).canonicalTopologicalData.topology
      SmoothRep.{0, u, u} ℂ (Langlands.GeneralLinear (t + 1) (padicField v).Carrier))
    (h₀ : letI := (padicField v).canonicalTopologicalData.topology
      Nonempty (c₀ ≅ ((D.localComponent v).padicObject hI₀ hA₀).obj))
    (h₁ : letI := (padicField v).canonicalTopologicalData.topology
      Nonempty (c₁ ≅ ((Dd.localComponent v).padicObject hI₁ hA₁).obj)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, -ε < z.re →
      (letI := (padicField v).canonicalTopologicalData.topology
      Langlands.NormalizedIntertwining.IsNormalizedHolomorphicAt.{u, u} (padicField v) ψ ν
          (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) c₀ c₁)
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z) ∧
        ∀ A, Langlands.NormalizedIntertwining.IsNormalizedValue.{u, u} (padicField v) ψ ν
          (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) c₀ c₁)
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z) A → A ≠ 0) := by
  classical
  let K := padicField v
  let Dt := K.canonicalTopologicalData
  let : TopologicalSpace K.Carrier := Dt.topology
  let ρ₀ := ((D.localComponent v).padicObject hI₀ hA₀).obj
  let ρ₁ := ((Dd.localComponent v).padicObject hI₁ hA₁).obj
  obtain ⟨i₀⟩ := h₀
  obtain ⟨i₁⟩ := h₁
  have hex₂ := Classification.unitaryGenericExhaustion.{u, u} K Dt r ψ ρ₀
    (cuspidalUnitaryLocalGenericity F r T₀ hT₀ D v hI₀ hA₀ ψ)
    (cuspidalUnitaryLocalUnitarity F r T₀ hT₀ D v hI₀ hA₀)
  obtain ⟨S₀, δ₀, s₀, hdata₀, hiso₀⟩ := hex₂
  have hex₃ := Classification.unitaryGenericExhaustion.{u, u} K Dt t ψ ρ₁
    (cuspidalUnitaryLocalGenericity F t T₁ hT₁ Dd v hI₁ hA₁ ψ)
    (cuspidalUnitaryLocalUnitarity F t T₁ hT₁ Dd v hI₁ hA₁)
  obtain ⟨S₁, δ₁, s₁, hdata₁, hiso₁⟩ := hex₃
  let B := Langlands.Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)
  let π : Langlands.NormalizedIntertwining.Blocks.{u, u} Dt B :=
    Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) c₀ c₁
  let S : Langlands.Geometric.BlockRefinement B :=
    Fin.cases S₀ (Fin.cases S₁ finZeroElim)
  let δ : ∀ i, Langlands.NormalizedIntertwining.Blocks.{u, u} Dt (S i) :=
    Fin.cases δ₀ (Fin.cases δ₁ finZeroElim)
  let shifts : ∀ i, Fin (S i).length → ℝ := Fin.cases s₀ (Fin.cases s₁ finZeroElim)
  have hπ (i : Fin B.length) :
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible := by
    fin_cases i
    · have hp := ((D.localComponent v).padicObject hI₀ hA₀).property
      exact ⟨Langlands.Clifford.isIrreducible_of_equiv (SmoothRep.equivOfIso i₀).symm hp.1,
        (Langlands.isAdmissible_iff_of_equiv (SmoothRep.equivOfIso i₀)).mpr hp.2⟩
    · have hp := ((Dd.localComponent v).padicObject hI₁ hA₁).property
      exact ⟨Langlands.Clifford.isIrreducible_of_equiv (SmoothRep.equivOfIso i₁).symm hp.1,
        (Langlands.isAdmissible_iff_of_equiv (SmoothRep.equivOfIso i₁)).mpr hp.2⟩
  have hδ (i : Fin B.length) (j : Fin (S i).length) :
      Representation.IsIrreducible (δ i j).representation ∧
        IsUnitarizable (δ i j).representation ∧ Dt.IsSquareIntegrable (δ i j).representation := by
    fin_cases i
    · exact hdata₀.1 j
    · exact hdata₁.1 j
  have hiso (i : Fin B.length) :
      Nonempty (π i ≅ Dt.twistedProductInduced (S i) (δ i) (shifts i)) := by
    fin_cases i
    · exact ⟨i₀ ≪≫ hiso₀.some⟩
    · exact ⟨i₁ ≪≫ hiso₁.some⟩
  have hstrict (i : Fin B.length) (j : Fin (S i).length) : |shifts i j| < 1 / 2 := by
    fin_cases i
    · exact abs_lt.mpr (hdata₀.2.1 j)
    · exact abs_lt.mpr (hdata₁.2.1 j)
  let gap (a : Σ i : Fin B.length, Fin (S i).length) : ℝ := 1 - 2 * |shifts a.1 a.2|
  let gaps := insert 1 (Finset.univ.image gap)
  have hgaps : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := gaps.inf' hgaps id
  have hε : 0 < ε := by
    apply (Finset.lt_inf'_iff hgaps).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      have ha := hstrict a.1 a.2
      change 0 < 1 - 2 * |shifts a.1 a.2|
      linarith
  have hshifts (i : Fin B.length) (j : Fin (S i).length) :
      |shifts i j| < 1 / 2 ∧ ε ≤ 1 - 2 * |shifts i j| :=
    ⟨hstrict i j, Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ ⟨i, j⟩)))⟩
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hcoarse (i j : Fin B.length) (hij : i < j) :
      -ε < (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z i -
        Langlands.NormalizedIntertwining.balancedTwoBlockParameter z j).re := by
    fin_cases i <;> fin_cases j <;> try (simp at hij; done)
    change -ε < (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z 0 -
      Langlands.NormalizedIntertwining.balancedTwoBlockParameter z 1).re
    rwa [Langlands.NormalizedIntertwining.balancedTwoBlockParameter_sub]
  exact Langlands.NormalizedIntertwining.squareIntegrableRefinement_holomorphic_ne_zero
    Langlands.NormalizedIntertwining.refinedIntertwiningAtPoint hcoc htemp
    ψ ν π hπ S δ shifts hδ hiso (Equiv.swap (0 : Fin 2) 1)
    (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z)
    (Langlands.NormalizedIntertwining.refinedParameter_neg_one_lt S shifts ε hshifts
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z) hcoarse)

/-- **Finite holomorphy at the local factors.** The case of
`twoBlockFactors_normalizedHolomorphicAt_of_iso` in which the two blocks are the local factors at
`v` of `D` and `Dd`, read for the canonical topology (`nonempty_canonRep_iso_padicObject`). -/
theorem localFactorBlocks_normalizedHolomorphicAt
    (hcoc : Langlands.NormalizedIntertwining.NormalizedCocycleStatement.{u, u})
    (htemp : Langlands.NormalizedIntertwining.TemperedHolomorphyStatement.{u, u})
    {T₀ : CuspidalOperatorRealization F r} {T₁ : CuspidalOperatorRealization F t}
    (hT₀ : HasUnitaryCentralCharacter T₀) (hT₁ : HasUnitaryCentralCharacter T₁)
    (D : CuspidalSpectralPresentation.{u, u} T₀) (Dd : CuspidalSpectralPresentation.{u, u} T₁)
    (v : FinitePlace F)
    (hI₀ : (D.localComponent v).IsIrreducible) (hA₀ : (D.localComponent v).IsAdmissible)
    (hI₁ : (Dd.localComponent v).IsIrreducible) (hA₁ : (Dd.localComponent v).IsAdmissible)
    (ψ : letI := (padicField v).canonicalTopologicalData.topology
      UnitaryAdditiveCharacter (padicField v).Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar (padicField v).canonicalTopologicalData ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, -ε < z.re →
      (letI := (padicField v).canonicalTopologicalData.topology
      Langlands.NormalizedIntertwining.IsNormalizedHolomorphicAt.{u, u} (padicField v) ψ ν
          (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
            (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
            (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z) ∧
        ∀ A, Langlands.NormalizedIntertwining.IsNormalizedValue.{u, u} (padicField v) ψ ν
          (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
            (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
            (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
          (Langlands.NormalizedIntertwining.balancedTwoBlockParameter z) A → A ≠ 0) :=
  twoBlockFactors_normalizedHolomorphicAt_of_iso hcoc htemp hT₀ hT₁ D Dd v hI₀ hA₀ hI₁ hA₁ ψ ν
    _ _ (nonempty_canonRep_iso_padicObject D v hI₀ hA₀)
    (nonempty_canonRep_iso_padicObject Dd v hI₁ hA₁)

/-- The **local holomorphy inputs** of the global block-swap normalization: the cocycle relation
of the p-adic normalized operators (`NormalizedCocycleStatement`), their holomorphy for tempered
blocks (`TemperedHolomorphyStatement`), and the archimedean form of Mœglin–Waldspurger's
Proposition I.10 (`UnitaryHolomorphyStatement`). -/
def BlockSwapLocalHolomorphyInputs : Prop :=
  Langlands.NormalizedIntertwining.NormalizedCocycleStatement.{u, u} ∧
    Langlands.NormalizedIntertwining.TemperedHolomorphyStatement.{u, u} ∧
    Langlands.NormalizedIntertwining.Archimedean.UnitaryHolomorphyStatement

set_option maxHeartbeats 1000000 in
/-- **All local normalized operators are holomorphic on the closed right half-plane.** Let `D`
and `Dd` be spectral presentations of cuspidal realizations `T` and `dualRealization T'` with
unitary central characters, whose local components at the places of `S` are irreducible and
admissible, and let `bR`, `bC` (resp. `bR'`, `bC'`) be place parameters of `T` (resp. of
`dualRealization T'`). Assume the local holomorphy inputs `BlockSwapLocalHolomorphyInputs`. Then
for every `z` with `0 ≤ Re z`, all local normalized operators of the interchange of the two
blocks are holomorphic: `IsBlockSwapLocalNormalizedHolomorphicAt` holds for the standard pair
blocks. -/
theorem isBlockSwapLocalNormalizedHolomorphicAt_of_nonneg
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    (D : CuspidalSpectralPresentation.{u, u} T)
    (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T'))
    (S : Finset (FinitePlace F))
    (hI₀ : ∀ v : S, (D.localComponent v.1).IsIrreducible)
    (hA₀ : ∀ v : S, (D.localComponent v.1).IsAdmissible)
    (hI₁ : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA₁ : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    (ψv : ∀ v : S, letI := (padicField v.1).canonicalTopologicalData.topology
      UnitaryAdditiveCharacter (padicField v.1).Carrier)
    (ν : ∀ v : S, LocalFactor.PadicAbelian.SelfDualHaar
      (padicField v.1).canonicalTopologicalData (ψv v))
    {bR bR' : RP → List RealBlock}
    {bC bC' : CP → List ComplexCharacterData} {hbC : ∀ v, (bC v).length = r + 1}
    {hbC' : ∀ v, (bC' v).length = t + 1}
    (hR : ∀ v, T.realization.HasRealPlaceParameter v (bR v) ∧
      (dualRealization T').realization.HasRealPlaceParameter v (bR' v))
    (hC : ∀ v, T.realization.HasComplexPlaceParameter v (bC v) ∧
      (dualRealization T').realization.HasComplexPlaceParameter v (bC' v))
    (a : ∀ i : Index F, (placeField i)ˣ) {z : ℂ} (hz : 0 ≤ z.re) :
    IsBlockSwapLocalNormalizedHolomorphicAt D Dd S ψv ν
      (standardPairBlocks bR bR' bC bC' hbC hbC') a z := by
  obtain ⟨hcoc, htemp, hMW⟩ := hloc
  refine ⟨fun v => ?_, standardPairBlocks_normalizedHolomorphicAt_of_nonneg hMW T
    (dualRealization T') hT hT' hR hC a hz⟩
  have hex := localFactorBlocks_normalizedHolomorphicAt hcoc htemp hT hT' D Dd v.1 (hI₀ v)
    (hA₀ v) (hI₁ v) (hA₁ v) (ψv v) (ν v)
  obtain ⟨ε, hε, hH⟩ := hex
  exact (hH z (by linarith)).1

end Langlands.Global.CuspidalPairEisenstein
