import Langlands.BaseChange.RotationCosetTables
import Langlands.BaseChange.TwistedVanDijk.Proof
import Langlands.BaseChange.InducedCharacterFormulaFromTwisted
import Langlands.BaseChange.KappaParabolicConstantTerm
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.BaseChange.CyclicInductionLeviLift
import Langlands.BaseChange.CyclicInductionLeviMatching

/-!
# The trace of a normalized induction at a rotation coset test

Let `e s = e k = N`, `d` coprime to `e`, `C = α^e` for a block shape `α` of `s`, `μ` a block
shape of `k` and `B = e μ`. Let `π_j` be admissible representations of `GL_{e μ_j}(F)` such that,
for the Haar measures giving `K_j = GL_{e μ_j}(𝒪_F)` volume one, the trace of `π_j` at the
rotation test `[K_j : I_X] 1_{ζ^{d μ_j} I_X}` is `w_j` for the singleton shape `X` and `0` for
every other shape. Then the trace of the normalized induction `i_P^G(π_1 ⊗ ⋯ ⊗ π_r)` at
`[K : I_C] 1_{ζ^{d s} I_C}` is `|M^1(α, μ)| · ∏_j w_j`, where `M^1(α, μ)` is the set of tables with
row sums `α`, column sums `μ` and entries at most `1`.

This is the argument of Waldspurger's lemma V 11, formula (1), from the van Dijk formula and
lemma IV 3 (i), with the block trace evaluation supplied as a hypothesis. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Set

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear Langlands.Geometric
  MinimalRepresentativeTables RotationCosetTables RepeatedBlockShape
  Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet ValuativeRel
  JacquetLanglands

namespace InducedRotationCosetTrace

universe u uV

/-! ### Singleton shapes of compositions -/

section Shapes

theorem blockIndex_singletons {n : ℕ} (a : Fin n) :
    blockIndex (BlockShape.singletons n) a = a := by
  have h := blockIndex_index (BlockShape.singletons n) a (0 : Fin 1)
  simpa only [BlockShape.singletons_index (n := n) a (0 : Fin 1)] using h

/-- The composition `v` with its zero parts removed is the singleton shape exactly when every
part of `v` is at most `1`. -/
theorem genShape_eq_singletons_iff {T N : ℕ} (v : Fin T → ℕ) (hv : ∑ i, v i = N) :
    genShape v hv = BlockShape.singletons N ↔ ∀ i, v i ≤ 1 := by
  have hsing : ∀ a b : Fin N, blockIndex (BlockShape.singletons N) a =
      blockIndex (BlockShape.singletons N) b ↔ a = b := fun a b => by
    rw [blockIndex_singletons, blockIndex_singletons]
  constructor
  · intro h i
    rw [← card_stepIndex_eq v hv i]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hab := (blockIndex_genShape_eq_iff v hv a b).mpr (ha.trans hb.symm)
    rw [h] at hab
    exact (hsing a b).mp hab
  · intro h
    refine eq_of_blockIndex_eq_iff fun a b => ?_
    rw [blockIndex_genShape_eq_iff, hsing]
    refine ⟨fun hab => ?_, fun hab => hab ▸ rfl⟩
    have hle : (Finset.univ.filter fun c : Fin N => stepIndex v hv c = stepIndex v hv a).card ≤ 1 :=
      (card_stepIndex_eq v hv _).trans_le (h _)
    exact Finset.card_le_one.mp hle a (by simp) b (by simp [hab])

/-- The shape `(a_j)^e` with zero parts removed is the singleton shape exactly when the `j`-th
column of `a` has entries at most `1`. -/
theorem periodicShape_eq_singletons_iff {s k : ℕ} (α : BlockShape s) (μ : BlockShape k)
    (a : Tables α μ) {e : ℕ} (he : 0 < e) (j : Fin μ.length) :
    periodicShape α μ a e j = BlockShape.singletons (e * μ.size j) ↔ ∀ i, a.1 i j ≤ 1 := by
  rw [periodicShape, genShape_eq_singletons_iff]
  constructor
  · intro h i
    have hi : (i : ℕ) < e * α.length :=
      lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left _ he)
    have := h ⟨i, hi⟩
    simpa only [periodicColumn, Nat.mod_eq_of_lt i.isLt] using this
  · intro h i
    exact h _

end Shapes

/-! ### Traces on a block Levi subgroup -/

section Levi

/-- Under Haar measures with mass one on products `∏ K_i` and on each `K_i`, the trace of a
finite external tensor product at a product test function is the product of the traces. The
measurable structure of the product may be any Borel structure. -/
theorem distribution_external_piTensor_of_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    [m : MeasurableSpace (∀ i, H i)] [BorelSpace (∀ i, H i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (K : ∀ i, Set (H i))
    (μ : Measure (∀ i, H i)) [μ.IsHaarMeasure] (μi : ∀ i, Measure (H i))
    [∀ i, (μi i).IsHaarMeasure] (hμ : μ (Set.univ.pi K) = 1) (hμi : ∀ i, μi i (K i) = 1)
    (ρ : ∀ i, Representation ℂ (H i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (f : ∀ i, SchwartzBruhat (H i)) :
    Character.distribution μ (FiniteTensor.external ρ) (FiniteTensor.isAdmissible_external ρ hρ)
        (SchwartzBruhat.piTensor f) =
      ∏ i, Character.distribution (μi i) (ρ i) (hρ i) (f i) := by
  have hm : m = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq _ _ m ‹BorelSpace (∀ i, H i)›).trans
      (@BorelSpace.measurable_eq _ _ MeasurableSpace.pi Pi.borelSpace).symm
  subst m
  have hr : μ = Measure.haarScalarFactor μ (Measure.pi μi) • Measure.pi μi :=
    Measure.isMulLeftInvariant_eq_smul μ (Measure.pi μi)
  have h1 : Measure.haarScalarFactor μ (Measure.pi μi) = 1 := by
    have h := congrArg (fun ν : Measure (∀ i, H i) => ν (Set.univ.pi K)) hr
    simp only [Measure.smul_apply, Measure.pi_pi, hμi, Finset.prod_const_one, hμ] at h
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact ENNReal.coe_eq_one.mp h.symm
  rw [h1, one_smul] at hr
  subst hr
  exact distribution_external_piTensor μi ρ hρ f

/-- For a right invariant Haar measure, the trace is invariant under every inner automorphism. -/
theorem distribution_conjugation_of_isMulRightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ)
    (l : G) (ψ : SchwartzBruhat G) :
    Character.distribution μ ρ hρ
        (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) =
      Character.distribution μ ρ hρ ψ :=
  Character.distribution_conjugation_of_measurePreserving μ ρ hρ l
    ((measurePreserving_mul_right μ l⁻¹).comp (measurePreserving_mul_left μ l)) ψ

end Levi

/-! ### The van Dijk formula for the ordinary trace -/

section VanDijk

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The `κ`-weighted constant term for `κ = 1` is the normalized constant term. -/
theorem kappaParabolicConstantTerm_one {n : ℕ} (B : BlockShape n)
    [MeasurableSpace (standardMaximalCompact F n)] [BorelSpace (standardMaximalCompact F n)]
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)] :
    kappaParabolicConstantTerm F B 1 (continuous_one_circle Fˣ) =
      normalizedParabolicConstantTerm F B := by
  refine LinearMap.ext fun φ => Subtype.ext (funext fun x => ?_)
  rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
  simp only [MonoidHom.one_apply, Circle.coe_one, one_mul]

/-- **The van Dijk formula for the ordinary trace.** For Haar measures giving `K` and `L ∩ K`
volume one, the trace of the normalized product induction at `φ` is the trace of the Levi tensor
representation at the normalized constant term `φ^P`. -/
theorem distribution_normalizedProductInduced {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (hπ : ∀ i, IsAdmissible (π i))
    [mG : MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [mM : MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
    [mU : MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F n) = 1)
    (μM : Measure (B.Levi F)) [μM.IsHaarMeasure]
    (hμM : μM {x | ∀ i, x i ∈ standardMaximalCompact F (B.size i)} = 1)
    (φ : SchwartzBruhat (GeneralLinear n F)) :
    Character.distribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ) φ =
      Character.distribution μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
        (normalizedParabolicConstantTerm F B φ) := by
  obtain rfl : mG = borel _ := BorelSpace.measurable_eq
  obtain rfl : mM = borel _ := BorelSpace.measurable_eq
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (B.Levi F) := borel _
  have : BorelSpace (B.Levi F) := ⟨rfl⟩
  let mU₀ : MeasurableSpace (B.unipotentRadical F) :=
    MeasurableSpace.comap Subtype.val (MeasurableSpace.comap Subtype.val (borel _))
  have hU₀ : @BorelSpace (B.unipotentRadical F) _ mU₀ := Subtype.borelSpace _
  have hmU : mU = mU₀ :=
    BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq _ _ mU₀ hU₀).symm
  subst mU
  have h := TwistedVanDijk.twistedVanDijk F F (1 : F ≃ₐ[F] F) n B V π hπ
    (fun i => oneSigmaIntertwiner (B.size i) (π i)) μG μM
    (orbitalDescentRadicalHaar (E := F) B) (standardCompactHaar F n) hμG hμM
    (orbitalDescentRadicalHaar_integral B) φ (normalizedParabolicConstantTerm F B φ)
    (fun x => by
      rw [← kappaParabolicConstantTerm_one,
        kappaParabolicConstantTerm_apply_unipotentSubgroup B 1 (continuous_one_circle Fˣ) _
          (orbitalDescentRadicalHaar_integral B) (standardCompactHaar F n) φ x]
      simp only [MonoidHom.one_apply, Circle.coe_one, mul_one, entrywiseAut_one_apply])
  rwa [inducedSigmaIntertwiner_one_toLinearMap, leviTensorIntertwiner_one_toLinearMap,
    twistedDistribution_one, twistedDistribution_one] at h

end VanDijk

/-! ### The trace at a rotation coset test -/

section Main

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open Classical in
/-- **The trace of a normalized induction at a rotation coset test.** Let `e s = e k = m + 1`,
`d` coprime to `e`, `C = α^e`, `B = e μ`, and let `π_j` be admissible representations of
`GL_{e μ_j}(F)` whose traces at the rotation tests with exponent `d μ_j` are `w_j` for the
singleton shape and `0` for the other shapes (Haar measures giving `K_j` volume one). Then the
trace of `i_P^G(π_1 ⊗ ⋯ ⊗ π_r)` at `[K : I_C] 1_{ζ^{d s} I_C}` (Haar measure giving `K` volume
one) is the number of tables `a ∈ M(α, μ)` with entries at most `1` times `∏_j w_j`. -/
theorem distribution_normalizedProductInduced_rotationCoset {m s k e : ℕ} (α : BlockShape s)
    (μ : BlockShape k) (hN : e * s = m + 1) (hk : e * k = m + 1) (he : 0 < e) {d : ℤ}
    (hde : IsCoprime d (e : ℤ))
    {V : Fin μ.length → Type uV} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (π : ∀ j : Fin μ.length, Representation ℂ (GeneralLinear (e * μ.size j) F) (V j))
    (hπ : ∀ j, IsAdmissible (π j))
    [∀ N, MeasurableSpace (GeneralLinear N F)] [∀ N, BorelSpace (GeneralLinear N F)]
    (μi : ∀ j : Fin μ.length, Measure (GeneralLinear (e * μ.size j) F))
    [∀ j, (μi j).IsHaarMeasure]
    (hμi : ∀ j, μi j (standardMaximalCompact F (e * μ.size j)) = 1) (w : Fin μ.length → ℂ)
    (hw : ∀ (j : Fin μ.length) (X : BlockShape (e * μ.size j)),
      Character.distribution (μi j) (π j) (hπ j) (rotationCosetTest hϖ X (d * μ.size j)) =
        if X = BlockShape.singletons (e * μ.size j) then w j else 0)
    (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact F (m + 1)) = 1)
    (φ : SchwartzBruhat (GeneralLinear (m + 1) F))
    (hφ : ∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
        J0 F (blkOf (repeatShape α e (m + 1) hN)) then
      (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
        (standardMaximalCompact F (m + 1))).index : ℂ) else 0) :
    Character.distribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced
        (scaleShape μ e (m + 1) hk he) π)
        (isAdmissible_normalizedProductInduced (scaleShape μ e (m + 1) hk he) π hπ) φ =
      ((Finset.univ.filter fun a : Tables α μ => ∀ i j, a.1 i j ≤ 1).card : ℂ) * ∏ j, w j := by
  let B := scaleShape μ e (m + 1) hk he
  let : MeasurableSpace (B.unipotentRadical F) := borel _
  have : BorelSpace (B.unipotentRadical F) := ⟨rfl⟩
  have : ∀ j : Fin μ.length, SecondCountableTopology (GeneralLinear (e * μ.size j) F) :=
    fun j => LocalFieldTopology.generalLinear_secondCountableTopology F (e * μ.size j)
  let μM : Measure (∀ j : Fin μ.length, GeneralLinear (e * μ.size j) F) :=
    orbitalDescentLeviHaar F B
  have : μM.IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure F B
  have : μM.IsMulRightInvariant := orbitalDescentLeviHaar_isMulRightInvariant F B
  have hμM : μM {x | ∀ i,
      x i ∈ (standardMaximalCompact F (e * μ.size i) : Set (GeneralLinear (e * μ.size i) F))} = 1 :=
    orbitalDescentLeviHaar_integral F B
  rw [distribution_normalizedProductInduced B π hπ μG hμG μM hμM φ,
    distribution_constantTerm_eq_sum_tables hϖ α μ hN hk he hde φ hφ _
      (fun l _ ψ => distribution_conjugation_of_isMulRightInvariant μM _ _ l ψ)]
  trans ∑ a : Tables α μ, if ∀ i j, a.1 i j ≤ 1 then ∏ j, w j else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    let f (j : Fin μ.length) :=
      rotationCosetTest hϖ (periodicShape α μ a e j) (d * μ.size j)
    have htrace := distribution_external_piTensor_of_mass
      (H := fun j : Fin μ.length => GeneralLinear (e * μ.size j) F)
      (fun j => (standardMaximalCompact F (e * μ.size j) : Set (GeneralLinear (e * μ.size j) F)))
      μM μi (by simpa only [Set.pi, Set.mem_univ, true_implies] using hμM) hμi π hπ f
    refine htrace.trans ?_
    dsimp only [f]
    simp only [hw]
    rw [Fintype.prod_ite_zero]
    have hcols :
        (∀ j, periodicShape α μ a e j = BlockShape.singletons (e * μ.size j)) ↔
          ∀ i j, a.1 i j ≤ 1 := by
      simp only [periodicShape_eq_singletons_iff α μ a he]
      exact forall_comm
    by_cases h : ∀ j, periodicShape α μ a e j = BlockShape.singletons (e * μ.size j)
    · simp [h, hcols.mp h]
    · simp [h, mt hcols.mpr h]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

end Main

end InducedRotationCosetTrace

universe u uV

open InducedRotationCosetTrace

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

open Classical in
/-- **The trace of a normalized induction at a rotation coset test** (the argument of
Waldspurger's lemma V 11, formula (1)). Let `F` be a nonarchimedean local field with uniformizer
`ϖ`, `e s = e k = m + 1` with `e > 0`, `d` coprime to `e`, `α` a block shape of `s`, `μ` a block
shape of `k`, `C = α^e` (`repeatShape`) and `B = e μ` (`scaleShape`). Let `π_j` be admissible
representations of `GL_{e μ_j}(F)` and `μ_j` Haar measures giving `GL_{e μ_j}(𝒪_F)` volume one
such that, for every block shape `X` of `e μ_j`, the trace of `π_j` at the rotation test
`rotationCosetTest hϖ X (d μ_j)` is `w_j` if `X` is the singleton shape and `0` otherwise. Let
`μ_G` be the Haar measure on `GL_{m+1}(F)` giving `K = GL_{m+1}(𝒪_F)` volume one and
`φ = [K : K ∩ I_C] 1_{ζ^{d s} I_C}`. Then the trace of the normalized product induction of the
`π_j` from the standard parabolic subgroup of type `B` at `φ` is the number of tables
`a ∈ Tables α μ` with all entries at most `1`, times `∏_j w_j`. -/
def InducedRotationCosetTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m s k e : ℕ} (α : BlockShape s) (μ : BlockShape k)
    (hN : e * s = m + 1) (hk : e * k = m + 1) (he : 0 < e) {d : ℤ}, IsCoprime d (e : ℤ) →
    ∀ (V : Fin μ.length → Type uV) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (π : ∀ j : Fin μ.length, Representation ℂ (GeneralLinear (e * μ.size j) F) (V j))
      (hπ : ∀ j, IsAdmissible (π j)),
    letI : ∀ N, MeasurableSpace (GeneralLinear N F) := fun _ => borel _
    haveI : ∀ N, BorelSpace (GeneralLinear N F) := fun _ => ⟨rfl⟩
    haveI : ∀ N, T2Space (GeneralLinear N F) := fun N =>
      LocalFieldTopology.generalLinear_t2Space F N
    haveI : ∀ N, LocallyCompactSpace (GeneralLinear N F) := fun N =>
      LocalFieldTopology.generalLinear_locallyCompactSpace F N
    haveI : ∀ N, TotallyDisconnectedSpace (GeneralLinear N F) := fun N =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F N
    ∀ (μi : ∀ j, Measure (GeneralLinear (e * μ.size j) F)) [∀ j, (μi j).IsHaarMeasure],
      (∀ j, μi j (standardMaximalCompact F (e * μ.size j)) = 1) →
    ∀ w : Fin μ.length → ℂ,
      (∀ (j : Fin μ.length) (X : BlockShape (e * μ.size j)),
        Character.distribution (μi j) (π j) (hπ j) (rotationCosetTest hϖ X (d * μ.size j)) =
          if X = BlockShape.singletons (e * μ.size j) then w j else 0) →
    ∀ (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure],
      μG (standardMaximalCompact F (m + 1)) = 1 →
    ∀ φ : SchwartzBruhat (GeneralLinear (m + 1) F),
      (∀ x, φ x = if (iwahoriRotation hϖ m ^ (d * s))⁻¹ * x ∈
          J0 F (blkOf (repeatShape α e (m + 1) hN)) then
        (((J0 F (blkOf (repeatShape α e (m + 1) hN))).subgroupOf
          (standardMaximalCompact F (m + 1))).index : ℂ) else 0) →
      Character.distribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced
          (scaleShape μ e (m + 1) hk he) π)
          (isAdmissible_normalizedProductInduced (scaleShape μ e (m + 1) hk he) π hπ) φ =
        ((Finset.univ.filter fun a : Tables α μ => ∀ i j, a.1 i j ≤ 1).card : ℂ) * ∏ j, w j

theorem inducedRotationCosetTrace : InducedRotationCosetTraceStatement.{u, uV} := by
  intro F _ _ _ _ ϖ hϖ m s k e α μ hN hk he d hde V _ _ π hπ
  let : ∀ N, MeasurableSpace (GeneralLinear N F) := fun _ => borel _
  have : ∀ N, BorelSpace (GeneralLinear N F) := fun _ => ⟨rfl⟩
  intro μi _ hμi w hw μG _ hμG φ hφ
  exact distribution_normalizedProductInduced_rotationCoset hϖ α μ hN hk he hde π hπ μi hμi w hw
    μG hμG φ hφ

end Langlands.BaseChange
