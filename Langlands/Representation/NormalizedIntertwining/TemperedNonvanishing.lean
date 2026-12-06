import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank
import Langlands.Representation.Plancherel.StandardIntertwiningNonvanishing
import Langlands.Representation.Plancherel.NormalizedCompactPicture
import Langlands.Group.GL.PrincipalBlockFactorizationProof
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Classification.MaximalConeExponents
import Langlands.Representation.Geometric.WeylUniquenessProof

/-!
# Nonvanishing of the block intertwining integrals

For irreducible blocks, a value of the standard block intertwining integral `M(σ, π, s)` at a
point where it converges is nonzero. The test vector is supported on `P Q` for a positive
principal congruence subgroup `Q`, whose Iwahori factorization gives the local product property
for the target radical. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear Geometric Aubert.General
open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining
open Langlands.NormalizedIntertwining.Unnormalized
open Langlands.Conductor

universe uF uV

section Field

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance nvFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance nvFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance nvFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance nvFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance nvFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance nvGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance nvGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

section LocalProduct

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

/-- The representatives `w_σ⁻¹ n w_σ` lie in the opposite block radical. -/
theorem inversionSection_mem_oppositeUnipotentSubgroup
    (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) ∈
      B.oppositeUnipotentSubgroup F.Carrier := by
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff_blockIndex]
  refine ⟨fun x y hxy => inversionSection_apply_of_lt F B σ n ?_, fun x y hxy => ?_⟩
  · by_contra h
    exact absurd (blockIndex_monotone B (not_lt.mp h)) (not_le.mpr hxy)
  · split_ifs with h
    · subst h
      exact inversionSection_apply_self F B σ n x
    · rw [inversionSection_val, weylRepresentative_inv_conj_entry]
      have hn := mem_inversionUnipotent_iff.mp n.2
      have hroot : ¬IsInversionRoot (B.blockPermutation σ⁻¹)
          (B.blockPermutation σ⁻¹ x, B.blockPermutation σ⁻¹ y) :=
        not_isInversionRoot_of_blockIndex_eq B σ (by
          rw [blockIndex_blockPermutation_inv', blockIndex_blockPermutation_inv', hxy])
      have h0 : (n.val : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
          (B.blockPermutation σ⁻¹ x) (B.blockPermutation σ⁻¹ y) = 0 := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · exact hn.2 _ _ (by simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hlt)
        · have hτ : B.blockPermutation σ⁻¹ y < B.blockPermutation σ⁻¹ x := by
            rcases lt_or_gt_of_ne ((B.blockPermutation σ⁻¹).injective.ne h) with h1 | h1
            · exact absurd ⟨h1, by
                simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hgt⟩ hroot
            · exact h1
          exact hn.1.1 hτ
      rw [h0, mul_zero, zero_mul]

/-- **Local product.** For a positive principal congruence subgroup `Q`, every point of the target
radical lying in `P Q` is a point of `U` times a point of `Q ∩ U'`. -/
theorem hasSourceLocalProduct_principal {a : ℕ} (ha : 0 < a) :
    HasSourceLocalProduct (B.parabolic F.Carrier) (B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ) (principalLevelOpenSubgroup F.Carrier m a) := by
  intro x hx hPx
  obtain ⟨p₀, hp₀, k, hk, hxk⟩ := hPx
  obtain ⟨⟨h, n⟩, hhn⟩ := (intersectionChart F B σ).surjective ⟨x, hx⟩
  have hxab : x = ((h.val : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) *
      ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) := by
    have e := congrArg Subtype.val hhn
    rw [intersectionChart_apply] at e
    exact e.symm
  obtain ⟨⟨o, mm, w⟩, hk'⟩ := (BlockShape.principalBlockFactorization F.Carrier m B a ha).2
    ⟨k⁻¹, inv_mem hk⟩
  have hk'' : (o : GeneralLinear (m + 1) F.Carrier) * (mm : GeneralLinear (m + 1) F.Carrier) *
      (w : GeneralLinear (m + 1) F.Carrier) = k⁻¹ := congrArg Subtype.val hk'
  have hko : k * o = (w : GeneralLinear (m + 1) F.Carrier)⁻¹ *
      (mm : GeneralLinear (m + 1) F.Carrier)⁻¹ := by
    have hk₂ : k = ((o : GeneralLinear (m + 1) F.Carrier) * mm * w)⁻¹ := by rw [hk'', inv_inv]
    rw [hk₂]
    group
  have hxo : x * o ∈ B.parabolic F.Carrier := by
    rw [hxk, mul_assoc, hko]
    exact mul_mem hp₀ (mul_mem (inv_mem (B.generalSemidirectDecomposition.unipotent_le w.2.2))
      (inv_mem (B.generalSemidirectDecomposition.levi_le mm.2.2)))
  have hhU : ((h.val : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) ∈
      B.unipotentSubgroup F.Carrier := Subgroup.mem_subgroupOf.mp h.2
  have hbo : ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) *
      o ∈ B.parabolic F.Carrier := by
    have h2 := mul_mem (inv_mem (B.generalSemidirectDecomposition.unipotent_le hhU)) hxo
    simpa only [hxab, mul_assoc, inv_mul_cancel_left] using h2
  have ho' : ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) *
      o = 1 :=
    B.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic _
      (mul_mem (inversionSection_mem_oppositeUnipotentSubgroup F B σ n) o.2.2) hbo
  have hbQ : ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) ∈
      principalLevelOpenSubgroup F.Carrier m a := by
    rw [eq_inv_of_mul_eq_one_left ho']
    exact inv_mem o.2.1
  exact ⟨_, hhU, _, hbQ, (inversionSection F B σ n).2, hxab⟩

/-- **Test vectors.** Every vector of a smooth representation of the block Levi is fixed, under
the Levi-inflated inducing action, by `P ∩ Q` for some positive principal congruence subgroup
`Q`. -/
theorem exists_pos_mem_fixedVectors_principal
    (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier)) (v : A) :
    ∃ a : ℕ, 0 < a ∧ v ∈ fixedVectors (leviInflatedInducingRepresentation
      B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier) A)
      (Induction.conjOpenSubgroup (B.parabolic F.Carrier)
        (principalLevelOpenSubgroup F.Carrier m a) 1).toSubgroup := by
  obtain ⟨K, hK⟩ := A.property v
  let S : Set (B.parabolic F.Carrier) :=
    {q | B.generalSemidirectDecomposition.projection q ∈ K ∧
      ((B.generalSemidirectDecomposition.projection q : B.leviSubgroup F.Carrier) :
        GeneralLinear (m + 1) F.Carrier) ∈ principalLevelOpenSubgroup F.Carrier m 1}
  have hS : IsOpen S := by
    have hc := continuous_sourceProjection F B
    exact (K.isOpen.preimage hc).inter
      ((principalLevelOpenSubgroup F.Carrier m 1).isOpen.preimage (continuous_subtype_val.comp hc))
  have h1 : (1 : B.parabolic F.Carrier) ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [map_one]
      exact K.one_mem
    · rw [map_one]
      exact (principalLevelOpenSubgroup F.Carrier m 1).one_mem
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.mp hS
  have ht1 : (1 : GeneralLinear (m + 1) F.Carrier) ∈ t := by
    have h1' : (1 : B.parabolic F.Carrier) ∈ Subtype.val ⁻¹' t := by
      rw [hts]
      exact h1
    exact h1'
  obtain ⟨a, ha, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset F.Carrier m
    (ht.mem_nhds ht1)
  refine ⟨a, ha, fun q => ?_⟩
  have hqK : ((q : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) ∈
      principalLevelOpenSubgroup F.Carrier m a := by
    have h2 := Induction.mem_conjOpenSubgroup.mp q.2
    simpa only [inv_one, one_mul, mul_one] using h2
  have hqS : (q : B.parabolic F.Carrier) ∈ S := by
    have h3 : (q : B.parabolic F.Carrier) ∈ Subtype.val ⁻¹' t := hsub hqK
    rw [hts] at h3
    exact h3
  obtain ⟨hqK', hqK₁⟩ := hqS
  change ((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer
      (B.generalSemidirectDecomposition.projection (q : B.parabolic F.Carrier)) : ℂˣ) : ℂ) •
    A.representation (B.generalSemidirectDecomposition.projection (q : B.parabolic F.Carrier)) v =
      v
  rw [HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen (B.unipotentSubgroup F.Carrier)
    (B.leviSubgroup F.Carrier) (B.isClosed_unipotentSubgroup F.Carrier)
    B.generalSemidirectDecomposition.levi_le_normalizer (B.isClosed_leviSubgroup F.Carrier)
    (principalLevelOpenSubgroup F.Carrier m 1) (isCompact_principalLevelOpenSubgroup F.Carrier m 1)
    hqK₁, Units.val_one, one_smul]
  exact hK ⟨_, hqK'⟩

end LocalProduct

section General

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- For irreducible blocks, the inducing representation `π[s]` on the embedded Levi has a nonzero
vector: its carrier `π_1 ⊗ ⋯ ⊗ π_m` is a tensor product of nonzero spaces. -/
theorem exists_ne_zero_embeddedInducing (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation) (s : Fin B.length → ℂ) :
    ∃ v : embeddedInducing F.canonicalTopologicalData B π s, v ≠ 0 := by
  have hnt : ∀ i, Nontrivial (π i : Type uV) := fun i => by
    have h := (Representation.irreducible_iff_isSimpleModule_asModule _).mp (hπ i)
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (B.size i) F.Carrier))
      (π i).representation.asModule
  let b := Basis.piTensorProduct (R := ℂ) fun i => Module.Basis.ofVectorSpace ℂ (π i : Type uV)
  have hidx : ∀ i, Nonempty (Module.Basis.ofVectorSpaceIndex ℂ (π i : Type uV)) := fun i =>
    (Module.Basis.ofVectorSpace ℂ (π i : Type uV)).index_nonempty
  let idx : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (π i : Type uV) := fun i =>
    Classical.choice (hidx i)
  exact ⟨b idx, b.ne_zero idx⟩

/-- **Nonvanishing from a test vector.** If `π[s]` has a nonzero vector `v` fixed by `P ∩ Q`, for
a compact open subgroup `Q` with the local product property for the target radical, then an
intertwining map that is the standard intertwining integral `M(σ, π, s)` is nonzero. -/
theorem intertwiningIntegral_ne_zero_of_testVector [MeasurableSpace F.Carrier]
    [BorelSpace F.Carrier] (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)
    {A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μF σ π s A)
    {v : embeddedInducing F.canonicalTopologicalData B π s} (hv0 : v ≠ 0)
    (Q : OpenSubgroup (GeneralLinear N F.Carrier))
    (hQ : IsCompact (Q : Set (GeneralLinear N F.Carrier)))
    (hloc : HasSourceLocalProduct (B.parabolic F.Carrier) (B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ) Q)
    (hv : v ∈ fixedVectors (leviInflatedInducingRepresentation B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (embeddedInducing F.canonicalTopologicalData B π s))
      (Induction.conjOpenSubgroup (B.parabolic F.Carrier) Q 1).toSubgroup) :
    A ≠ 0 := by
  let _ : MeasurableSpace (targetRadical F B σ) := borel _
  let _ : MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) :=
    borel _
  have : BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
  let _ : MeasurableSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  have : BorelSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
  obtain ⟨μU', μI, -, -, -, -, -, hIinv, hqν⟩ := exists_isCompatible_inversionMeasure F B σ μF
  have : IsMulRightInvariant μI := hIinv
  let φ := sourceTestVector B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (embeddedInducing F.canonicalTopologicalData B π s) Q hQ v hv
  let e := Induction.smoothInducedEquiv (B.parabolic F.Carrier)
    (leviTwistedInducingEquiv F.canonicalTopologicalData B π s)
  let f : induced F.canonicalTopologicalData B π s := e.toLinearEquiv.symm φ
  have hf : toLeviTwisted f = φ := e.toLinearEquiv.apply_symm_apply φ
  have hJ := hA f
  rw [hf] at hJ
  have hne := HasIntegral.eval_one_sourceTestVector_ne_zero B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
    (embeddedInducing F.canonicalTopologicalData B π s) Q hQ v hv
    (inversionMeasure F.canonicalTopologicalData B μF σ) μU' μI
    (B.isClosed_leviSubgroup F.Carrier) (isClosed_targetRadical F B σ) hloc hqν hv0 hJ
  intro hA0
  apply hne
  show (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
    (inducedEval (A f) (weylRepresentative B σ * 1)) = 0
  rw [hA0]
  exact map_zero _

end General

/-- **Nonvanishing.** For irreducible blocks, an intertwining map that is the standard
intertwining integral `M(σ, π, s)` is nonzero. -/
theorem intertwiningIntegral_ne_zero {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation) (s : Fin B.length → ℂ)
    {A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μF σ π s A) : A ≠ 0 := by
  obtain ⟨v, hv0⟩ := exists_ne_zero_embeddedInducing F B π hπ s
  cases N with
  | zero =>
    refine intertwiningIntegral_ne_zero_of_testVector F B σ μF π s hA hv0 ⊤
      (Set.subsingleton_of_subsingleton).isCompact ?_ ?_
    · intro x hx _
      exact ⟨1, one_mem _, x, OpenSubgroup.mem_top x, hx, (one_mul x).symm⟩
    · intro q
      have hq : q = 1 := Subtype.ext (Subsingleton.elim _ _)
      subst hq
      simp
  | succ m =>
    obtain ⟨a, ha, hv⟩ := exists_pos_mem_fixedVectors_principal F B
      (embeddedInducing F.canonicalTopologicalData B π s) v
    exact intertwiningIntegral_ne_zero_of_testVector F B σ μF π s hA hv0
      (principalLevelOpenSubgroup F.Carrier m a) (isCompact_principalLevelOpenSubgroup F.Carrier m a)
      (hasSourceLocalProduct_principal F B σ ha) hv

end Field

end Langlands.NormalizedIntertwining.TemperedStrict
