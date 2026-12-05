import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Representation.Aubert.General.ConjugateParabolic
import Langlands.Group.GL.UpperUnipotentCompactContainmentProof
import Langlands.Group.GL.TriangularParabolic
import Langlands.Group.GL.ParabolicQuotient
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup
import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts

/-!
# Group data of the standard intertwining integral for block inductions of `GL_N`

For a p-adic field `F` with its canonical topology, a block shape `B` of `N` and a
permutation `σ` of the blocks, this module collects the subgroup data with which the
Library's generic standard intertwining integral (`Plancherel.StandardIntertwining`) is
applied to MW's operator `M(σ, π, s)`: the compact open subgroup `K = GL_N(O_F)` with the
Iwasawa factorizations `G = P K = P' K`, the conjugate parabolic
`P' = w_σ⁻¹ P_{σB} w_σ` with Levi the block Levi of `B` and radical `targetRadical F B σ`,
closedness, continuity of both Levi projections, and unimodularity of both radicals.
See the paired Markdown.
-/

noncomputable section

open Langlands.Aubert.General

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-! ### The canonical topology of `F` as local instances -/

local instance unnormalizedFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance unnormalizedFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance unnormalizedFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance unnormalizedFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance unnormalizedFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance unnormalizedGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance unnormalizedGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

/-! ### The maximal compact subgroup -/

/-- `K = GL_N(O_F)` as an open subgroup. -/
def compactOpen (N : ℕ) : OpenSubgroup (GeneralLinear N F.Carrier) :=
  GeneralLinearGroup.integralOpenSubgroup (Fin N) F.canonicalTopologicalData.Integers
    F.canonicalTopologicalData.isOpen_integers

@[simp]
theorem mem_compactOpen {N : ℕ} (g : GeneralLinear N F.Carrier) :
    g ∈ compactOpen F N ↔ g ∈ maximalCompact F.canonicalTopologicalData N :=
  Iff.rfl

theorem isCompact_compactOpen (N : ℕ) :
    IsCompact (compactOpen F N : Set (GeneralLinear N F.Carrier)) :=
  GeneralLinearGroup.isCompact_integralSubgroup (Fin N) _
    F.canonicalTopologicalData.isCompact_integers

/-- Every element of `GL_N(F)` is an upper triangular matrix times an element of `K`. -/
theorem exists_upperTriangular_mul_compactOpen {N : ℕ} (g : GeneralLinear N F.Carrier) :
    ∃ b : GeneralLinear N F.Carrier, b.val.IsUpperTriangular ∧
      ∃ k : compactOpen F N, g = b * (k : GeneralLinear N F.Carrier) := by
  obtain ⟨k, hk, hb⟩ := Iwasawa.exists_mul_upperTriangular
    (ValuativeRel.valuation F.Carrier) N g
  obtain ⟨k₀, rfl⟩ := hk
  refine ⟨g * Matrix.GeneralLinearGroup.map
    ((ValuativeRel.valuation F.Carrier).integer.subtype) k₀, hb,
    ⟨(Matrix.GeneralLinearGroup.map
      ((ValuativeRel.valuation F.Carrier).integer.subtype) k₀)⁻¹, ?_⟩, ?_⟩
  · change _ ∈ GeneralLinearGroup.integralSubgroup (Fin N) _
    rw [GeneralLinearGroup.mem_integralSubgroup]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [← map_inv]
      exact (k₀⁻¹ i j).property
    · rw [inv_inv]
      exact (k₀ i j).property
  · simp only [mul_inv_cancel_right]

/-- The Iwasawa factorization `G = P_B K` for every standard block parabolic. -/
theorem exists_parabolic_mul_compactOpen {N : ℕ} (B : BlockShape N)
    (g : GeneralLinear N F.Carrier) :
    ∃ q : B.parabolic F.Carrier, ∃ k : compactOpen F N,
      g = (q : GeneralLinear N F.Carrier) * (k : GeneralLinear N F.Carrier) := by
  obtain ⟨b, hb, k, rfl⟩ := exists_upperTriangular_mul_compactOpen F g
  exact ⟨⟨b, B.mem_parabolic_of_isUpperTriangular b hb⟩, k, rfl⟩

/-- Permutation matrices are integral. -/
theorem permutation_mem_compactOpen {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    permutation N F.Carrier τ ∈ compactOpen F N := by
  change _ ∈ GeneralLinearGroup.integralSubgroup (Fin N) _
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [permutation_entry]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · rw [permutation_inv, permutation_entry]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _

/-- The Tits sign matrices are integral. -/
theorem titsSign_mem_compactOpen {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    titsSign F τ ∈ compactOpen F N := by
  have hsign : ∀ k : ℕ, (-1 : F.Carrier) ^ k ∈ F.canonicalTopologicalData.Integers :=
    fun k => Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) k
  change _ ∈ GeneralLinearGroup.integralSubgroup (Fin N) _
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) i j ∈ _
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hsign _
    · exact Subring.zero_mem _
  · change Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) i j ∈ _
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hsign _
    · exact Subring.zero_mem _

/-- The Weyl representative `w_σ` lies in `K`. -/
theorem weylRepresentative_mem_compactOpen {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative B σ ∈ compactOpen F N :=
  mul_mem (permutation_mem_compactOpen F _) (titsSign_mem_compactOpen F _)

/-! ### Conjugated semidirect decompositions -/

section Conjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The Levi projection of a conjugated semidirect decomposition is the conjugate of the
original projection. -/
theorem conjugateWithLevi_projection_val {P M U N : Subgroup G}
    (h : IsSemidirectDecomposition P M U) (g : G)
    (hMN : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (q : conjugateSubgroup g P) :
    (((h.conjugateWithLevi g hMN).projection q : N) : G) =
      g * (h.projection ⟨g⁻¹ * (q : G) * g, (mem_conjugateSubgroup g P _).mp q.2⟩ : G) *
        g⁻¹ := by
  have hm : g * (h.projection ⟨g⁻¹ * (q : G) * g,
      (mem_conjugateSubgroup g P _).mp q.2⟩ : G) * g⁻¹ ∈ N := by
    rw [hMN]
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
      (h.projection ⟨g⁻¹ * (q : G) * g, (mem_conjugateSubgroup g P _).mp q.2⟩).2
  have hu := h.projection_inv_mul_mem
    ⟨g⁻¹ * (q : G) * g, (mem_conjugateSubgroup g P _).mp q.2⟩
  have := ((h.conjugateWithLevi g hMN).projection_eq_iff q ⟨_, hm⟩).mpr (by
    rw [mem_conjugateSubgroup]
    have e : g⁻¹ * ((g * (h.projection ⟨g⁻¹ * (q : G) * g,
        (mem_conjugateSubgroup g P _).mp q.2⟩ : G) * g⁻¹)⁻¹ * (q : G)) * g =
        ((h.projection ⟨g⁻¹ * (q : G) * g,
          (mem_conjugateSubgroup g P _).mp q.2⟩ : G))⁻¹ * (g⁻¹ * (q : G) * g) := by
      group
    rw [e]
    exact hu)
  rw [this]

/-- Conjugation preserves continuity of the Levi projection. -/
theorem continuous_conjugateWithLevi_projection {P M U N : Subgroup G}
    (h : IsSemidirectDecomposition P M U) (g : G)
    (hMN : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (hr : Continuous h.projection) :
    Continuous (h.conjugateWithLevi g hMN).projection := by
  have hin : Continuous fun q : conjugateSubgroup g P =>
      (⟨g⁻¹ * (q : G) * g, (mem_conjugateSubgroup g P _).mp q.2⟩ : P) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hval : Continuous fun q : conjugateSubgroup g P =>
      (((h.conjugateWithLevi g hMN).projection q : N) : G) := by
    have e : (fun q : conjugateSubgroup g P =>
        (((h.conjugateWithLevi g hMN).projection q : N) : G)) = fun q : conjugateSubgroup g P =>
          g * (h.projection ⟨g⁻¹ * (q : G) * g, (mem_conjugateSubgroup g P _).mp q.2⟩ : G) *
            g⁻¹ :=
      funext fun q => conjugateWithLevi_projection_val h g hMN q
    rw [e]
    exact (continuous_const.mul (continuous_subtype_val.comp (hr.comp hin))).mul
      continuous_const
  exact continuous_induced_rng.2 hval

/-- Conjugates of limits of compact subgroups are limits of compact subgroups. -/
theorem isLimitOfCompactSubgroups_conjugateSubgroup {U : Subgroup G} (g : G)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups U) :
    Jacquet.Localization.IsLimitOfCompactSubgroups (conjugateSubgroup g U) := by
  intro C hC
  let φ : conjugateSubgroup g U →* U :=
    { toFun := fun x => ⟨g⁻¹ * (x : G) * g, (mem_conjugateSubgroup g U _).mp x.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  let ψ : U →* conjugateSubgroup g U :=
    { toFun := fun u => ⟨g * (u : G) * g⁻¹, by
        rw [mem_conjugateSubgroup]
        simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using u.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  have hφ : Continuous φ :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hψ : Continuous ψ :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  obtain ⟨K, hK, hCK⟩ := hU (φ '' C) (hC.image hφ)
  refine ⟨K.map ψ, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hK.image hψ
  · intro c hc
    refine ⟨φ c, hCK ⟨c, hc, rfl⟩, ?_⟩
    ext
    change g * (g⁻¹ * (c : G) * g) * g⁻¹ = c
    group

end Conjugate

/-! ### The conjugate parabolic `P' = w_σ⁻¹ P_{σB} w_σ` -/

section ConjugateParabolic

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The Tits signs are block diagonal for every block shape. -/
theorem titsSign_mem_leviSubgroup (τ : Equiv.Perm (Fin N)) :
    titsSign F τ ∈ B.leviSubgroup F.Carrier := by
  apply B.mem_leviSubgroup_of_apply_eq_zero
  intro x z hxz
  change Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ j) x z = 0
  rw [Matrix.diagonal_apply_ne]
  rintro rfl
  exact hxz rfl

/-- `w_σ` conjugates the block Levi of `B` onto that of `σB`. -/
theorem mem_leviSubgroup_iff_conj (x : GeneralLinear N F.Carrier) :
    x ∈ B.leviSubgroup F.Carrier ↔
      weylRepresentative B σ * x * (weylRepresentative B σ)⁻¹ ∈
        (permutedShape B σ).leviSubgroup F.Carrier := by
  have hconj := CuspidalSupport.conjugatesLevi_blockPermutation (F := F.Carrier) B σ⁻¹
  unfold CuspidalSupport.ConjugatesLevi at hconj
  have hS := titsSign_mem_leviSubgroup F B (B.blockPermutation σ⁻¹)
  have key : weylRepresentative B σ * x * (weylRepresentative B σ)⁻¹ =
      permutation N F.Carrier (B.blockPermutation σ⁻¹) *
        (titsSign F (B.blockPermutation σ⁻¹) * x * (titsSign F (B.blockPermutation σ⁻¹))⁻¹) *
          (permutation N F.Carrier (B.blockPermutation σ⁻¹))⁻¹ := by
    change titsLift F _ * x * (titsLift F _)⁻¹ = _
    unfold titsLift
    group
  rw [key]
  generalize permutation N F.Carrier (B.blockPermutation σ⁻¹) = π at hconj ⊢
  generalize titsSign F (B.blockPermutation σ⁻¹) = S at hS ⊢
  change _ ↔ _ ∈ (B.permute σ⁻¹).leviSubgroup F.Carrier
  rw [← hconj]
  constructor
  · intro hx
    exact ⟨S * x * S⁻¹, mul_mem (mul_mem hS hx) (inv_mem hS), rfl⟩
  · rintro ⟨y, hyM, hy⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy
    have hy' : y = S * x * S⁻¹ := by
      simpa only [mul_left_inj, mul_right_inj] using hy
    have hx : x = S⁻¹ * y * S := by rw [hy']; group
    rw [hx]
    exact mul_mem (mul_mem (inv_mem hS) hyM) hS

/-- The literal conjugation condition identifying the Levi of `P'` with that of `P_B`. -/
theorem leviSubgroup_conj_iff (x : GeneralLinear N F.Carrier) :
    x ∈ B.leviSubgroup F.Carrier ↔
      (weylRepresentative B σ)⁻¹⁻¹ * x * (weylRepresentative B σ)⁻¹ ∈
        (permutedShape B σ).leviSubgroup F.Carrier := by
  rw [inv_inv]
  exact mem_leviSubgroup_iff_conj F B σ x

/-- The conjugate parabolic `P' = w_σ⁻¹ P_{σB} w_σ`. -/
def targetParabolic : Subgroup (GeneralLinear N F.Carrier) :=
  conjugateSubgroup (weylRepresentative B σ)⁻¹ ((permutedShape B σ).parabolic F.Carrier)

/-- The Library's target radical is the conjugate `w_σ⁻¹ U_{σB} w_σ`. -/
theorem targetRadical_eq :
    targetRadical F B σ = conjugateSubgroup (weylRepresentative B σ)⁻¹
      ((permutedShape B σ).unipotentSubgroup F.Carrier) := by
  ext x
  rw [mem_conjugateSubgroup, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : weylRepresentative B σ * ((MulAut.conj (weylRepresentative B σ)⁻¹).toMonoidHom y) *
        (weylRepresentative B σ)⁻¹ = y := by
      change weylRepresentative B σ * ((weylRepresentative B σ)⁻¹ * y *
        (weylRepresentative B σ)⁻¹⁻¹) * (weylRepresentative B σ)⁻¹ = y
      group
    rw [e]
    exact hy
  · intro hx
    refine ⟨_, hx, ?_⟩
    change (weylRepresentative B σ)⁻¹ * (weylRepresentative B σ * x *
      (weylRepresentative B σ)⁻¹) * (weylRepresentative B σ)⁻¹⁻¹ = x
    group

/-- The semidirect decomposition `P' = M ⋉ U'` of the conjugate parabolic, with Levi the
block Levi of `B` and radical the Library's target radical. -/
theorem targetDecomposition :
    IsSemidirectDecomposition (targetParabolic F B σ) (B.leviSubgroup F.Carrier)
      (targetRadical F B σ) := by
  rw [targetRadical_eq]
  exact (permutedShape B σ).generalSemidirectDecomposition.conjugateWithLevi _
    (leviSubgroup_conj_iff F B σ)

theorem isClosed_targetParabolic :
    IsClosed (targetParabolic F B σ : Set (GeneralLinear N F.Carrier)) :=
  isClosed_conjugateSubgroup _ ((permutedShape B σ).isClosed_parabolic F.Carrier)

theorem isClosed_targetRadical :
    IsClosed (targetRadical F B σ : Set (GeneralLinear N F.Carrier)) := by
  rw [targetRadical_eq]
  exact isClosed_conjugateSubgroup _ ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)

/-- The source Levi projection is continuous. -/
theorem continuous_sourceProjection :
    Continuous (B.generalSemidirectDecomposition (F := F.Carrier)).projection := by
  have : (B.generalSemidirectDecomposition (F := F.Carrier)).projection =
      fun g => B.leviEquivContinuous F.Carrier (B.leviProjectionContinuous F.Carrier g) := by
    funext g
    exact B.generalSemidirectDecomposition_projection g
  rw [this]
  exact (B.leviEquivContinuous F.Carrier).continuous.comp
    (B.leviProjectionContinuous F.Carrier).continuous

/-- The target Levi projection is continuous. -/
theorem continuous_targetProjection :
    Continuous (targetDecomposition F B σ).projection := by
  have key : ∀ (U' : Subgroup (GeneralLinear N F.Carrier))
      (hU' : U' = conjugateSubgroup (weylRepresentative B σ)⁻¹
        ((permutedShape B σ).unipotentSubgroup F.Carrier))
      (h' : IsSemidirectDecomposition (targetParabolic F B σ) (B.leviSubgroup F.Carrier) U'),
      Continuous h'.projection := by
    rintro U' rfl h'
    exact continuous_conjugateWithLevi_projection
      ((permutedShape B σ).generalSemidirectDecomposition) _ (leviSubgroup_conj_iff F B σ)
      (continuous_sourceProjection F (permutedShape B σ))
  exact key _ (targetRadical_eq F B σ) _

/-- The Iwasawa factorization `G = P' K`. -/
theorem exists_targetParabolic_mul_compactOpen (g : GeneralLinear N F.Carrier) :
    ∃ q : targetParabolic F B σ, ∃ k : compactOpen F N,
      g = (q : GeneralLinear N F.Carrier) * (k : GeneralLinear N F.Carrier) := by
  obtain ⟨q, k, hqk⟩ := exists_parabolic_mul_compactOpen F (permutedShape B σ)
    (weylRepresentative (F := F) B σ * g)
  have hq : (weylRepresentative (F := F) B σ)⁻¹ * (q : GeneralLinear N F.Carrier) *
      weylRepresentative (F := F) B σ ∈ targetParabolic F B σ := by
    change _ ∈ conjugateSubgroup _ _
    rw [mem_conjugateSubgroup, inv_inv]
    have e : weylRepresentative (F := F) B σ * ((weylRepresentative (F := F) B σ)⁻¹ *
        (q : GeneralLinear N F.Carrier) * weylRepresentative (F := F) B σ) *
          (weylRepresentative (F := F) B σ)⁻¹ = q := by group
    rw [e]
    exact q.2
  have hk :
      (weylRepresentative (F := F) B σ)⁻¹ * (k : GeneralLinear N F.Carrier) ∈ compactOpen F N :=
    mul_mem (inv_mem (weylRepresentative_mem_compactOpen F B σ)) k.2
  refine ⟨⟨_, hq⟩, ⟨_, hk⟩, ?_⟩
  change g = (weylRepresentative (F := F) B σ)⁻¹ * (q : GeneralLinear N F.Carrier) *
    weylRepresentative (F := F) B σ *
      ((weylRepresentative (F := F) B σ)⁻¹ * (k : GeneralLinear N F.Carrier))
  have e : g = (weylRepresentative (F := F) B σ)⁻¹ * (weylRepresentative (F := F) B σ * g) := by
    group
  rw [e, hqk]
  group

/-- The radical of a standard block parabolic is a limit of compact subgroups. -/
theorem unipotentSubgroup_isLimitOfCompactSubgroups (C : BlockShape N) :
    Jacquet.Localization.IsLimitOfCompactSubgroups (C.unipotentSubgroup F.Carrier) :=
  IntegralIdentification.isLimitOfCompactSubgroups_of_le (C.unipotentSubgroup_le_upperUnipotent)
    (C.isClosed_unipotentSubgroup F.Carrier)
    (upperUnipotent_isLimitOfCompactSubgroups F F.canonicalTopologicalData N)

theorem sourceRadical_isUnimodular :
    IsUnimodularModulus (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) :=
  isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
    (unipotentSubgroup_isLimitOfCompactSubgroups F B)

theorem targetRadical_isUnimodular :
    IsUnimodularModulus (targetRadical F B σ) (isClosed_targetRadical F B σ) := by
  apply isUnimodularModulus_of_isLimitOfCompactSubgroups
  rw [targetRadical_eq]
  exact isLimitOfCompactSubgroups_conjugateSubgroup _
    (unipotentSubgroup_isLimitOfCompactSubgroups F _)

end ConjugateParabolic

end Langlands.NormalizedIntertwining.Unnormalized
