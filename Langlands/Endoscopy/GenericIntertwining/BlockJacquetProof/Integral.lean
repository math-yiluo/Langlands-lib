import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.Whittaker.OpenStabilizer
import Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay
import Langlands.Group.GL.TriangularParabolic

/-! # Equivariance of the block Jacquet integrand -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open MeasureTheory HarmonicAnalysis Whittaker Plancherel

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {N : ℕ} (B : BlockShape N)

theorem long_eq_reverseMatrix :
    long F B = (B.reverseMatrix F.Carrier)⁻¹ * titsSign F B.reversePermutation.symm := by
  rw [BlockShape.reverseMatrix, permutation_inv]
  rfl

theorem reversePermutation_symm_eq :
    B.reversePermutation.symm = B.blockPermutation Fin.revPerm⁻¹ := rfl

theorem permutedShape_revPerm : permutedShape B Fin.revPerm = B.reverse := rfl

theorem titsSign_block (i : Fin B.length) (a b : Fin (B.size i)) :
    ((-1 : F.Carrier) ^ titsExponent B.reversePermutation.symm (B.index i a)) =
      (-1 : F.Carrier) ^ titsExponent B.reversePermutation.symm (B.index i b) := by
  rw [reversePermutation_symm_eq]
  congr 1
  apply titsExponent_eq_of_blockIndex_eq
  change (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)).1 = (B.indexEquiv.symm (B.indexEquiv ⟨i, b⟩)).1
  simp

/-- On the diagonal blocks of `B`, conjugation by the long element agrees
with conjugation by the block reversal: the Tits signs are constant on blocks. -/
theorem long_conj_entry (x : GeneralLinear N F.Carrier) (i : Fin B.length)
    (a b : Fin (B.size i)) :
    ((long F B)⁻¹ * x * long F B) (B.index i a) (B.index i b) =
      MulAut.conj (B.reverseMatrix F.Carrier) x (B.index i a) (B.index i b) := by
  have he : (long F B)⁻¹ * x * long F B = (titsSign F B.reversePermutation.symm)⁻¹ *
      MulAut.conj (B.reverseMatrix F.Carrier) x * titsSign F B.reversePermutation.symm := by
    rw [long_eq_reverseMatrix, MulAut.conj_apply]
    group
  have hS : ((titsSign F B.reversePermutation.symm : GeneralLinear N F.Carrier) :
      Matrix (Fin N) (Fin N) F.Carrier) =
      Matrix.diagonal fun j => (-1 : F.Carrier) ^ titsExponent B.reversePermutation.symm j := rfl
  have hSi : (((titsSign F B.reversePermutation.symm)⁻¹ : GeneralLinear N F.Carrier) :
      Matrix (Fin N) (Fin N) F.Carrier) =
      Matrix.diagonal fun j => (-1 : F.Carrier) ^ titsExponent B.reversePermutation.symm j := rfl
  rw [he]
  change (((titsSign F B.reversePermutation.symm)⁻¹ *
      MulAut.conj (B.reverseMatrix F.Carrier) x * titsSign F B.reversePermutation.symm :
      GeneralLinear N F.Carrier) : Matrix (Fin N) (Fin N) F.Carrier) _ _ = _
  rw [Units.val_mul, Units.val_mul, hSi, hS]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [titsSign_block F B i a b, mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem weylRepresentative_revPerm : weylRepresentative (F := F) B Fin.revPerm = long F B :=
  (long_eq F B).symm

theorem long_conj_mem_levi {x : GeneralLinear N F.Carrier}
    (hx : x ∈ B.reverse.leviSubgroup F.Carrier) :
    (long F B)⁻¹ * x * long F B ∈ B.leviSubgroup F.Carrier := by
  rw [mem_leviSubgroup_iff_conj F B Fin.revPerm, weylRepresentative_revPerm]
  have : long F B * ((long F B)⁻¹ * x * long F B) * (long F B)⁻¹ = x := by group
  rw [this]
  exact hx

theorem reverse_conj_mem_parabolic {x : GeneralLinear N F.Carrier}
    (hx : x ∈ B.reverse.leviSubgroup F.Carrier) :
    MulAut.conj ((B.reverseMatrix F.Carrier)⁻¹)⁻¹ x ∈ B.parabolic F.Carrier := by
  have hS : titsSign F B.reversePermutation.symm ∈ B.leviSubgroup F.Carrier :=
    titsSign_mem_leviSubgroup F B _
  have he : MulAut.conj ((B.reverseMatrix F.Carrier)⁻¹)⁻¹ x =
      titsSign F B.reversePermutation.symm * ((long F B)⁻¹ * x * long F B) *
        (titsSign F B.reversePermutation.symm)⁻¹ := by
    rw [long_eq_reverseMatrix, MulAut.conj_apply]
    group
  rw [he]
  apply B.generalSemidirectDecomposition.levi_le
  exact mul_mem (mul_mem hS (long_conj_mem_levi F B hx)) (inv_mem hS)

/-- An upper unipotent element of the reversed Levi, as a point of the open stabilizer. -/
def reverseStabilizer (x : upperUnipotent N F.Carrier)
    (hx : (x : GeneralLinear N F.Carrier) ∈ B.reverse.leviSubgroup F.Carrier) :
    Whittaker.openStabilizer B F.Carrier :=
  ⟨x, reverse_conj_mem_parabolic F B hx⟩

/-- The Levi point `w⁻¹ x w`, for `x` in the reversed Levi. -/
def longLevi (x : GeneralLinear N F.Carrier) (hx : x ∈ B.reverse.leviSubgroup F.Carrier) :
    B.leviSubgroup F.Carrier :=
  ⟨(long F B)⁻¹ * x * long F B, long_conj_mem_levi F B hx⟩

theorem leviBlock_longLevi (x : upperUnipotent N F.Carrier)
    (hx : (x : GeneralLinear N F.Carrier) ∈ B.reverse.leviSubgroup F.Carrier) (i : Fin B.length) :
    leviBlock F B i (longLevi F B x hx) =
      (Whittaker.openStabilizerEquiv B F.Carrier (reverseStabilizer F B x hx) i).val := by
  rw [Whittaker.openStabilizerEquiv_apply_val]
  ext a b
  rw [leviBlock_apply, BlockShape.leviProjection_apply]
  change ((long F B)⁻¹ * x.val * long F B) (B.index i a) (B.index i b) =
    MulAut.conj ((B.reverseMatrix F.Carrier)⁻¹)⁻¹ x.val (B.index i a) (B.index i b)
  rw [inv_inv, long_conj_entry]

theorem longLevi_mem (x : upperUnipotent N F.Carrier)
    (hx : (x : GeneralLinear N F.Carrier) ∈ B.reverse.leviSubgroup F.Carrier) :
    (B.leviEquiv F.Carrier).symm (longLevi F B x hx) ∈ leviUpperUnipotent (F := F.Carrier) B := by
  intro i _
  change leviBlock F B i (longLevi F B x hx) ∈ upperUnipotent (B.size i) F.Carrier
  rw [leviBlock_longLevi]
  exact (Whittaker.openStabilizerEquiv B F.Carrier (reverseStabilizer F B x hx) i).property

/-- The Levi Whittaker character of `w⁻¹ x w` is the entrywise character of `x`. -/
theorem leviWhittakerCharacter_longLevi (ψ : AddChar F.Carrier ℂ) (x : upperUnipotent N F.Carrier)
    (hx : (x : GeneralLinear N F.Carrier) ∈ B.reverse.leviSubgroup F.Carrier) :
    leviWhittakerCharacter B ψ ⟨_, longLevi_mem F B x hx⟩ = entrywiseCharacter ψ N x := by
  rw [leviWhittakerCharacter_apply]
  have h := Whittaker.openStabilizerEquiv_character B F.Carrier ψ (reverseStabilizer F B x hx)
  change entrywiseCharacter ψ N x = _ at h
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  apply Subtype.ext
  exact leviBlock_longLevi F B x hx i

/-- A Levi point with unipotent blocks has block determinants of absolute value one. -/
theorem mem_commonNormKernel_of_unipotent (m : B.leviSubgroup F.Carrier)
    (hm : (B.leviEquiv F.Carrier).symm m ∈ leviUpperUnipotent (F := F.Carrier) B) :
    m ∈ commonNormKernel (leviNorms F B) := by
  rw [mem_commonNormKernel_leviNorms]
  intro i
  have hu : leviBlock F B i m ∈ upperUnipotent (B.size i) F.Carrier := hm i (Set.mem_univ i)
  have h : blockDeterminants F B m i = 1 := by
    apply Units.ext
    change (((leviBlock F B i m : GeneralLinear (B.size i) F.Carrier)) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F.Carrier).det = 1
    rw [Matrix.det_of_isUpperTriangular hu.1]
    simp only [show ∀ j, ((leviBlock F B i m : GeneralLinear (B.size i) F.Carrier) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F.Carrier) j j = 1 from hu.2,
      Finset.prod_const_one]
  rw [h, map_one]

/-- The half modulus of the standard parabolic is trivial on unipotent Levi points. -/
theorem half_levi_eq_one (m : B.leviSubgroup F.Carrier)
    (hm : (B.leviEquiv F.Carrier).symm m ∈ leviUpperUnipotent (F := F.Carrier) B) :
    (standard F B).half.toMonoidHom ⟨m.val, B.generalSemidirectDecomposition.levi_le m.2⟩
      = 1 := by
  rcases N with _ | n
  · have h1 : m = 1 := Subtype.ext (Units.ext (Matrix.ext fun i => Fin.elim0 i))
    subst h1
    exact map_one _
  · exact closedHalfCharacter_eq_one_of_mem_commonNormKernel F B
      (mem_commonNormKernel_of_unipotent F B m hm)

variable (π : Blocks.{u, v} F.canonicalTopologicalData B)

/-- The unramified twist is trivial on unipotent Levi points. -/
theorem leviAction_of_unipotent (s : Fin B.length → ℂ) (m : B.leviSubgroup F.Carrier)
    (hm : (B.leviEquiv F.Carrier).symm m ∈ leviUpperUnipotent (F := F.Carrier) B) :
    leviAction F B π s m = leviAction F B π 0 m := by
  have h := inducingAction_eq_twist F B π s
  change inducingAction F B π s m = inducingAction F B π 0 m
  rw [h]
  have h1 : (parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val m = 1 :=
    MonoidHom.mem_ker.mp ((parameterMap F B _).property
      (mem_commonNormKernel_of_unipotent F B m hm))
  change (((parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val m : ℂˣ) : ℂ) •
    inducingAction F B π 0 m = _
  rw [h1, Units.val_one, one_smul]

/-- Left covariance of a section under a unipotent Levi point. -/
theorem eval_levi_mul (s : Fin B.length → ℂ)
    (f : (standard F B).sections (leviAction F B π s)) (m : B.leviSubgroup F.Carrier)
    (hm : (B.leviEquiv F.Carrier).symm m ∈ leviUpperUnipotent (F := F.Carrier) B)
    (g : GeneralLinear N F.Carrier) :
    (standard F B).eval (leviAction F B π s) f (m.val * g) =
      leviAction F B π 0 m ((standard F B).eval (leviAction F B π s) f g) := by
  have hc := f.1.2 ⟨m.val, B.generalSemidirectDecomposition.levi_le m.2⟩ g
  have hh := half_levi_eq_one F B m hm
  have hp := B.generalSemidirectDecomposition.projection_levi m
  change (standard F B).eval (leviAction F B π s) f (m.val * g) =
    ((((standard F B).half.toMonoidHom ⟨m.val, B.generalSemidirectDecomposition.levi_le m.2⟩ :
      ℂˣ) : ℂ) • leviAction F B π s (B.generalSemidirectDecomposition.projection
        ⟨m.val, B.generalSemidirectDecomposition.levi_le m.2⟩))
      ((standard F B).eval (leviAction F B π s) f g) at hc
  rw [hc, hh, hp, Units.val_one, one_smul, leviAction_of_unipotent F B π s m hm]

/-- The Levi functional transforms by the Levi Whittaker character. -/
theorem functional_leviAction (ψ : AddChar F.Carrier ℂ)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (m : B.leviSubgroup F.Carrier)
    (hm : (B.leviEquiv F.Carrier).symm m ∈ leviUpperUnipotent (F := F.Carrier) B)
    (v : BlockTensor F.canonicalTopologicalData B π) :
    ω (leviAction F B π 0 m v) = (leviWhittakerCharacter B ψ ⟨_, hm⟩ : ℂ) * ω v :=
  hω ⟨_, hm⟩ v

/-! ### The reversed Levi part of an upper unipotent element -/

omit [Fact p.Prime] in
private theorem index_strictMono (B' : BlockShape N) (i : Fin B'.length) :
    StrictMono (B'.index i) := by
  intro a b hab
  change (B'.index i a).val < (B'.index i b).val
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have h : (a : ℕ) < b := hab
  omega

/-- The diagonal blocks of an upper unipotent Levi point are upper unipotent. -/
theorem leviBlock_mem_upperUnipotent (B' : BlockShape N) (m : B'.leviSubgroup F.Carrier)
    (hm : (m : GeneralLinear N F.Carrier) ∈ upperUnipotent N F.Carrier) (i : Fin B'.length) :
    leviBlock F B' i m ∈ upperUnipotent (B'.size i) F.Carrier := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · change leviBlock F B' i m a b = 0
    rw [leviBlock_apply]
    exact hm.1 (index_strictMono B' i hab)
  · change leviBlock F B' i m a a = 1
    rw [leviBlock_apply]
    exact hm.2 _

/-- The Haar modulus of a Levi on its radical is trivial on upper unipotent points. -/
theorem closedRestrictCharacter_eq_one (B' : BlockShape N) (m : B'.leviSubgroup F.Carrier)
    (hm : (m : GeneralLinear N F.Carrier) ∈ upperUnipotent N F.Carrier) :
    HaarModulus.closedRestrictCharacter (B'.unipotentSubgroup F.Carrier)
      (B'.isClosed_unipotentSubgroup F.Carrier) (B'.leviSubgroup F.Carrier)
      B'.generalSemidirectDecomposition.levi_le_normalizer m = 1 := by
  rcases N with _ | n
  · have h1 : m = 1 := Subtype.ext (Units.ext (Matrix.ext fun i => Fin.elim0 i))
    subst h1
    exact map_one _
  · have hk := mem_commonNormKernel_of_unipotent F B' m
      (fun i _ => leviBlock_mem_upperUnipotent F B' m hm i)
    have h := closedHalfCharacter_eq_one_of_mem_commonNormKernel F B' hk
    let := (B'.isClosed_unipotentSubgroup F.Carrier).locallyCompactSpace
    have hker := HaarModulus.halfCharacter_ker (B'.unipotentSubgroup F.Carrier)
      (B'.leviSubgroup F.Carrier) B'.generalSemidirectDecomposition.levi_le_normalizer
    have hm' : m ∈ (HaarModulus.halfCharacter (B'.unipotentSubgroup F.Carrier)
        (B'.leviSubgroup F.Carrier) B'.generalSemidirectDecomposition.levi_le_normalizer).ker :=
      h
    rw [hker] at hm'
    exact hm'

theorem mem_reverseParabolic (u : upperUnipotent N F.Carrier) :
    (u : GeneralLinear N F.Carrier) ∈ B.reverse.parabolic F.Carrier :=
  B.reverse.mem_parabolic_of_isUpperTriangular u.val u.2.1

/-- The reversed Levi component of an upper unipotent element. -/
def reverseLeviPart (u : upperUnipotent N F.Carrier) : B.reverse.leviSubgroup F.Carrier :=
  B.reverse.generalSemidirectDecomposition.projection ⟨u.val, mem_reverseParabolic F B u⟩

theorem reverseRadicalPart_mem (u : upperUnipotent N F.Carrier) :
    ((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹ * u.val ∈
      B.reverse.unipotentSubgroup F.Carrier :=
  B.reverse.generalSemidirectDecomposition.projection_inv_mul_mem _

theorem reverseLeviPart_mem_upperUnipotent (u : upperUnipotent N F.Carrier) :
    (reverseLeviPart F B u : GeneralLinear N F.Carrier) ∈ upperUnipotent N F.Carrier := by
  have h := B.reverse.unipotentSubgroup_le_upperUnipotent (reverseRadicalPart_mem F B u)
  have he : (reverseLeviPart F B u : GeneralLinear N F.Carrier) =
      u.val * (((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹ * u.val)⁻¹ := by
    group
  rw [he]
  exact mul_mem u.2 (inv_mem h)

/-- The reversed Levi component as an upper unipotent element. -/
def reverseLeviUnipotent (u : upperUnipotent N F.Carrier) : upperUnipotent N F.Carrier :=
  ⟨_, reverseLeviPart_mem_upperUnipotent F B u⟩

/-! ### Transformation of the integrand -/

/-- Conjugation by the inverse reversed Levi part, as a point of the normalizer. -/
def shiftConj (u : upperUnipotent N F.Carrier) :
    Subgroup.normalizer ((B.reverse.unipotentSubgroup F.Carrier : Set (GeneralLinear N F.Carrier))) :=
  ⟨((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹,
    B.reverse.generalSemidirectDecomposition.levi_le_normalizer (inv_mem (reverseLeviPart F B u).2)⟩

local instance reverseRadicalLocallyCompact :
    LocallyCompactSpace (B.reverse.unipotentSubgroup F.Carrier) :=
  (B.reverse.isClosed_unipotentSubgroup F.Carrier).locallyCompactSpace

local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

local instance reverseRadicalSecondCountable :
    SecondCountableTopology (B.reverse.unipotentSubgroup F.Carrier) :=
  TopologicalSpace.Subtype.secondCountableTopology _

variable [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]

/-- The change of variables `n ↦ m⁻¹ n u` on the reversed radical, where `m` is the
reversed Levi part of `u`. -/
def shiftEquiv (u : upperUnipotent N F.Carrier) :
    B.reverse.unipotentSubgroup F.Carrier ≃ᵐ B.reverse.unipotentSubgroup F.Carrier :=
  (HaarModulus.normalizerConj _ (shiftConj F B u)).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.mulRight ⟨_, reverseRadicalPart_mem F B u⟩)

theorem shiftEquiv_val (u : upperUnipotent N F.Carrier) (n : B.reverse.unipotentSubgroup F.Carrier) :
    (shiftEquiv F B u n : GeneralLinear N F.Carrier) =
      ((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹ * n.val * u.val := by
  change ((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹ * n.val *
    ((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹⁻¹ *
      (((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹ * u.val) = _
  group

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)
  [μ.IsAddHaarMeasure]

omit [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)] in
/-- A Haar measure is invariant under conjugation by a normalizer point of trivial modulus. -/
theorem map_normalizerConj_eq_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Subgroup G) [LocallyCompactSpace U] [mU : MeasurableSpace U]
    [hU : BorelSpace U] (ν : Measure U) [ν.IsHaarMeasure] [ν.Regular]
    (g : Subgroup.normalizer (U : Set G)) (hg : HaarModulus.normalizerCharacter U g = 1) :
    ν.map (HaarModulus.normalizerConj U g) = ν := by
  obtain rfl := hU.measurable_eq
  have hs := HaarModulus.normalizerCharacter_smul_map U g ν
  rw [hg, Units.val_one, one_smul] at hs
  exact hs

omit [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] in
theorem measurePreserving_shiftEquiv' (ν : Measure (B.reverse.unipotentSubgroup F.Carrier))
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (u : upperUnipotent N F.Carrier) :
    MeasurePreserving (shiftEquiv F B u) ν ν := by
  have hR : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hc : HaarModulus.normalizerCharacter (B.reverse.unipotentSubgroup F.Carrier)
      (shiftConj F B u) = 1 :=
    closedRestrictCharacter_eq_one F B.reverse ((reverseLeviPart F B u)⁻¹)
      (inv_mem (reverseLeviPart_mem_upperUnipotent F B u))
  have h1 : MeasurePreserving
      (HaarModulus.normalizerConj (B.reverse.unipotentSubgroup F.Carrier) (shiftConj F B u)) ν ν :=
    ⟨(HaarModulus.normalizerConj _ _).continuous.measurable,
      map_normalizerConj_eq_self _ ν _ hc⟩
  exact (measurePreserving_mul_right ν _).comp h1

theorem measurePreserving_shiftEquiv (u : upperUnipotent N F.Carrier) :
    MeasurePreserving (shiftEquiv F B u) (jacquetCell F B μ).μ (jacquetCell F B μ).μ := by
  let ν : Measure (B.reverse.unipotentSubgroup F.Carrier) := (jacquetCell F B μ).μ
  have hH : ν.IsHaarMeasure := (jacquetCell F B μ).haar
  have hI : ν.IsMulRightInvariant :=
    B.reverse.conjugatedRadicalMeasure_isMulRightInvariant F.Carrier _ _ _ μ 1
  exact measurePreserving_shiftEquiv' F B ν u

/-- The integrand of a right translate by an upper unipotent `u` is `χ(u)` times the
integrand after the change of variables `n ↦ m⁻¹ n u`. -/
theorem integrand_ind (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (s : Fin B.length → ℂ) (f : (standard F B).sections (leviAction F B π s))
    (u : upperUnipotent N F.Carrier) (n : B.reverse.unipotentSubgroup F.Carrier) :
    (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N) (standard F B)
        (leviAction F B π s) ω ((standard F B).ind (leviAction F B π s) u f) n =
      (entrywiseCharacter ψ.complex N u : ℂ) *
        (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N) (standard F B)
          (leviAction F B π s) ω f (shiftEquiv F B u n) := by
  have hx : ((reverseLeviUnipotent F B u : upperUnipotent N F.Carrier) :
      GeneralLinear N F.Carrier) ∈ B.reverse.leviSubgroup F.Carrier := (reverseLeviPart F B u).2
  have hg : (long F B)⁻¹ * n.val * u.val =
      (longLevi F B _ hx).val * ((long F B)⁻¹ * (shiftEquiv F B u n).val) := by
    rw [shiftEquiv_val]
    change _ = (long F B)⁻¹ * (reverseLeviPart F B u : GeneralLinear N F.Carrier) * long F B *
      ((long F B)⁻¹ * (((reverseLeviPart F B u : GeneralLinear N F.Carrier))⁻¹ * n.val * u.val))
    group
  have hχ : Subgroup.inclusion (jacquetCell F B μ).le n =
      reverseLeviUnipotent F B u * Subgroup.inclusion (jacquetCell F B μ).le (shiftEquiv F B u n) *
        u⁻¹ := by
    apply Subtype.ext
    change n.val = (reverseLeviPart F B u : GeneralLinear N F.Carrier) *
      (shiftEquiv F B u n : GeneralLinear N F.Carrier) * u.val⁻¹
    rw [shiftEquiv_val]
    group
  unfold JacquetCell.integrand
  change ω ((standard F B).eval (leviAction F B π s) f ((long F B)⁻¹ * n.val * u.val)) * _ =
    _ * (ω ((standard F B).eval (leviAction F B π s) f
      ((long F B)⁻¹ * (shiftEquiv F B u n).val)) * _)
  rw [hg, eval_levi_mul F B π s f _ (longLevi_mem F B _ hx),
    functional_leviAction F B π ψ.complex ω hω _ (longLevi_mem F B _ hx),
    leviWhittakerCharacter_longLevi, hχ, map_mul, map_mul, map_inv]
  have h1 := (entrywiseCharacter ψ.complex N (reverseLeviUnipotent F B u)).ne_zero
  have h2 := (entrywiseCharacter ψ.complex N
    (Subgroup.inclusion (jacquetCell F B μ).le (shiftEquiv F B u n))).ne_zero
  have h3 := (entrywiseCharacter ψ.complex N u).ne_zero
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- Right translation by `u` multiplies the Jacquet integral by `χ(u)`. -/
theorem hasIntegral_ind (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (s : Fin B.length → ℂ) {f : (standard F B).sections (leviAction F B π s)} {a : ℂ}
    (h : (jacquetCell F B μ).HasIntegral (entrywiseCharacter ψ.complex N) (standard F B)
      (leviAction F B π s) ω f a) (u : upperUnipotent N F.Carrier) :
    (jacquetCell F B μ).HasIntegral (entrywiseCharacter ψ.complex N) (standard F B)
      (leviAction F B π s) ω ((standard F B).ind (leviAction F B π s) u f)
      ((entrywiseCharacter ψ.complex N u : ℂ) * a) := by
  have hmp := measurePreserving_shiftEquiv F B μ u
  have he : (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N) (standard F B)
      (leviAction F B π s) ω ((standard F B).ind (leviAction F B π s) u f) =
      fun n => (entrywiseCharacter ψ.complex N u : ℂ) *
        (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N) (standard F B)
          (leviAction F B π s) ω f (shiftEquiv F B u n) :=
    funext fun n => integrand_ind F B π μ ψ ω hω s f u n
  refine ⟨?_, ?_⟩
  · rw [he]
    exact ((hmp.integrable_comp_emb (shiftEquiv F B u).measurableEmbedding).mpr h.1).const_mul _
  · rw [he, integral_const_mul, ← h.2]
    congr 1
    exact hmp.integral_comp' _

end Langlands.Endoscopy.GenericIntertwining.BlockModels
