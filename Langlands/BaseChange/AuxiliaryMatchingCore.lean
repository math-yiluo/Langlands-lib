import Langlands.BaseChange.AuxiliaryConjugateTest
import Langlands.BaseChange.AuxiliaryAdditiveCharacter
import Langlands.BaseChange.AuxiliaryExtensionTest
import Langlands.BaseChange.AuxiliaryGaloisConjugacy
import Langlands.BaseChange.AuxiliaryLevelChoice
import Langlands.BaseChange.AuxiliaryMatchingAssembly
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity
import Langlands.Representation.Smooth.SmallRealizationProof

/-!
# The auxiliary matching pair over a general basis

Assembly of auxiliary tests for Henniart–Herb, *Automorphic induction for GL(n)*,
Theorem 7.9 (printed p. 172), for unramified cyclic extensions of nonarchimedean local fields
and an arbitrary `F`-basis of `E`. The construction follows their Appendix A.1–A.5 (printed
pp. 185–189), with the scalar support window of `AuxiliaryGroupTest` and the counted Galois sum
of `AuxiliaryMatchingAssembly` in place of the printed support and cutoff.
-/

noncomputable section

set_option linter.overlappingInstances false

open ValuativeRel MeasureTheory Langlands.BushnellKutzko Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.JacquetLanglands Langlands.BaseChange.AuxiliaryTransfer

namespace Langlands.BaseChange.ResidueRigidity

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

section Helpers

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

/-- An integral matrix whose residue satisfies `IsRigidResidue` is invertible. -/
theorem isUnit_of_isRigidResidue {ζ : Matrix (Fin N) (Fin N) 𝒪[K]} {e M : ℕ}
    (h : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) : IsUnit ζ := by
  have hM : M ≠ 0 := fun h0 => h.natCast_ne_zero (by rw [h0, Nat.cast_zero])
  have hu := isUnit_of_pow_eq_one_of_ne_zero hM h.pow_eq_one
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
  exact (isUnit_map_iff _ _).1 hu

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An element of finite order has valuation `1`. -/
theorem valuation_eq_one_of_pow_eq_one {x : Kˣ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    valuation K (x : K) = 1 := by
  have h1 : valuation K (x : K) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]
  rcases lt_trichotomy (valuation K (x : K)) 1 with hlt | heq | hgt
  · exact absurd h1 (pow_lt_one₀ zero_le hlt hn).ne
  · exact heq
  · exact absurd h1 (one_lt_pow₀ hgt hn).ne'

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The determinant of an integral invertible matrix has valuation `1`. -/
theorem valuation_det_integralMap (g : Matrix.GeneralLinearGroup (Fin N) 𝒪[K]) :
    valuation K ((Matrix.GeneralLinearGroup.det (integralMap g) : Kˣ) : K) = 1 := by
  have h1 : ((Matrix.GeneralLinearGroup.det (integralMap g) : Kˣ) : K) =
      ((Matrix.GeneralLinearGroup.det g : 𝒪[K]ˣ) : 𝒪[K]) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
      integralMap_val]
    exact (RingHom.map_det 𝒪[K].subtype _).symm
  rw [h1]
  exact Valuation.Integers.one_of_isUnit (Valuation.integer.integers _) (Units.isUnit _)

end Helpers

section Helpers2

/-- Composing a circle-valued character with the inclusion into `ℂˣ` keeps its kernel. -/
theorem toUnits_comp_ker {X : Type*} [Group X] (Λ : X →* Circle) :
    (Circle.toUnits.comp Λ).ker = Λ.ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  constructor
  · intro h
    exact unitSphereToUnits_injective (h.trans (map_one _).symm)
  · intro h
    rw [h, map_one]

/-- The norm on units is continuous for module topologies. -/
theorem continuous_normUnits {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {E : Type v} [Field E] [TopologicalSpace E] [Algebra F E] [FiniteDimensional F E]
    [IsModuleTopology F E] : Continuous (LocalClassField.normUnits F E) := by
  let b := Module.finBasis F E
  have hn : Continuous (Algebra.norm F : E → F) := by
    simp_rw [show (Algebra.norm F : E → F) = fun x => (Algebra.leftMulMatrix b x).det from
      funext (Algebra.norm_eq_matrix_det b)]
    exact (IsModuleTopology.continuous_of_linearMap
      (Algebra.leftMulMatrix b).toLinearMap).matrix_det
  exact hn.units_map _

/-- Every Haar measure on `GL_n(K)`, `n > 0`, is right invariant. -/
theorem isMulRightInvariant_generalLinear {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
    [LocallyCompactSpace (GeneralLinear n K)] [SecondCountableTopology (GeneralLinear n K)]
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : (RankinSelberg.generalLinearHaar K k).IsMulRightInvariant :=
    RankinSelberg.generalLinearHaarRightInvariant K k
  rw [Measure.isMulLeftInvariant_eq_smul μ (RankinSelberg.generalLinearHaar K k)]
  infer_instance

/-- The centralizer of an element whose restriction is regular semisimple is commutative. -/
theorem glCentralizer_comm {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}
    (b : Module.Basis (Fin d) F E) {γ : GeneralLinear m E}
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) (x y : glCentralizer γ) :
    x * y = y * x := by
  obtain ⟨-, -, -, hrange⟩ := regularMatrixCentralizerAlgebra F (m * d)
    ((restrictionEmbedding b m γ : GeneralLinear (m * d) F) :
      Matrix (Fin (m * d)) (Fin (m * d)) F) hγ
  have hc : ∀ z : glCentralizer γ, Commute
      ((restrictionEmbedding b m (z : GeneralLinear m E) : GeneralLinear (m * d) F) :
        Matrix (Fin (m * d)) (Fin (m * d)) F)
      ((restrictionEmbedding b m γ : GeneralLinear (m * d) F) :
        Matrix (Fin (m * d)) (Fin (m * d)) F) := by
    intro z
    have hz : (z : GeneralLinear m E) ∈ Subgroup.centralizer {γ} := by
      rw [← glCentralizer_eq_centralizer]
      exact z.2
    rw [Subgroup.mem_centralizer_singleton_iff] at hz
    have := congrArg (fun w : GeneralLinear m E =>
      ((restrictionEmbedding b m w : GeneralLinear (m * d) F) :
        Matrix (Fin (m * d)) (Fin (m * d)) F)) hz
    simp only [map_mul, Units.val_mul] at this
    exact this
  obtain ⟨p, hp⟩ := (hrange _).2 (hc x)
  obtain ⟨q, hq⟩ := (hrange _).2 (hc y)
  have hxy : Commute ((restrictionEmbedding b m (x : GeneralLinear m E) :
      GeneralLinear (m * d) F) : Matrix (Fin (m * d)) (Fin (m * d)) F)
      ((restrictionEmbedding b m (y : GeneralLinear m E) : GeneralLinear (m * d) F) :
        Matrix (Fin (m * d)) (Fin (m * d)) F) := by
    rw [← hp, ← hq]
    exact (Commute.all p q).map _
  apply Subtype.ext
  apply Units.ext
  apply restrictionMatrixAlgHom_injective b
  have h := hxy.eq
  simp only [restrictionEmbedding_val] at h
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  exact h

end Helpers2

section GSide

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

theorem conjTest_scalar_mul (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) (hζ : IsUnit ζ) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (a : ℕ) (Λ : inducingGroup ζ hϖ a →* ℂˣ) (Q : GeneralLinear N K)
    (z : Kˣ) (g : GeneralLinear N K) :
    testFun ζ hζ hϖ a Λ (Q⁻¹ * (GeneralLinear.scalar z * g) * Q) =
      ((Λ ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : ℂˣ) : ℂ) * testFun ζ hζ hϖ a Λ (Q⁻¹ * g * Q) := by
  have h : Q⁻¹ * (GeneralLinear.scalar z * g) * Q =
      Matrix.GeneralLinearGroup.scalar (Fin N) z * (Q⁻¹ * g * Q) := by
    have hc := Matrix.GeneralLinearGroup.scalar_commute (n := Fin N) z Q⁻¹
    change Q⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin N) z * g) * Q = _
    rw [← mul_assoc, ← hc]
    simp only [mul_assoc]
  rw [h, testFun_scalar_mul]

/-- **The conjugated test on `GL_N(K)`.** -/
theorem conjTest_properties [CharZero K] (hN : 0 < N) (ζ : Matrix (Fin N) (Fin N) 𝒪[K])
    (hζ : IsUnit ζ) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) {e M : ℕ}
    (hζr : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M)
    (hirr : Irreducible (ζ.map (IsLocalRing.residue 𝒪[K])).charpoly)
    (ψ : AddChar K Circle) (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1)
    (hψO : ∃ c : 𝒪[K], ψ c ≠ 1) (l : Kˣ →* Circle) (Λ : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛopen : IsOpen ((Λ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)))
    (hΛ : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      ((Λ ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ))
    (Q : GeneralLinear N K) :
    (fun g => testFun ζ hζ hϖ a Λ (Q⁻¹ * g * Q)) ∈
        Submodule.span ℂ {f | IsSupercuspidalCoefficient f} ∧
      IsLocallyConstant (fun g => testFun ζ hζ hϖ a Λ (Q⁻¹ * g * Q)) ∧
      IsCompact (Hecke.CentralCharacterTest.quotientSupport
        (GeneralLinear.scalar : Kˣ →* GeneralLinear N K).range
        (fun g => testFun ζ hζ hϖ a Λ (Q⁻¹ * g * Q))) ∧
      ∀ g, testFun ζ hζ hϖ a Λ (Q⁻¹ * g * Q) ≠ 0 → IsRegularElliptic g := by
  have hloc : IsLocallyConstant (fun g => testFun ζ hζ hϖ a Λ (Q⁻¹ * g * Q)) :=
    (isLocallyConstant_testFun ζ hζ hϖ a Λ hΛopen).comp_continuous
      ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨conj_mem_span (testFun_mem_span ζ hζ hϖ a hN hζr ha ψ hψ hψO l Λ hΛopen hΛ) Q,
    hloc, ?_, ?_⟩
  · set Z := (GeneralLinear.scalar : Kˣ →* GeneralLinear N K).range
    have hcont : Continuous (fun k : GeneralLinear N K =>
        (QuotientGroup.mk (Q * (zetaGL ζ hζ * k) * Q⁻¹) : GeneralLinear N K ⧸ Z)) :=
      QuotientGroup.continuous_mk.comp
        ((continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const)
    have hK := (isCompact_principalCongruence (n := Fin N) hϖ a).image hcont
    refine isCompact_quotientSupport_of_subset (GeneralLinear.scalar : Kˣ →* GeneralLinear N K)
      (fun z g => Matrix.GeneralLinearGroup.scalar_commute z g) hloc
      (fun z => ((Λ ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : ℂˣ) : ℂ)) (fun z => Units.ne_zero _)
      (fun z g => conjTest_scalar_mul ζ hζ hϖ a Λ Q z g) hK ?_
    intro g hg
    obtain ⟨c, k, hk, hck⟩ := (mem_testSet_iff ζ hζ hϖ a _).1
      ((testFun_ne_zero_iff ζ hζ hϖ a Λ _).1 hg)
    refine ⟨k, hk, ?_⟩
    change QuotientGroup.mk _ = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    refine ⟨c, ?_⟩
    have hg' : g = Q * (zetaGL ζ hζ * (Matrix.GeneralLinearGroup.scalar (Fin N) c * k)) * Q⁻¹ := by
      rw [← hck]
      group
    have hc1 := Matrix.GeneralLinearGroup.scalar_commute (n := Fin N) c k
    have hc2 := Matrix.GeneralLinearGroup.scalar_commute (n := Fin N) c (zetaGL ζ hζ)
    have hc3 := Matrix.GeneralLinearGroup.scalar_commute (n := Fin N) c Q
    change Matrix.GeneralLinearGroup.scalar (Fin N) c = _
    rw [hg', hc1]
    have h3 : (Q * (zetaGL ζ hζ * k) * Q⁻¹)⁻¹ *
        (Q * (zetaGL ζ hζ * (k * Matrix.GeneralLinearGroup.scalar (Fin N) c)) * Q⁻¹) =
        Q * Matrix.GeneralLinearGroup.scalar (Fin N) c * Q⁻¹ := by
      group
    rw [h3, ← hc3]
    group
  · intro g hg
    have hS := (testFun_ne_zero_iff ζ hζ hϖ a Λ _).1 hg
    have h1 := isRegularElliptic_of_mem_testSet ζ hζ hϖ a ha hirr hS
    have h2 : g = Q * (Q⁻¹ * g * Q) * Q⁻¹ := by group
    rw [h2]
    exact (isRegularElliptic_conj_iff Q _).2 h1

end GSide

section BasisChange

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}

/-- Over the basis `b`, the test `C · Δ · (φ ∘ ι_b)` with `φ` conjugated by the change of basis
is the test over `b₀`. -/
theorem transferTest_basis {m : ℕ} (b b₀ : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (σ : E ≃ₐ[F] E) (e₀ : E) (C : ℂ) (φ : GeneralLinear (m * d) F → ℂ) :
    (fun h => C * inductionTransferFactor b κ σ e₀ h *
        φ ((basisChange b b₀ m)⁻¹ * restrictionEmbedding b m h * basisChange b b₀ m)) =
      fun h => C * inductionTransferFactor b₀ κ σ e₀ h * φ (restrictionEmbedding b₀ m h) := by
  funext h
  rw [inductionTransferFactor_basis κ e₀ b b₀, restrictionEmbedding_eq_basisChange b b₀]
  congr 2
  group

end BasisChange

section ESide

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] {d : ℕ} {b₀ : Module.Basis (Fin d) F E}
  (hb₀ : IsIntegralBasis b₀) (b : Module.Basis (Fin d) F E)
  {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
  (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)
  {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) {m : ℕ}
  (ζ : Matrix (Fin m) (Fin m) 𝒪[E]) (hζ : IsUnit ζ) (hζG : IsUnit (hb₀.restrictionIntegral m ζ))
  {a : ℕ} (ha : 1 ≤ a)
  (hsep : ((hb₀.restrictionIntegral m ζ).map (IsLocalRing.residue 𝒪[F])).charpoly.Separable)
  (κ : Fˣ →* Circle) (hκu : ∀ v : Fˣ, valuation F (v : F) = 1 → κ v = 1) {e₀ : E}
  (he₀ : e₀ ≠ 0) (he : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
  (ΛG : inducingGroup (hb₀.restrictionIntegral m ζ) hϖ a →* ℂˣ)
  (ΛH : inducingGroup ζ hϖ' a →* ℂˣ)
  (hscal : ∀ c : Fˣ,
    ((ΛH ⟨_, scalar_mem_inducingGroup ζ hϖ' a (Units.map (algebraMap F E).toMonoidHom c)⟩ :
      ℂˣ) : ℂ) =
      ((ΛG ⟨_, scalar_mem_inducingGroup _ hϖ a c⟩ : ℂˣ) : ℂ) *
        ((κ c : Circle) : ℂ) ^ (m * m * pairCount d))
  (hK : ∀ k (hk : k ∈ principalCongruence (n := Fin m) hϖ' a),
    ((ΛH ⟨k, principalCongruence_le_inducingGroup ζ hϖ' a hk⟩ : ℂˣ) : ℂ) =
      ((ΛG ⟨restrictionEmbedding b₀ m k, principalCongruence_le_inducingGroup _ hϖ a
        ((restrictionEmbedding_mem_principalCongruence_iff hb₀ hϖ hϖ' hϖϖ a k).2 hk)⟩ : ℂˣ) : ℂ))
  (C : ℂ)

end ESide

section Input

/-- Conjugation `g ↦ Q⁻¹ g Q` as a group homomorphism. -/
def conjHom {G : Type*} [Group G] (Q : G) : G →* G where
  toFun g := Q⁻¹ * g * Q
  map_one' := by group
  map_mul' x y := by group

theorem conjHom_apply {G : Type*} [Group G] (Q g : G) : conjHom Q g = Q⁻¹ * g * Q :=
  rfl

/-- An automorphism of an algebra with its module topology acts continuously, entrywise, on
the general linear group. -/
theorem continuous_entrywiseAut_moduleTopology {F : Type u} [CommRing F] [TopologicalSpace F]
    {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) : Continuous (entrywiseAut σ n) := by
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd F E
  have hσ : Continuous σ := IsModuleTopology.continuous_of_linearMap σ.toLinearMap
  let f : Matrix (Fin n) (Fin n) E →+* Matrix (Fin n) (Fin n) E :=
    RingHom.mapMatrix (σ : E →+* E)
  have hf : Continuous f := continuous_matrix fun i j => hσ.comp (continuous_apply_apply i j)
  exact hf.units_map f.toMonoidHom

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- The conjugate `Q J Q⁻¹` of the compact open subgroup `J = O_F[ζ]^× K_a(F)`. -/
def conjCore (Q : GeneralLinear N F) (ζ : Matrix (Fin N) (Fin N) 𝒪[F]) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) (a : ℕ) : OpenSubgroup (GeneralLinear N F) :=
  (inducingCore ζ hϖ a).comap (conjHom Q)
    ((continuous_const.mul continuous_id).mul continuous_const)

theorem mem_conjCore {Q : GeneralLinear N F} {ζ : Matrix (Fin N) (Fin N) 𝒪[F]} {ϖ : 𝒪[F]}
    {hϖ : Irreducible ϖ} {a : ℕ} {k : GeneralLinear N F} :
    k ∈ conjCore Q ζ hϖ a ↔ Q⁻¹ * k * Q ∈ inducingCore ζ hϖ a :=
  Iff.rfl

theorem isCompact_conjCore (Q : GeneralLinear N F) (ζ : Matrix (Fin N) (Fin N) 𝒪[F])
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (a : ℕ) :
    IsCompact (conjCore Q ζ hϖ a : Set (GeneralLinear N F)) := by
  have hset : (conjCore Q ζ hϖ a : Set (GeneralLinear N F)) =
      (fun k => Q * k * Q⁻¹) '' (inducingCore ζ hϖ a : Set (GeneralLinear N F)) := by
    ext g
    constructor
    · intro hg
      refine ⟨Q⁻¹ * g * Q, hg, ?_⟩
      group
    · rintro ⟨k, hk, rfl⟩
      show Q⁻¹ * (Q * k * Q⁻¹) * Q ∈ inducingCore ζ hϖ a
      have h1 : Q⁻¹ * (Q * k * Q⁻¹) * Q = k := by group
      rw [h1]
      exact hk
  rw [hset]
  exact (isCompact_inducingCore ζ hϖ a).image
    ((continuous_const.mul continuous_id).mul continuous_const)

theorem valuation_det_of_mem_conjCore {Q : GeneralLinear N F}
    {ζ : Matrix (Fin N) (Fin N) 𝒪[F]} {ϖ : 𝒪[F]} {hϖ : Irreducible ϖ} {a : ℕ}
    {k : GeneralLinear N F} (hk : k ∈ conjCore Q ζ hϖ a) :
    valuation F ((GeneralLinear.determinant k : Fˣ) : F) = 1 := by
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.1 (mem_conjCore.1 hk)
  have hdet : GeneralLinear.determinant k = Matrix.GeneralLinearGroup.det (Q⁻¹ * k * Q) := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (Matrix.GeneralLinearGroup.det k), mul_assoc,
      inv_mul_cancel, mul_one]
  rw [hdet, ← hg]
  exact valuation_det_integralMap g

theorem rigid_conjTestSet [Nonempty (Fin N)] (Q : GeneralLinear N F)
    {ζ : Matrix (Fin N) (Fin N) 𝒪[F]} (hζ : IsUnit ζ) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {a : ℕ}
    (ha : 1 ≤ a) {e M : ℕ} (hζr : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[F])) e M)
    {x : GeneralLinear N F} (hx : Q⁻¹ * x * Q ∈ testSet ζ hζ hϖ a) (g : GeneralLinear N F)
    (hg : Q⁻¹ * (g⁻¹ * x * g) * Q ∈ testSet ζ hζ hϖ a) :
    ∃ z : Fˣ, ∃ k ∈ conjCore Q ζ hϖ a, g = GeneralLinear.scalar z * k := by
  have hx' := testSet_subset_supportSet ζ hζ hϖ a hx
  have hg' : (Q⁻¹ * g * Q)⁻¹ * (Q⁻¹ * x * Q) * (Q⁻¹ * g * Q) ∈ supportSet ζ ϖ a := by
    have h1 : (Q⁻¹ * g * Q)⁻¹ * (Q⁻¹ * x * Q) * (Q⁻¹ * g * Q) = Q⁻¹ * (g⁻¹ * x * g) * Q := by
      group
    rw [h1]
    exact testSet_subset_supportSet ζ hζ hϖ a hg
  obtain ⟨z, k, hk, hzk⟩ := rigid_supportSet hζr hϖ ha hx' _ hg'
  refine ⟨z, Q * k * Q⁻¹, ?_, ?_⟩
  · rw [mem_conjCore]
    have h1 : Q⁻¹ * (Q * k * Q⁻¹) * Q = k := by group
    rw [h1]
    exact hk
  · have hc : Matrix.GeneralLinearGroup.scalar (Fin N) z * Q =
        Q * Matrix.GeneralLinearGroup.scalar (Fin N) z :=
      Matrix.GeneralLinearGroup.scalar_commute (n := Fin N) z Q
    have h2 : g = Q * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k) * Q⁻¹ := by
      rw [← hzk]
      group
    rw [h2, ← mul_assoc Q, ← hc]
    change _ = Matrix.GeneralLinearGroup.scalar (Fin N) z * (Q * k * Q⁻¹)
    simp only [mul_assoc]

theorem conj_mem_conjTestSet (Q : GeneralLinear N F) {ζ : Matrix (Fin N) (Fin N) 𝒪[F]}
    (hζ : IsUnit ζ) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a)
    {x : GeneralLinear N F} (hx : Q⁻¹ * x * Q ∈ testSet ζ hζ hϖ a) {k : GeneralLinear N F}
    (hk : k ∈ conjCore Q ζ hϖ a) : Q⁻¹ * (k⁻¹ * x * k) * Q ∈ testSet ζ hζ hϖ a := by
  have h1 : Q⁻¹ * (k⁻¹ * x * k) * Q = (Q⁻¹ * k * Q)⁻¹ * (Q⁻¹ * x * Q) * (Q⁻¹ * k * Q) := by
    group
  rw [h1]
  exact conj_mem_testSet ζ hζ hϖ ha hx (inducingCore_le_inducingGroup ζ hϖ a hk)

end Input

section InputDef

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsTopologicalRing F] [T2Space F]
  {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E] [Fintype (E ≃ₐ[F] E)] {d : ℕ}

omit [FiniteDimensional F E] [Fintype (E ≃ₐ[F] E)] in
theorem isCompact_preimage_conjCore (b : Module.Basis (Fin d) F E) {m : ℕ}
    (Q : GeneralLinear (m * d) F) (ζ : Matrix (Fin (m * d)) (Fin (m * d)) 𝒪[F]) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) (a : ℕ) (τ : E ≃ₐ[F] E) :
    IsCompact {h : GeneralLinear m E | restrictionEmbedding b m (entrywiseAut τ m h) ∈ conjCore Q ζ hϖ a} := by
  have h1 := (isClosedEmbedding_restrictionEmbedding b (m := m)).isCompact_preimage
    (isCompact_conjCore Q ζ hϖ a)
  have hset : {h : GeneralLinear m E | restrictionEmbedding b m (entrywiseAut τ m h) ∈ conjCore Q ζ hϖ a} =
      (entrywiseAut τ m).symm '' (restrictionEmbedding b m ⁻¹'
        (conjCore Q ζ hϖ a : Set (GeneralLinear (m * d) F))) := by
    ext h
    constructor
    · intro hh
      exact ⟨entrywiseAut τ m h, hh, (entrywiseAut τ m).symm_apply_apply h⟩
    · rintro ⟨h', hh', rfl⟩
      change restrictionEmbedding b m (entrywiseAut τ m ((entrywiseAut τ m).symm h')) ∈
        conjCore Q ζ hϖ a
      rw [MulEquiv.apply_symm_apply]
      exact hh'
  rw [hset]
  exact h1.image (continuous_entrywiseAut_moduleTopology τ.symm m)

/-- **The matching input over an arbitrary basis.** The support and the compact open subgroup
are the conjugates by the change-of-basis matrix `Q` of `ζ_G Fˣ K_a(F)` and of
`O_F[ζ_G]^× K_a(F)`. -/
def conjInput (b b₀ : Module.Basis (Fin d) F E) {m : ℕ} (hmd : 0 < m * d)
    (ζG : Matrix (Fin (m * d)) (Fin (m * d)) 𝒪[F]) (hζG : IsUnit ζG) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) {e M : ℕ}
    (hζr : IsRigidResidue (ζG.map (IsLocalRing.residue 𝒪[F])) e M) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (hκu : ∀ v : Fˣ, valuation F (v : F) = 1 → κ v = 1) : AuxiliaryMatchingInput m b κ where
  S := {g | (basisChange b b₀ m)⁻¹ * g * basisChange b b₀ m ∈ testSet ζG hζG hϖ a}
  J := conjCore (basisChange b b₀ m) ζG hϖ a
  isCompact_J := isCompact_conjCore _ ζG hϖ a
  galoisMatrix := galoisMatrixHom b m
  restriction_entrywiseAut := restrictionEmbedding_entrywiseAut_galoisMatrixHom b m
  kappa_galoisMatrix τ := by
    apply hκu
    refine valuation_eq_one_of_pow_eq_one (orderOf_pos τ).ne' ?_
    rw [← map_pow, galoisMatrixHom_pow_orderOf, map_one]
  kappa_restriction h := by
    rw [determinant_restrictionEmbedding]
    change _ ∈ κ.ker
    rw [hκ]
    exact ⟨_, rfl⟩
  kappa_J k hk := hκu _ (valuation_det_of_mem_conjCore hk)
  rigid x hx g hg := by
    have : Nonempty (Fin (m * d)) := ⟨⟨0, hmd⟩⟩
    exact rigid_conjTestSet _ hζG hϖ ha hζr hx g hg
  conj_mem x hx k hk := conj_mem_conjTestSet _ hζG hϖ ha hx hk
  continuous_restriction := (isClosedEmbedding_restrictionEmbedding b).continuous
  continuous_entrywiseAut τ := continuous_entrywiseAut_moduleTopology τ m
  isCompact_preimage τ := isCompact_preimage_conjCore b _ ζG hϖ a τ

end InputDef

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsTopologicalRing F] [T2Space F] [CharZero F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsTopologicalRing E] [T2Space E]
  [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E] [Fintype (E ≃ₐ[F] E)] {d m : ℕ}
  [IsTopologicalGroup (GeneralLinear (m * d) F)] [T2Space (GeneralLinear (m * d) F)]
  [LocallyCompactSpace (GeneralLinear (m * d) F)]
  [SecondCountableTopology (GeneralLinear (m * d) F)]
  [IsTopologicalGroup (GeneralLinear m E)] [T2Space (GeneralLinear m E)]
  [LocallyCompactSpace (GeneralLinear m E)] [SecondCountableTopology (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

set_option maxHeartbeats 1000000 in
/-- **The auxiliary matching pair** for an unramified cyclic extension with an integral basis
`b₀` and an arbitrary basis `b`. -/
theorem auxiliaryMatching_core {σ₀ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ₀ d) (hm : 0 < m)
    {b₀ : Module.Basis (Fin d) F E} (hb₀ : IsIntegralBasis b₀) (b : Module.Basis (Fin d) F E)
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
    (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)
    [Fintype (IsLocalRing.ResidueField 𝒪[E])] [Fintype (IsLocalRing.ResidueField 𝒪[F])]
    (hcard : Fintype.card (IsLocalRing.ResidueField 𝒪[E]) =
      Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ d)
    (κ : Fˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (hκu : ∀ v : Fˣ, valuation F (v : F) = 1 → κ v = 1)
    {e₀ : E} (he₀ : e₀ ≠ 0) (he : σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (χ' : Fˣ →* Circle) (hχ' : IsOpen ((χ'.ker : Subgroup Fˣ) : Set Fˣ))
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure] :
    ∃ (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ),
      φ ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f} ∧ IsLocallyConstant φ ∧
      IsCompact (Hecke.CentralCharacterTest.quotientSupport
        (GeneralLinear.scalar : Fˣ →* GeneralLinear (m * d) F).range φ) ∧
      (∀ z g, φ (GeneralLinear.scalar z * g) = ((χ' z : Circle) : ℂ)⁻¹ * φ g) ∧
      f ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f} ∧ IsLocallyConstant f ∧
      IsCompact (Hecke.CentralCharacterTest.quotientSupport
        (fieldScalar (F := F) (E := E) m).range f) ∧
      (∀ c g, f (fieldScalar m c * g) =
        (((κ c : Circle) : ℂ) ^ (m * m * pairCount d) * ((χ' c : Circle) : ℂ)⁻¹) * f g) ∧
      (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧
      (∀ h, f h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h)) ∧
      AreKappaMatching b κ σ₀ e₀ μG μH φ f ∧
      ∃ γ : GeneralLinear m E, IsRegularElliptic (restrictionEmbedding b m γ) ∧
        ∃ (μT : Measure (glCentralizer γ)) (_ : μT.IsHaarMeasure)
          (_ : μT.IsMulRightInvariant) (ν : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μH μT ν ∧ orbitalIntegral γ ν f ≠ 0 := by
  classical
  have hfin : Module.finrank F E = d := hσ.2.1
  have hd : 0 < d := by
    rw [← hfin]
    exact Module.finrank_pos
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  have : Normal F E := hσ.isGalois.to_normal
  have : Nonempty (Fin (m * d)) := ⟨⟨0, hmd⟩⟩
  -- the element `ζ`
  obtain ⟨ζ, hζrE, hζrF, hord⟩ := hb₀.exists_rigid_pair hϖ hϖ' hϖϖ hm hd hcard
  set ζG := hb₀.restrictionIntegral m ζ with hζGdef
  have hirr : Irreducible (ζG.map (IsLocalRing.residue 𝒪[F])).charpoly :=
    irreducible_charpoly_of_orderOf (by simpa using hmd) (by rw [Fintype.card_fin]; exact hord)
  have hsep : (ζG.map (IsLocalRing.residue 𝒪[F])).charpoly.Separable :=
    PerfectField.separable_of_irreducible hirr
  have hζ : IsUnit ζ := isUnit_of_isRigidResidue hζrE
  have hζG : IsUnit ζG := isUnit_of_isRigidResidue hζrF
  have hκ1 : κ (-1) = 1 := hκu (-1) (by simp)
  -- the level and the additive character
  obtain ⟨a, ha, hA1⟩ := exists_level_rootsOfUnity (K := F) hmd hϖ hmd
  obtain ⟨ψ, hψ, hψO⟩ := exists_addChar_trivial_maximalIdeal (K := F)
  have hψOE := hb₀.exists_traceAddChar_ne_one hcard ψ hψO
  -- the inducing character on `GL_{md}(F)`
  obtain ⟨ΛG, l, hΛGopen, hlopen, hΛGs, hΛGk⟩ := exists_inducingCharacter ζG hϖ ha ψ hψ χ' hχ'
    (by rw [Fintype.card_fin]; exact_mod_cast hmd.ne') (by rw [Fintype.card_fin]; exact hA1)
  have hcompG : ∀ (c : Fˣ) (hc : Matrix.GeneralLinearGroup.scalar (Fin (m * d)) c ∈
      principalCongruence (n := Fin (m * d)) hϖ a),
      (χ' c)⁻¹ = betaChar hϖ a ψ hψ _
        (smul_mem_powerLattice_neg ζG ϖ ((1 : ℤ) - 2 * a)) ⟨_, hc⟩ * l (c ^ (m * d)) := by
    intro c hc
    have h2 := hΛGk _ hc
    rw [det_scalar, Fintype.card_fin] at h2
    rw [← hΛGs c]
    exact h2
  have hlH : IsOpen (((l.comp (LocalClassField.normUnits F E)).ker : Subgroup Eˣ) : Set Eˣ) :=
    hlopen.preimage continuous_normUnits
  -- the inducing character on `GL_m(E)`
  obtain ⟨ΛH, hΛHopen, hΛHs, hΛHk⟩ := exists_extensionCharacter hb₀ hϖ hϖ' hϖϖ hm hd ζ ha ψ hψ
    χ' l κ (m * m * pairCount d) hκu hlH hcompG
  set ΛGc := Circle.toUnits.comp ΛG with hΛGcdef
  set ΛHc := Circle.toUnits.comp ΛH with hΛHcdef
  have hΛGcopen : IsOpen ((ΛGc.ker : Subgroup (inducingGroup ζG hϖ a)) :
      Set (inducingGroup ζG hϖ a)) := by
    rw [hΛGcdef, toUnits_comp_ker]
    exact hΛGopen
  have hΛHcopen : IsOpen ((ΛHc.ker : Subgroup (inducingGroup ζ hϖ' a)) :
      Set (inducingGroup ζ hϖ' a)) := by
    rw [hΛHcdef, toUnits_comp_ker]
    exact hΛHopen
  have hΛGc : ∀ k (hk : k ∈ principalCongruence (n := Fin (m * d)) hϖ a),
      ((ΛGc ⟨k, principalCongruence_le_inducingGroup ζG hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζG ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ) := by
    intro k hk
    change ((ΛG ⟨k, _⟩ : Circle) : ℂ) = _
    rw [hΛGk k hk, Circle.coe_mul]
  have hΛHc : ∀ k (hk : k ∈ principalCongruence (n := Fin m) hϖ' a),
      ((ΛHc ⟨k, principalCongruence_le_inducingGroup ζ hϖ' a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ' a (traceAddChar ψ) (hb₀.traceAddChar_eq_one hϖ hϖ' hϖϖ ψ hψ) _
          (smul_mem_powerLattice_neg ζ ϖ' ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (LocalClassField.normUnits F E (Matrix.GeneralLinearGroup.det k)) : ℂ) := by
    intro k hk
    change ((ΛH ⟨k, _⟩ : Circle) : ℂ) = _
    rw [hΛHk k hk, Circle.coe_mul]
  have hscal : ∀ c : Fˣ,
      ((ΛHc ⟨_, scalar_mem_inducingGroup ζ hϖ' a (Units.map (algebraMap F E).toMonoidHom c)⟩ :
        ℂˣ) : ℂ) =
        ((ΛGc ⟨_, scalar_mem_inducingGroup _ hϖ a c⟩ : ℂˣ) : ℂ) *
          ((κ c : Circle) : ℂ) ^ (m * m * pairCount d) := by
    intro c
    change ((ΛH ⟨_, _⟩ : Circle) : ℂ) = ((ΛG ⟨_, _⟩ : Circle) : ℂ) * _
    rw [hΛHs c, hΛGs c, Circle.coe_mul, Circle.coe_pow]
  have hK : ∀ k (hk : k ∈ principalCongruence (n := Fin m) hϖ' a),
      ((ΛHc ⟨k, principalCongruence_le_inducingGroup ζ hϖ' a hk⟩ : ℂˣ) : ℂ) =
        ((ΛGc ⟨restrictionEmbedding b₀ m k, principalCongruence_le_inducingGroup _ hϖ a
          ((restrictionEmbedding_mem_principalCongruence_iff hb₀ hϖ hϖ' hϖϖ a k).2 hk)⟩ :
            ℂˣ) : ℂ) := by
    intro k hk
    rw [hΛHc k hk, hΛGc _ ((restrictionEmbedding_mem_principalCongruence_iff hb₀ hϖ hϖ' hϖϖ a
      k).2 hk), betaChar_restriction hb₀ hϖ hϖ' hϖϖ ζ a ψ hψ hk,
      ← determinant_restrictionEmbedding]
  -- the tests
  set Q := basisChange b b₀ m with hQdef
  set D := conjInput b b₀ hmd ζG hζG hϖ ha hζrF κ hκ hκu with hDdef
  set φ : GeneralLinear (m * d) F → ℂ := fun g => testFun ζG hζG hϖ a ΛGc (Q⁻¹ * g * Q)
    with hφdef
  set C : ℂ := ((μG (D.J : Set (GeneralLinear (m * d) F))).toReal : ℂ) / (D.baseSet.card : ℂ)
    with hCdef
  set w : (E ≃ₐ[F] E) → ℂ := fun τ =>
    ((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ)⁻¹ with hwdef
  set f₁ : GeneralLinear m E → ℂ := fun h => C * inductionTransferFactor b₀ κ σ₀ e₀ h *
    testFun ζG hζG hϖ a ΛGc (restrictionEmbedding b₀ m h) with hf₁def
  have hf₁b : (fun δ => C * inductionTransferFactor b κ σ₀ e₀ δ *
      φ (restrictionEmbedding b m δ)) = f₁ :=
    transferTest_basis b b₀ κ σ₀ e₀ C (testFun ζG hζG hϖ a ΛGc)
  set f := D.auxiliaryTest σ₀ e₀ μG μH φ with hfdef
  have hf : f = fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h) := by
    rw [hfdef, AuxiliaryMatchingInput.auxiliaryTest, ← hCdef, hf₁b]
    rfl
  have hcont : ∀ τ : E ≃ₐ[F] E, Continuous (entrywiseAut τ m) :=
    fun τ => continuous_entrywiseAut_moduleTopology τ m
  -- the test on `GL_{md}(F)`
  obtain ⟨hφspan, hφloc, hφcpt, hφreg⟩ := conjTest_properties hmd ζG hζG hϖ ha hζrF hirr ψ hψ
    hψO l ΛGc hΛGcopen hΛGc Q
  have hφscal : ∀ z g, φ (GeneralLinear.scalar z * g) = ((χ' z : Circle) : ℂ)⁻¹ * φ g := by
    intro z g
    rw [hφdef]
    dsimp only
    rw [conjTest_scalar_mul ζG hζG hϖ a ΛGc Q z g]
    congr 1
    change ((ΛG ⟨_, _⟩ : Circle) : ℂ) = _
    rw [hΛGs z, Circle.coe_inv]
  -- the test on `GL_m(E)`
  have hf₁span := transferTest_mem_span hb₀ hϖ hϖ' hϖϖ hσ ζ hζ hζG ha hsep κ hκu he₀ he ΛGc ΛHc
    hscal hK C hm hζrE ψ hψ hψOE l hΛHcopen hΛHc
  have hf₁loc := isLocallyConstant_transferTest hb₀ hϖ hϖ' hϖϖ hσ ζ hζ hζG ha hsep κ hκu he₀
    he ΛGc ΛHc hscal hK C hΛHcopen
  have hf₁scal : ∀ (c : Fˣ) (g : GeneralLinear m E), f₁ (fieldScalar m c * g) =
      (((κ c : Circle) : ℂ) ^ (m * m * pairCount d) * ((χ' c : Circle) : ℂ)⁻¹) * f₁ g := by
    intro c g
    rw [hf₁def]
    dsimp only
    rw [inductionTransferFactor_fieldScalar_mul κ e₀ b₀ c g, map_mul,
      restrictionEmbedding_fieldScalar, testFun_scalar_mul]
    have h1 : ((ΛGc ⟨_, scalar_mem_inducingGroup ζG hϖ a c⟩ : ℂˣ) : ℂ) =
        ((χ' c : Circle) : ℂ)⁻¹ := by
      change ((ΛG ⟨_, _⟩ : Circle) : ℂ) = _
      rw [hΛGs c, Circle.coe_inv]
    rw [h1]
    ring
  have hf₁supp : ∀ h, f₁ h ≠ 0 → ∃ c : Fˣ, ∃ k ∈ principalCongruence (n := Fin m) hϖ' a,
      h = zetaGL ζ hζ * (fieldScalar m c * k) := by
    intro h hh
    have h1 : testFun ζG hζG hϖ a ΛGc (restrictionEmbedding b₀ m h) ≠ 0 :=
      right_ne_zero_of_mul hh
    exact (restrictionEmbedding_mem_testSet_iff hb₀ hϖ hϖ' hϖϖ ζ hζ hζG a h).1
      ((testFun_ne_zero_iff ζG hζG hϖ a ΛGc _).1 h1)
  have hf₁reg : ∀ h, f₁ h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h) := by
    intro h hh
    have h1 : testFun ζG hζG hϖ a ΛGc (restrictionEmbedding b₀ m h) ≠ 0 :=
      right_ne_zero_of_mul hh
    have h2 := isRegularElliptic_of_mem_testSet ζG hζG hϖ a ha hirr
      ((testFun_ne_zero_iff ζG hζG hϖ a ΛGc _).1 h1)
    rw [restrictionEmbedding_eq_basisChange b b₀]
    exact (isRegularElliptic_conj_iff _ _).2 h2
  have hfscal : ∀ c g, f (fieldScalar m c * g) =
      (((κ c : Circle) : ℂ) ^ (m * m * pairCount d) * ((χ' c : Circle) : ℂ)⁻¹) * f g := by
    intro c g
    rw [hf]
    exact galoisSum_fieldScalar_mul w _ hf₁scal c g
  have hfloc : IsLocallyConstant f := by
    rw [hf]
    exact isLocallyConstant_galoisSum hcont w hf₁loc
  have hfspan : f ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f} := by
    rw [hf]
    exact galoisSum_mem_span hcont w hf₁span
  have hfcpt : IsCompact (Hecke.CentralCharacterTest.quotientSupport
      (fieldScalar (F := F) (E := E) m).range f) := by
    have hloc' := hfloc
    rw [hf] at hloc' ⊢
    refine isCompact_quotientSupport_galoisSum hcont w (zetaGL ζ hζ)
      (isCompact_principalCongruence (n := Fin m) hϖ' a) hf₁supp hloc'
      (fun c => ((κ c : Circle) : ℂ) ^ (m * m * pairCount d) * ((χ' c : Circle) : ℂ)⁻¹)
      (fun c => mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _))
        (inv_ne_zero (Circle.coe_ne_zero _)))
      (galoisSum_fieldScalar_mul w _ hf₁scal)
  have hfreg : ∀ h, f h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h) := by
    intro h hh
    rw [hf] at hh
    exact isRegularElliptic_of_galoisSum_ne_zero b w hf₁reg h hh
  -- the matching
  have hφS : ∀ g, φ g ≠ 0 → g ∈ D.S := fun g hg => (testFun_ne_zero_iff ζG hζG hϖ a ΛGc _).1 hg
  have hφJ : ∀ x, ∀ k ∈ D.J, φ (k⁻¹ * x * k) = φ x := by
    intro x k hk
    have hk' : Q⁻¹ * k * Q ∈ inducingCore ζG hϖ a := hk
    have h1 : Q⁻¹ * (k⁻¹ * x * k) * Q = (Q⁻¹ * k * Q)⁻¹ * (Q⁻¹ * x * Q) * (Q⁻¹ * k * Q) := by
      group
    change testFun ζG hζG hϖ a ΛGc (Q⁻¹ * (k⁻¹ * x * k) * Q) =
      testFun ζG hζG hϖ a ΛGc (Q⁻¹ * x * Q)
    rw [h1]
    exact testFun_conj ζG hζG hϖ ha ΛGc _ (inducingCore_le_inducingGroup ζG hϖ a hk')
  have hΔinv : ∀ (γ : GeneralLinear m E) (τ : E ≃ₐ[F] E) (y : GeneralLinear m E),
      inductionTransferFactor b κ σ₀ e₀ (entrywiseAut τ m (y⁻¹ * γ * y)) =
        inductionTransferFactor b κ σ₀ e₀ γ := by
    intro γ τ y
    rw [inductionTransferFactor_entrywiseAut κ e₀ b hσ he hκ1 τ,
      inductionTransferFactor_conj κ e₀ b y γ]
  have hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ f := by
    intro γ hγ
    refine D.kappaMatchAt_auxiliaryTest σ₀ e₀ γ
      (fun c hc => kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hγ hc)
      ?_ (fun τ y _ => hΔinv γ τ y) φ hφS hφJ μG μH
    rintro ⟨x, hx⟩
    have hx' : (Q⁻¹ * x * Q)⁻¹ * restrictionEmbedding b₀ m γ * (Q⁻¹ * x * Q) ∈
        testSet ζG hζG hϖ a := by
      have hxS : Q⁻¹ * (x⁻¹ * restrictionEmbedding b m γ * x) * Q ∈ testSet ζG hζG hϖ a := hx
      rw [restrictionEmbedding_eq_basisChange b b₀, ← hQdef] at hxS
      convert hxS using 1
      group
    obtain ⟨τ, h₀, hh₀⟩ := exists_galois_conj_mem_testSet hb₀ hϖ ha hm hd ζ hζ hζG hsep hirr γ
      _ hx'
    refine ⟨τ, h₀, ?_⟩
    change Q⁻¹ * restrictionEmbedding b m (entrywiseAut τ m (h₀⁻¹ * γ * h₀)) * Q ∈
      testSet ζG hζG hϖ a
    rw [restrictionEmbedding_eq_basisChange b b₀, ← hQdef]
    convert hh₀ using 1
    group
  -- nonvanishing at `ζ_H`
  set γ₀ := zetaGL ζ hζ with hγ₀def
  have hιγ₀ : restrictionEmbedding b₀ m γ₀ = zetaGL ζG hζG :=
    restrictionEmbedding_zetaGL hb₀ ζ hζ hζG
  have hζS : zetaGL ζG hζG ∈ testSet ζG hζG hϖ a :=
    (mem_testSet_iff ζG hζG hϖ a _).2
      ⟨1, 1, (principalCongruence (n := Fin (m * d)) hϖ a).one_mem, by simp⟩
  have hγ₀S : restrictionEmbedding b m γ₀ ∈ D.S := by
    change Q⁻¹ * restrictionEmbedding b m γ₀ * Q ∈ testSet ζG hζG hϖ a
    rw [restrictionEmbedding_eq_basisChange b b₀, ← hQdef, hιγ₀]
    convert hζS using 1
    group
  have hγ₀reg : IsRegularElliptic (restrictionEmbedding b m γ₀) := by
    rw [restrictionEmbedding_eq_basisChange b b₀, hιγ₀]
    exact (isRegularElliptic_conj_iff _ _).2
      (isRegularElliptic_of_mem_testSet ζG hζG hϖ a ha hirr hζS)
  have hclosed : IsClosed ((glCentralizer γ₀ : Subgroup (GeneralLinear m E)) :
      Set (GeneralLinear m E)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id γ₀
  have : LocallyCompactSpace (glCentralizer γ₀) := hclosed.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer γ₀) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace (glCentralizer γ₀) := Subtype.borelSpace _
  set μT : Measure (glCentralizer γ₀) := Measure.haar with hμTdef
  have hTcomm := glCentralizer_comm b hγ₀reg.isRegularSemisimple
  have hR : μT.IsMulRightInvariant := ⟨fun y => by
    have h : (fun x : glCentralizer γ₀ => x * y) = fun x => y * x := funext fun x => hTcomm x y
    rw [h, map_mul_left_eq_self]⟩
  have : μH.IsMulRightInvariant := isMulRightInvariant_generalLinear hm μH
  have : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
  have : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (glCentralizer γ₀) hclosed μH μT
  have hΔ0 : inductionTransferFactor b κ σ₀ e₀ γ₀ ≠ 0 := by
    rw [inductionTransferFactor_basis κ e₀ b b₀]
    obtain ⟨c, -, hc⟩ := exists_inductionTransferFactor_eq hb₀ hσ hζ.unit
      (by simpa only [IsUnit.unit_spec] using hsep) κ he₀ he
    change inductionTransferFactor b₀ κ σ₀ e₀ (integralMap hζ.unit) ≠ 0
    rw [hc]
    exact Circle.coe_ne_zero _
  have hφ0 : φ (restrictionEmbedding b m γ₀) ≠ 0 :=
    (testFun_ne_zero_iff ζG hζG hϖ a ΛGc _).2 hγ₀S
  have hbase : restrictionEmbedding b m (entrywiseAut (1 : E ≃ₐ[F] E) m
      ((1 : GeneralLinear m E)⁻¹ * γ₀ * 1)) ∈ D.S := by
    rw [entrywiseAut_one_apply, inv_one, one_mul, mul_one]
    exact hγ₀S
  have hC0 : C ≠ 0 := by
    have h1 : μG (D.J : Set (GeneralLinear (m * d) F)) ≠ 0 :=
      D.J.isOpen.measure_ne_zero μG ⟨1, D.J.one_mem⟩
    have h2 : μG (D.J : Set (GeneralLinear (m * d) F)) ≠ ⊤ := D.isCompact_J.measure_lt_top.ne
    have h3 : (D.baseSet.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.baseSet_card_pos hbase).ne'
    exact div_ne_zero (Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h1, h2⟩)) h3
  have hnv := D.orbitalIntegral_galoisSum_ne_zero γ₀ hγ₀S φ hφS hφJ
    (inductionTransferFactor b κ σ₀ e₀) (fun τ y _ => hΔinv γ₀ τ y) hΔ0 hφ0 C hC0 μH μT ν hν
  exact ⟨φ, f, hφspan, hφloc, hφcpt, hφscal, hfspan, hfloc, hfcpt, hfscal, hφreg, hfreg, hmatch,
    γ₀, hγ₀reg, μT, inferInstance, hR, ν, hν, hnv⟩

end Core

end Langlands.BaseChange.ResidueRigidity
