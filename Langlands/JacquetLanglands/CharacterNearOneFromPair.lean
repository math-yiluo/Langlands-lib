import Langlands.Algebra.DivisionReducedNormValuation
import Langlands.Algebra.LocalDivisionResidue
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof

/-! # The elliptic character near one for a Jacquet–Langlands pair -/

noncomputable section

namespace Langlands.JacquetLanglands

open _root_.Topology Filter CentralDivision CentralSimple
open scoped TensorProduct

universe u uV uW

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D]

omit [Algebra.IsCentral F D] in
private theorem divisionNorm_isModuleTopology :
    let := localDivisionNormedRing F D
    IsModuleTopology F D := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := localDivisionNormedRing F D
  let := localDivisionNormedAlgebra F D
  exact isModuleTopologyOfFiniteDimensional

variable [TopologicalSpace D] [IsModuleTopology F D]

omit [Algebra.IsCentral F D] in
private theorem divisionNorm_topology :
    (localDivisionNormedRing F D).toMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace D› :=
  (@eq_moduleTopology F _ D _ _
    (localDivisionNormedRing F D).toMetricSpace.toUniformSpace.toTopologicalSpace
    (divisionNorm_isModuleTopology F D)).trans
    (eq_moduleTopology F D).symm

/-- Matching characteristic polynomials force the division-side unit into any given
neighborhood of one as the split-side element approaches one. -/
theorem exists_nhds_corresponds_mem {n : ℕ} (hn : 0 < n)
    {U : Set Dˣ} (hU : U ∈ 𝓝 (1 : Dˣ)) :
    ∃ V ∈ 𝓝 (1 : GeneralLinear n F),
      ∀ g ∈ V, ∀ d : Dˣ, Corresponds F D g d → d ∈ U := by
  let := continuousInv₀_division F D
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Units.val_one] at hU
  obtain ⟨S, hS, hSU⟩ := Filter.mem_comap.mp hU
  have htop := divisionNorm_topology F D
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalGalois.localNormedField_ultrametric F
  let := localDivisionNormedRing F D
  rw [← htop] at hS
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  let f : GeneralLinear n F → F :=
    fun g => ((1 : Matrix (Fin n) (Fin n) F) - (g : Matrix (Fin n) (Fin n) F)).det ^
      reducedDegree F D
  have hf : Continuous f := (continuous_const.sub Units.continuous_val).matrix_det.pow _
  have hf₁ : f 1 = 0 := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp only [f, Units.val_one, sub_self, Matrix.det_zero,
      zero_pow (reducedDegree_pos F D).ne']
  refine ⟨f ⁻¹' Metric.ball 0 (ε ^ Module.finrank F D),
    (Metric.isOpen_ball.preimage hf).mem_nhds ?_, ?_⟩
  · change f 1 ∈ Metric.ball 0 _
    rw [hf₁]
    exact Metric.mem_ball_self (pow_pos hε _)
  · intro g hg d hd
    have hbound : ‖f g‖ < ε ^ Module.finrank F D := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hg
    have hnorm : Algebra.norm F (1 - (d : D)) = f g := by
      rw [regularNorm_eq_reducedNorm_pow, TensorProduct.tmul_sub,
        ← reducedCharpoly_eval, ← hd.2.2, Matrix.eval_charpoly]
      simp [f]
    apply hSU
    apply hεS
    change dist (d : D) 1 < ε
    rw [dist_comm, dist_eq_norm]
    have hpow : ‖1 - (d : D)‖ ^ Module.finrank F D = ‖f g‖ := by
      change regularAbsoluteValue F D (1 - (d : D)) ^ Module.finrank F D = _
      rw [regularAbsoluteValue_pow_finrank, hnorm]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le Module.finrank_pos.ne').mp
      (hpow.trans_lt hbound)

attribute [local instance] generalLinear_t2Space generalLinear_locallyCompactSpace
  generalLinear_totallyDisconnectedSpace

variable {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- For a Jacquet–Langlands pair in positive rank, the character on the split side has
one nonzero value at all regular elliptic points in some neighborhood of one. -/
def CharacterNearOneFromPairStatement
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (ρ : Representation ℂ Dˣ W) : Prop :=
  0 < n → IsJacquetLanglandsPair F D n π ρ →
    ∃ c : ℂ, c ≠ 0 ∧ ∃ U ∈ 𝓝 (1 : GeneralLinear n F),
      ∀ g ∈ U, IsRegularElliptic g → HasCharacterValue π hπ g c

/-- The constant is the dimension of the division-side representation times the
Jacquet–Langlands sign. -/
theorem characterNearOneFromPair
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (ρ : Representation ℂ Dˣ W) :
    CharacterNearOneFromPairStatement F D π hπ ρ := by
  intro hn hJL
  let := units_isTopologicalGroup F D
  have hD : IrreducibleDivisionUnitsFiniteDimensional.{u, uW} F D :=
    irreducibleDivisionUnitsFiniteDimensional F D
  let hρ := hJL.isAdmissible_right
  let hρirr := hJL.isIrreducible_right
  have : FiniteDimensional ℂ W := hD ρ hρ.1 hρirr
  have : Nontrivial W := by
    let := hρirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) ρ.asModule
  let b := Module.finBasis ℂ W
  let U : Set Dˣ := ⋂ i, {d | ρ d (b i) = b i}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (Hecke.orbitMap_locallyConstant ρ (hρ.1 (b i))).isOpen_fiber _
  have h1 : (1 : Dˣ) ∈ U := by simp [U]
  obtain ⟨S, hS, hSU⟩ := exists_nhds_corresponds_mem F D hn (hU.mem_nhds h1)
  refine ⟨(-1) ^ (n - 1) * (Module.finrank ℂ W : ℂ), ?_, S, hS, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  · intro g hg hgreg
    obtain ⟨d, hd⟩ := regularEllipticCorrespondence F D n hJL.finrank_eq g hgreg
    have hdU := hSU g hg d hd
    have hact : ρ d = LinearMap.id := b.ext fun i => Set.mem_iInter.mp hdU i
    obtain ⟨_, _, _, _, _, _, hchar⟩ := (isJacquetLanglandsPair_iff_trace hD).mp hJL
    have hvalue := hchar g d hd
    rwa [hact, LinearMap.trace_id] at hvalue

end Langlands.JacquetLanglands
