import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.Global.SimilitudeLocalLieHaar
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Local congruence volumes in the regular trace normalization -/

noncomputable section

open MeasureTheory Module NumberField Set
open scoped NNReal ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)
local notation "LieLocal" v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ (K v))
local notation "GroupLocal" v:max =>
  AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ (K v))

private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (K v) _
private local instance (v : V) : MeasurableSpace (LieLocal v) := borel _
private local instance (v : V) : MeasurableSpace (GroupLocal v) := borel _

/-- A positive scalar relating local group Haar volumes to additive Lie lattice
volumes at sufficiently divisible levels for every full rational order. -/
def HasLocalCongruenceVolumeFactor (v : V)
    (μ : Measure (LieLocal v)) (μG : Measure (GroupLocal v)) (c : ℝ≥0) : Prop :=
  0 < c ∧
    ∀ (Λ : Subring B), Λ.toAddSubgroup.FG → Submodule.span ℚ (Λ : Set B) = ⊤ →
      ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, N ≠ 0 → M ∣ N →
        μG ((σ.baseChange (K v)).orderCongruenceSubgroup (localCompletedOrder Λ v) N) =
          (c : ℝ≥0∞) *
            μ ((σ.baseChange (K v)).orderLieAddSubgroup (localCompletedOrder Λ v) (N : K v))

/-- At a finite place, a fixed local group Haar measure is a positive multiple
of regular-trace additive Haar on the Lie lattices corresponding to sufficiently
deep congruence subgroups. The multiplier is independent of the full order. -/
theorem exists_localCongruenceVolume_level (v : V)
    (μ : Measure (LieLocal v)) (hμ : σ.HasLocalLieTraceNormalization v μ)
    (μG : Measure (GroupLocal v)) [μG.IsHaarMeasure] :
    ∃ c : ℝ≥0, σ.HasLocalCongruenceVolumeFactor v μ μG c := by
  let F := K v
  let A := Bv v
  let : Algebra ℚ F := inferInstance
  let : Algebra F A := inferInstance
  let τ := σ.baseChange F
  let : NontriviallyNormedField F := completionNormedField v
  let : CharZero F := Algebra.charZero_of_charZero ℚ F
  let : LocallyCompactSpace F := AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : TopologicalSpace A := moduleTopology F A
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : LieRing (F ⊗[ℚ] B) := LieRing.ofAssociativeRing
  let e := (coordinateEquiv F (finBasis ℚ B)).toHomeomorph
  let : T2Space A := e.isEmbedding.t2Space
  let : LocallyCompactSpace A := e.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace τ.similitudes := σ.points_locallyCompactSpace F
  have hclosed : IsClosed (τ.similitudeLieAlgebra : Set A) :=
    τ.similitudeLieAlgebra.toSubmodule.closed_of_finiteDimensional
  let : LocallyCompactSpace τ.similitudeLieAlgebra := hclosed.locallyCompactSpace
  let : IsTopologicalAddGroup τ.similitudeLieAlgebra :=
    isTopologicalAddGroup_induced τ.similitudeLieAlgebra.subtype
  let : BorelSpace τ.similitudeLieAlgebra := ⟨rfl⟩
  let : BorelSpace τ.similitudes := ⟨rfl⟩
  let : μ.IsAddHaarMeasure := hμ.1
  obtain ⟨c, hc, hvolume⟩ :=
    τ.exists_localOrderExponentialVolume (I := Fin (finrank ℚ B)) μ μG
  refine ⟨c, hc, fun Λ hfg hspan => ?_⟩
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  let q := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (Fintype.card_fin _).symm)
  let b' := b.reindex q
  have hb' : Submodule.span ℤ (Set.range b') = Λ.toAddSubgroup.toIntSubmodule := by
    simpa only [b', Basis.range_reindex] using hb
  have hintegral (y : F) : ‖y‖ ≤ 1 ↔ y ∈ v.adicCompletionIntegers ℚ := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact Valued.toNormedField.norm_le_one_iff
  obtain ⟨δ, hδ, hδvolume⟩ := hvolume (localCompletedOrder Λ v) (b'.baseChange F)
    (fun x => by simpa only [hintegral] using mem_localCompletedOrder hb' v x)
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : Nat.Prime p := Rat.HeightOneSpectrum.prime_natGenerator v
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    apply (Ideal.apply_mem_of_equiv_iff
      (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mp
    rw [map_natCast]
    exact (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mp (dvd_refl p)
  have hnorm : ‖(p : F)‖ < 1 := norm_natCast_adicCompletion_lt_one v hpv
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hnorm
  refine ⟨p ^ k, pow_pos hp.pos _, fun N hN hdiv => ?_⟩
  have hsmall : ‖(N : F)‖ < δ := by
    obtain ⟨m, rfl⟩ := hdiv
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one F m)).trans_lt hk
  obtain ⟨_, _, hmass⟩ := hδvolume (N : F) (Nat.cast_ne_zero.mpr hN) hsmall
  exact hmass

end Langlands.Shimura.AlgebraInvolution
