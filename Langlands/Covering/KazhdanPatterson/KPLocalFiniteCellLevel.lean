import Langlands.Covering.KazhdanPatterson.KPLocalCellLevel
import Langlands.Covering.KazhdanPatterson.KPLocalCellFactors
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison
import Langlands.Global.FunctionFieldAbsoluteValueCompletions
import Langlands.Representation.Twist.ContinuousCharacterProof

/-!
# Cell levels of the Kazhdan–Patterson local covers at the finite places

At a finite place `v` of the number field `K`, the completion `K_v` is a complete field with an
ultrametric norm which is not trivial, so `exists_isKPCellFactorization` applies to the local cover
`E_v` of `GL_r(K_v)`. For a maximal commutative subgroup `H` of the torus preimage, an element `w`
of `E_v` with `q_v(w) l q_v(w)⁻¹` upper unitriangular for every lower unitriangular `l`, and a
continuous character `μ` of `H`, every neighbourhood of the identity contains an open subgroup `K'` of `E_v`,
each of whose elements is a product `h u l` with `h ∈ H ∩ K'`, `u ∈ Ñ_v` and
`l ∈ w⁻¹ Ñ_v w ∩ K'` (an inclusion `K' ⊆ (H ∩ K') Ñ_v (w⁻¹ Ñ_v w ∩ K')`), on whose elements of `H`
the character `μ` is trivial (`exists_isKPCellFactorization_inl`). Its indicator function gives the
small-subgroup vectors of the construction in the proof of Lemma I.3.1 of Kazhdan and Patterson
(*Metaplectic forms*, printed p. 75), here at the finite places of `S`.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Filter _root_.Topology IsDedekindDomain NumberField
open NormalizedTwoCocycle.Extension (projection)

universe u w

attribute [local instance] trivialCoefficientAction

section Norm

variable {K : Type u} [Field K] [NumberField K]

/-- The completion at a finite place has a nonzero element of norm different from `1`. -/
theorem exists_norm_ne_one_adicAbvCompletion (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hk0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0
  have hlt : NumberField.HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K a) < 1 :=
    (IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := K) v
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) a).mpr ha
  let x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion :=
    (WithAbs.toAbs (NumberField.HeightOneSpectrum.adicAbv K v) (algebraMap (𝓞 K) K a) :
      WithAbs (NumberField.HeightOneSpectrum.adicAbv K v))
  have hnorm : ‖x‖ = NumberField.HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K a) := by
    rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]
  refine ⟨x, fun h => ?_, by rw [hnorm]; exact hlt.ne⟩
  apply (NumberField.HeightOneSpectrum.adicAbv K v).ne_zero hk0
  rw [← hnorm, h, norm_zero]

end Norm

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)

variable {D} in
/-- **Cell levels at a finite place.** Every neighbourhood of the identity of the local cover at a
finite place contains an open subgroup `K'` with `K' ⊆ (H ∩ K') Ñ_v (w⁻¹ Ñ_v w ∩ K')` on whose
elements of `H` a given continuous character `μ` of `H` is trivial. -/
theorem exists_isKPCellFactorization_inl [NeZero n] (hA : ∀ a : A, a ^ n = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [TopologicalSpace (E (.inl v))]
    [IsTopologicalGroup (E (.inl v))] (hπ : IsLocalHomeomorph (q (.inl v)))
    {H : Subgroup (E (.inl v))} (hH : IsKPLocalMaximalAbelian D (.inl v) H) (w : E (.inl v))
    (hw : ∀ l ∈ lowerUnipotent r (F (.inl v)),
      q (.inl v) w * l * (q (.inl v) w)⁻¹ ∈ upperUnipotent r (F (.inl v)))
    (μ : H →* ℂˣ) (hμ : Continuous μ) {W : Set (E (.inl v))} (hW : W ∈ 𝓝 1) :
    ∃ K' : Subgroup (E (.inl v)), IsOpen (K' : Set (E (.inl v))) ∧ (K' : Set (E (.inl v))) ⊆ W ∧
      IsKPCellFactorization H (kpLocalLiftedUnipotent D hA (.inl v))
        (kpLocalConjugateUnipotent D (.inl v) hA w) K' ∧
      ∀ h : H, (h : E (.inl v)) ∈ K' → μ h = 1 := by
  have hn : ((n : ℕ) : F (.inl v)) ≠ 0 := by
    rw [← map_natCast (algebraMap K (F (.inl v))) n]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  let _ : NontriviallyNormedField (F (.inl v)) :=
    (NontriviallyNormedField.ofNormNeOne (exists_norm_ne_one_adicAbvCompletion v) :
      NontriviallyNormedField (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  have _ : CompleteSpace (F (.inl v)) :=
    (inferInstance : CompleteSpace (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  let Wc : Set ℂˣ := {z | ‖(z : ℂ) - 1‖ < 1 / 2}
  have hWc : Wc ∈ 𝓝 (1 : ℂˣ) := by
    refine IsOpen.mem_nhds ?_ (by simp [Wc])
    exact isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const))
      continuous_const
  have hpre : μ ⁻¹' Wc ∈ 𝓝 (1 : H) :=
    hμ.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).mp hpre
  obtain ⟨K', hK'o, hK'W, hfac⟩ := exists_isKPCellFactorization (n := n)
    (Global.absoluteValueCompletion_norm_add_le_max _
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v))
    hπ hn (D.localCocycle (.inl v)).ker_projection_le_center
    ((D.localCocycle (.inl v)).ker_projection_pow n hA) H
    (fun x d hx => hH.mem_of_projection_eq_pow hA d hx)
    (kpLocalUpperUnipotentLift D hA (.inl v)) (projection_kpLocalUpperUnipotentLift D hA (.inl v))
    (fun h hh u hu => conj_mem_kpLocalLiftedUnipotent D hA (.inl v) (hH.le_torus hh) hu) w hw
    (Filter.inter_mem hW hU)
  refine ⟨K', hK'o, fun x hx => (hK'W hx).1, hfac, fun h hh => ?_⟩
  apply Units.ext
  apply complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro k
  have hmem : ((h ^ k : H) : E (.inl v)) ∈ (K' : Set (E (.inl v))) := by
    rw [SubgroupClass.coe_pow]
    exact K'.pow_mem hh k
  have hk : h ^ k ∈ μ ⁻¹' Wc := hUW (hK'W hmem).2
  simp only [Set.mem_preimage, map_pow, Wc, Set.mem_ofPred_eq, Units.val_pow_eq_pow_val] at hk
  exact hk

end Langlands.KazhdanPatterson
