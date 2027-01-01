import Langlands.Endoscopy.Classification.LocalPrincipalCutLevi
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Analysis.Local.InvolutiveHaarCharacter
import Langlands.Topology.Nonarchimedean.Subgroup
import Langlands.Group.HaarModulus

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory SimultaneousTransfer HaarModulus
open scoped NNReal ENNReal
universe g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}}

private theorem twistLevi (θ : G.X ≃ₜ* G.X) (hθ : Function.Involutive θ)
    (i : M.X →ₜ* G.X) (hi : Topology.IsEmbedding i)
    (hL : ∀ m, ∃ n, i n = θ (i m)) : ∃ τ : M.X ≃ₜ* M.X, ∀ m, i (τ m) = θ (i m) := by
  choose t ht using hL
  have ht₂ : Function.Involutive t := fun m => hi.injective (by rw [ht, ht, hθ (i m)])
  have hc : Continuous t := hi.continuous_iff.mpr (by
    rw [show i ∘ t = θ ∘ i from funext ht]
    exact θ.continuous.comp i.continuous)
  exact ⟨{ toFun := t, invFun := t, left_inv := ht₂, right_inv := ht₂
           map_mul' := fun m n => hi.injective (by simp only [map_mul, ht])
           continuous_toFun := hc, continuous_invFun := hc }, ht⟩

private theorem normalizer_char (U : Subgroup G.X) [LocallyCompactSpace U]
    [μ : MeasurableSpace U] [BorelSpace U] (x : Subgroup.normalizer (U : Set G.X)) :
    mulEquivHaarChar (normalizerConj U x) = (normalizerCharacter U x : ℝ≥0) := by
  have he : μ = borel U := BorelSpace.measurable_eq
  subst μ
  rfl

private theorem normalizer_smooth (U : Subgroup G.X) [LocallyCompactSpace U]
    [NonarchimedeanGroup U] : IsLocallyConstant (normalizerCharacter U) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro m
  refine ⟨(fun t => m⁻¹ * t) ⁻¹' ((normalizerCharacter U).ker : Set _),
    (isOpen_ker_normalizerCharacter U).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  · intro t ht
    have he : normalizerCharacter U (m⁻¹ * t) = 1 := ht
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    rw [he]

/-- A stable parabolic with Iwasawa measures gives a normalized twisted chart. -/
theorem exists_descent [SecondCountableTopology G.X] [NonarchimedeanGroup G.X]
    (θ : G.X ≃ₜ* G.X) (hθ : Function.Involutive θ)
    (i : M.X →ₜ* G.X) (hi : Topology.IsEmbedding i)
    (hL : ∀ m, ∃ n, i n = θ (i m))
    (U : Subgroup G.X) (hc : IsClosed (U : Set G.X)) (hu : ∀ x ∈ U, θ x ∈ U)
    (hn : ∀ m, i m ∈ Subgroup.normalizer (U : Set G.X))
    (hp : Topology.IsClosedEmbedding (fun x : M.X × U => i x.1 * x.2.val))
    (K : Subgroup G.X) (hk : IsCompact (K : Set G.X))
    (du : Measure U) [du.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
    (h : G.haar = (M.haar.prod (du.prod dk)).map
      (fun x : M.X × (U × K) => i x.1 * (x.2.1.val * x.2.2.val))) :
    ∃ (τ : MulAut M.X) (P : Descent G θ.toMulEquiv M τ), P.chart.i = i ∧ P.chart.U = U := by
  let := hc.locallyCompactSpace
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : TopologicalSpace.MetrizableSpace U := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  obtain ⟨τ, hτ⟩ := twistLevi (G := G) (M := M) θ hθ i hi hL
  let t : U ≃ₜ* U :=
    { toFun := fun x => ⟨θ x, hu _ x.property⟩
      invFun := fun x => ⟨θ x, hu _ x.property⟩
      left_inv := fun x => Subtype.ext (hθ x.val)
      right_inv := fun x => Subtype.ext (hθ x.val)
      map_mul' := fun x y => Subtype.ext (map_mul θ x.val y.val)
      continuous_toFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _ }
  let j : M.X → Subgroup.normalizer (U : Set G.X) := fun m => ⟨i m, hn m⟩
  let a := fun m => t.trans (normalizerConj U (j m))
  let r := fun m => NNReal.sqrt (normalizerCharacter U (j m) : ℝ≥0)
  have ht : mulEquivHaarChar t = 1 :=
    RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive t
      (fun x => Subtype.ext (hθ x.val))
  have hs : IsLocallyConstant r :=
    ((normalizer_smooth (G := G) U).comp_continuous
      (show Continuous j from i.continuous.subtype_mk _)).comp (fun y => NNReal.sqrt y.val)
  have hr : ∀ m, 0 < r m := fun m => NNReal.sqrt_pos.mpr (normalizerCharacter_pos U (j m))
  have hm : ∀ m, du.map (a m) = ((r m : ℝ≥0∞) ^ 2)⁻¹ • du := by
    intro m
    have he : mulEquivHaarChar (a m) = r m ^ 2 := by
      unfold a r
      rw [mulEquivHaarChar_trans, ht, one_mul, NNReal.sq_sqrt]
      exact normalizer_char (G := G) U (j m)
    have e := mulEquivHaarChar_smul_map du (a m)
    rw [he] at e
    rw [← ENNReal.coe_pow, ← ENNReal.coe_inv (pow_ne_zero _ (hr m).ne'), Measure.coe_nnreal_smul]
    exact (inv_smul_smul₀ (pow_ne_zero 2 (hr m).ne') (du.map (a m))).symm.trans
      (congrArg (fun ν : Measure U => (r m ^ 2)⁻¹ • ν) e)
  let P : ParabolicChart (TwistedSpace.ofAut θ.toMulEquiv) (TwistedSpace.ofAut τ.toMulEquiv) :=
    { ambient := TwistedSpace.ofAut_isTopological θ
      levi := TwistedSpace.ofAut_isTopological τ
      i := i, inj := hi.injective, j := i, left := map_mul i
      right := by
        intro y m
        change i (y * τ m) = i y * θ (i m)
        rw [map_mul, hτ]
      U := U, closed := hc
      product := hp.comp ((Homeomorph.refl M.X).prodCongr t.toHomeomorph).isClosedEmbedding
      K := K, compact := hk, du := du, dk := dk, adU := a
      restrict := by
        intro m u
        change i m * θ u.val * (i m)⁻¹ = _
        apply mul_right_cancel (b := i m)
        rw [inv_mul_cancel_right]
        exact (((TwistedSpace.ofAut θ.toMulEquiv).chart (i m)).apply_symm_apply
          ((TwistedSpace.ofAut θ.toMulEquiv).right (i m) u.val)).symm
      root := r, positive := hr, smooth := hs, modulus := hm }
  exact ⟨τ.toMulEquiv, ⟨P, fun _ => rfl, h, P.constantTest 1 continuous_const,
    fun _ _ => rfl⟩, rfl, rfl⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
