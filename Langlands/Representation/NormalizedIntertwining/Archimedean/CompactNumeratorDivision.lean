import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactParameterTransport

/-!
# Scalar division of archimedean compact numerators

Finite chart expansions lift entire scalar quotients to the induced spaces.
Intertwining extends by weak continuity in the fixed compact picture.
-/

noncomputable section

open Langlands.GeneralLinear Langlands.Archimedean
open scoped BigOperators TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N}
  {π : Blocks F B} {π' : Blocks F B'}

/-- Read a linear map of induced spaces in their exponent-zero models. -/
def compactPictureMap {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    (A : inducedKFinite π s →ₗ[ℂ] inducedKFinite π' s') :
    inducedKFinite π 0 →ₗ[ℂ] inducedKFinite π' 0 :=
  (changeExponents B' π' s' 0).comp (A.comp (changeExponents B π 0 s))

private theorem compactRestriction_leftInverse (π : Blocks F B) :
    ∃ L : CompactChart F B →ₗ[ℂ] inducedKFinite π 0,
      ∀ f : inducedKFinite π 0, L (compactRestriction f) = f := by
  let R : inducedKFinite π 0 →ₗ[ℂ] CompactChart F B := compactRestriction
  obtain ⟨L, hL⟩ := R.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective (π := π) 0))
  exact ⟨L, LinearMap.congr_fun hL⟩

private theorem eq_of_weakly_continuous_on_dense
    {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]
    {S : Set X} (hS : Dense S) {A C : X → V}
    (hA : ∀ ℓ : V →ₗ[ℂ] ℂ, Continuous fun t => ℓ (A t))
    (hC : ∀ ℓ : V →ₗ[ℂ] ℂ, Continuous fun t => ℓ (C t))
    (h : Set.EqOn A C S) (t : X) : A t = C t := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
  rw [map_sub, sub_eq_zero]
  exact congrFun (Continuous.ext_on hS (hA ℓ) (hC ℓ) fun _ hx => congrArg ℓ (h hx)) t

private theorem compactPictureMap_intertwines {s : Fin B.length → ℂ}
    {s' : Fin B'.length → ℂ} (A : InducedMap π s π' s') :
    (∀ k f, compactPictureMap A.1 (inducedRep π 0 k f) =
      inducedRep π' 0 k (compactPictureMap A.1 f)) ∧
    (∀ Y f, compactPictureMap A.1 (transportedLie s Y f) =
      transportedLie s' Y (compactPictureMap A.1 f)) := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  constructor
  · intro k f
    simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_inducedRep_apply, hK]
  · intro Y f
    simp only [compactPictureMap, transportedLie, LinearMap.comp_apply,
      changeExponents_trans_apply, changeExponents_self_apply, hL]

variable {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- If a weakly entire family agrees with induced intertwiners on a dense set in the
fixed compact picture, its values give a meromorphic numerator for any entire
denominator that is nonzero somewhere. -/
theorem MeromorphicFamily.exists_of_weaklyEntire
    (A : (ι → ℂ) → inducedKFinite π 0 → inducedKFinite π' 0)
    (hA : ∀ f (ℓ : inducedKFinite π' 0 →ₗ[ℂ] ℂ), Differentiable ℂ fun t => ℓ (A t f))
    (hθ : Continuous θ) (hθ' : Continuous θ')
    {S : Set (ι → ℂ)} (hS : Dense S)
    (h : ∀ t ∈ S, ∃ M : InducedMap π (θ t) π' (θ' t),
      ∀ f, compactPictureMap M.1 f = A t f)
    (d : (ι → ℂ) → ℂ) (hd : Differentiable ℂ d) (hd₀ : ∃ t, d t ≠ 0) :
    ∃ Q : MeromorphicFamily π π' θ θ', Q.den = d ∧
      ∀ t f, compactPictureMap (Q.num t).1 f = A t f := by
  have hlinAdd (t : ι → ℂ) (f g : inducedKFinite π 0) :
      A t (f + g) = A t f + A t g := by
    apply eq_of_weakly_continuous_on_dense hS (fun ℓ => (hA (f + g) ℓ).continuous)
    · intro ℓ
      simpa only [map_add] using ((hA f ℓ).continuous.fun_add (hA g ℓ).continuous)
    · intro u hu
      obtain ⟨M, hM⟩ := h u hu
      simp only [← hM, map_add]
  have hlinSmul (t : ι → ℂ) (c : ℂ) (f : inducedKFinite π 0) :
      A t (c • f) = c • A t f := by
    apply eq_of_weakly_continuous_on_dense hS (fun ℓ => (hA (c • f) ℓ).continuous)
    · intro ℓ
      simpa only [map_smul, smul_eq_mul] using ((hA f ℓ).continuous.const_mul c)
    · intro u hu
      obtain ⟨M, hM⟩ := h u hu
      simp only [← hM, map_smul]
  let L (t : ι → ℂ) : inducedKFinite π 0 →ₗ[ℂ] inducedKFinite π' 0 :=
    ⟨⟨A t, hlinAdd t⟩, hlinSmul t⟩
  have hK (t : ι → ℂ) (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π 0) :
      L t (inducedRep π 0 k f) = inducedRep π' 0 k (L t f) := by
    apply eq_of_weakly_continuous_on_dense hS
      (fun ℓ => (hA (inducedRep π 0 k f) ℓ).continuous)
      (fun ℓ => (hA f (ℓ.comp (inducedRep π' 0 k))).continuous)
    intro u hu
    obtain ⟨M, hM⟩ := h u hu
    change A u (inducedRep π 0 k f) = inducedRep π' 0 k (A u f)
    simp only [← hM, (compactPictureMap_intertwines M).1]
  have hLie (t : ι → ℂ) (Y : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F)
      (f : inducedKFinite π 0) :
      L t (transportedLie (θ t) Y f) = transportedLie (θ' t) Y (L t f) := by
    refine eq_of_weakly_continuous_on_dense hS
      (A := fun u => L u (transportedLie (θ u) Y f))
      (C := fun u => transportedLie (θ' u) Y (L u f)) ?_ ?_ ?_ t
    · intro ℓ
      simp only [transportedLie_affine (π := π) (θ _) Y f, map_add, map_sum, map_smul,
        smul_eq_mul]
      exact (hA _ ℓ).continuous.fun_add
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hθ).mul (hA _ ℓ).continuous)
    · intro ℓ
      simp only [transportedLie_affine (π := π') (θ' _) Y (L _ f), map_add, map_sum,
        map_smul, smul_eq_mul]
      exact (hA f (ℓ.comp (inducedLie π' 0 Y))).continuous.fun_add
        (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hθ').mul (hA f (ℓ.comp (transportedLie (π := π') (Pi.single i 1) Y -
            inducedLie π' 0 Y))).continuous)
    · intro u hu
      obtain ⟨M, hM⟩ := h u hu
      change A u (transportedLie (θ u) Y f) = transportedLie (θ' u) Y (A u f)
      simp only [← hM, (compactPictureMap_intertwines M).2]
  let M (t : ι → ℂ) : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite π' (θ' t) :=
    (changeExponents B' π' 0 (θ' t)).comp ((L t).comp (changeExponents B π (θ t) 0))
  have hM (t : ι → ℂ) : M t ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep π (θ t)) (inducedLie π (θ t)) (inducedRep π' (θ' t)) (inducedLie π' (θ' t)) := by
    refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩
    · intro k f
      simp only [M, LinearMap.comp_apply, changeExponents_inducedRep_apply, hK]
    · intro Y f
      have hY := congrArg (changeExponents B' π' 0 (θ' t))
        (hLie t Y (changeExponents B π (θ t) 0 f))
      simpa only [M, transportedLie, LinearMap.comp_apply, changeExponents_trans_apply,
        changeExponents_self_apply] using hY
  obtain ⟨R, hR⟩ := compactRestriction_leftInverse π
  let Q : MeromorphicFamily π π' θ θ' :=
    { den := d
      den_differentiable := hd
      den_ne_zero := hd₀
      chartNumerator := fun t => compactRestriction.comp ((L t).comp R)
      chartNumerator_differentiable := by
        intro φ k m
        exact hA (R φ)
          ((LinearMap.proj m).comp ((LinearMap.proj k).comp compactRestriction))
      num := fun t => ⟨M t, hM t⟩
      chart := by
        intro t f
        change compactRestriction (M t f) = compactRestriction (L t (R (compactRestriction f)))
        simp only [M, LinearMap.comp_apply, compactRestriction_changeExponents]
        have hR' := hR (changeExponents B π (θ t) 0 f)
        rw [compactRestriction_changeExponents] at hR'
        rw [hR'] }
  refine ⟨Q, rfl, fun t f => ?_⟩
  change compactPictureMap (M t) f = L t f
  simp only [compactPictureMap, M, LinearMap.comp_apply, changeExponents_trans_apply,
    changeExponents_self_apply]

theorem MeromorphicFamily.compactRestriction_compactNumerator
    (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ) (f : inducedKFinite π 0) :
    compactRestriction (compactPictureMap (P.num t).1 f) =
      P.chartNumerator t (compactRestriction f) := by
  simp only [compactPictureMap, LinearMap.comp_apply, compactRestriction_changeExponents, P.chart]

/-- An arbitrary linear functional of the transported numerator, on any fixed
input, is entire. The assertion follows from the finite expansion in chart evaluations. -/
theorem MeromorphicFamily.differentiable_compactNumerator
    (P : MeromorphicFamily π π' θ θ') (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep)
    (f : inducedKFinite π 0) (ℓ : inducedKFinite π' 0 →ₗ[ℂ] ℂ) :
    Differentiable ℂ fun t => ℓ (compactPictureMap (P.num t).1 f) := by
  obtain ⟨κ, _, k, m, E, _, hE⟩ := P.exists_chartNumerator_expansion hadm f
  obtain ⟨R, hR⟩ := compactRestriction_leftInverse π'
  have h (t : ι → ℂ) : compactPictureMap (P.num t).1 f =
      ∑ g, P.chartNumerator t (compactRestriction f) (k g) (m g) • R (E g) := by
    simpa only [← P.compactRestriction_compactNumerator t f, hR, map_sum, map_smul]
      using congrArg R (hE t)
  simp only [h, map_sum, map_smul, smul_eq_mul]
  exact Differentiable.fun_sum fun g _ =>
    (P.chartNumerator_differentiable _ (k g) (m g)).mul_const _

/-- Scalar entire division at every chart evaluation gives a divided
intertwining numerator, with any prescribed entire denominator. -/
theorem MeromorphicFamily.exists_dividedNumerator
    (P : MeromorphicFamily π π' θ θ') (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep)
    (hθ : Continuous θ) (hθ' : Continuous θ')
    (b d : (ι → ℂ) → ℂ) (hb : Dense {t | b t ≠ 0})
    (hd : Differentiable ℂ d) (hd₀ : ∃ t, d t ≠ 0)
    (hdiv : ∀ (f : inducedKFinite π 0) k m, ∃ q : (ι → ℂ) → ℂ, Differentiable ℂ q ∧
      ∀ t, b t * q t = P.chartNumerator t (compactRestriction f) k m) :
    ∃ Q : MeromorphicFamily π π' θ θ', Q.den = d ∧ ∀ t, b t • Q.num t = P.num t := by
  classical
  obtain ⟨R, hR⟩ := compactRestriction_leftInverse π'
  have he (f : inducedKFinite π 0) : ∃ A : (ι → ℂ) → inducedKFinite π' 0,
      (∀ ℓ : inducedKFinite π' 0 →ₗ[ℂ] ℂ, Differentiable ℂ fun t => ℓ (A t)) ∧
      (∀ t, b t • A t = compactPictureMap (P.num t).1 f) := by
    obtain ⟨κ, _, k, m, E, _, hE⟩ := P.exists_chartNumerator_expansion hadm f
    choose q hq hqP using fun g => hdiv f (k g) (m g)
    refine ⟨fun t => ∑ g, q g t • R (E g), ?_, ?_⟩
    · intro ℓ
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Differentiable.fun_sum fun g _ => (hq g).mul_const _
    · intro t
      simp only [Finset.smul_sum, smul_smul, hqP]
      symm
      simpa only [← P.compactRestriction_compactNumerator t f, hR, map_sum, map_smul]
        using congrArg R (hE t)
  choose A hA hPA using he
  have h (t : ι → ℂ) (ht : t ∈ {t | b t ≠ 0}) :
      ∃ M : InducedMap π (θ t) π' (θ' t), ∀ f, compactPictureMap M.1 f = A f t := by
    refine ⟨(b t)⁻¹ • P.num t, fun f => ?_⟩
    change changeExponents B' π' (θ' t) 0
      ((b t)⁻¹ • (P.num t).1 (changeExponents B π 0 (θ t) f)) = A f t
    rw [map_smul]
    change (b t)⁻¹ • compactPictureMap (P.num t).1 f = A f t
    rw [← hPA f t, smul_smul, inv_mul_cancel₀ ht, one_smul]
  obtain ⟨Q, hQ, hQA⟩ := MeromorphicFamily.exists_of_weaklyEntire
    (fun t f => A f t) hA hθ hθ' hb h d hd hd₀
  refine ⟨Q, hQ, fun t => Subtype.ext (LinearMap.ext fun f => ?_)⟩
  change b t • (Q.num t).1 f = (P.num t).1 f
  have hx := congrArg (changeExponents B' π' 0 (θ' t))
    ((congrArg (b t • ·) (hQA t (changeExponents B π (θ t) 0 f))).trans (hPA _ t))
  simpa only [map_smul, compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
    changeExponents_self_apply] using hx

end Langlands.NormalizedIntertwining.Archimedean
