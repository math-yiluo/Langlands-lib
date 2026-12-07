import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactNumeratorDivision

/-!
# Composition through a fixed image in the compact picture

A numerator with image contained in a fixed compact subspace on a dense
set has image in that subspace at every parameter. An injective inclusion
then lets a second numerator act on this image.
-/

noncomputable section

open Langlands.GeneralLinear Langlands.Archimedean
open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {ι : Type}
  {B BJ BW BV : BlockShape N} {π : Blocks F B} {πJ : Blocks F BJ}
  {πW : Blocks F BW} {πV : Blocks F BV}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θJ : (ι → ℂ) → Fin BJ.length → ℂ}
  {θW : (ι → ℂ) → Fin BW.length → ℂ} {θV : (ι → ℂ) → Fin BV.length → ℂ}

theorem compactPictureMap_eq_of_fixedChart
    (E : ∀ t, InducedMap πJ (θJ t) πW (θW t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F BW)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) (s t : ι → ℂ) :
    compactPictureMap (E t).1 = compactPictureMap (E s).1 := by
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (π := πW) 0
  simp only [compactPictureMap, LinearMap.comp_apply, compactRestriction_changeExponents, he]

theorem compactPictureMap_injective {s : Fin BJ.length → ℂ} {t : Fin BW.length → ℂ}
    {E : inducedKFinite πJ s →ₗ[ℂ] inducedKFinite πW t} (hE : Function.Injective E) :
    Function.Injective (compactPictureMap E) := by
  intro f g h
  have h' := congrArg (changeExponents BW πW 0 t) h
  simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
    changeExponents_self_apply] at h'
  simpa only [changeExponents_trans_apply, changeExponents_self_apply] using
    congrArg (changeExponents BJ πJ s 0) (hE h')

private theorem compactPictureMap_mem_range {s : Fin BJ.length → ℂ} {t : Fin BW.length → ℂ}
    (E : inducedKFinite πJ s →ₗ[ℂ] inducedKFinite πW t) (v : inducedKFinite πW 0) :
    v ∈ LinearMap.range (compactPictureMap E) ↔
      changeExponents BW πW 0 t v ∈ LinearMap.range E := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨changeExponents BJ πJ 0 s f, by
      simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
        changeExponents_self_apply]⟩
  · rintro ⟨f, hf⟩
    refine ⟨changeExponents BJ πJ s 0 f, ?_⟩
    simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
      changeExponents_self_apply, hf]

/-- Weak entireness of the numerator extends range containment from a dense
set when the range is fixed in the compact picture. -/
theorem MeromorphicFamily.range_le_of_dense
    [Fintype ι]
    (P : MeromorphicFamily π πW θ θW) (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (E : ∀ t, InducedMap πJ (θJ t) πW (θW t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F BW)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    {S : Set (ι → ℂ)} (hS : Dense S)
    (hrange : ∀ t ∈ S, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1) :
    ∀ t, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1 := by
  let V := LinearMap.range (compactPictureMap (E 0).1)
  have hmem (t : ι → ℂ) (f : inducedKFinite π 0) (ht : t ∈ S) :
      compactPictureMap (P.num t).1 f ∈ V := by
    change _ ∈ LinearMap.range (compactPictureMap (E 0).1)
    rw [← compactPictureMap_eq_of_fixedChart E e he 0 t, compactPictureMap_mem_range]
    apply hrange t ht
    exact ⟨changeExponents B π 0 (θ t) f, by
      simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
        changeExponents_self_apply]⟩
  have hzero (t : ι → ℂ) (f : inducedKFinite π 0) :
      V.mkQ (compactPictureMap (P.num t).1 f) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
    exact congrFun (Continuous.ext_on hS
      (P.differentiable_compactNumerator hadmW f (ℓ.comp V.mkQ)).continuous
      continuous_const fun u hu => by
        change ℓ (V.mkQ (compactPictureMap (P.num u).1 f)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr (hmem u f hu),
          map_zero]) t
  intro t x hx
  obtain ⟨f, rfl⟩ := hx
  have hf := (Submodule.Quotient.mk_eq_zero V).mp
    (hzero t (changeExponents B π (θ t) 0 f))
  change _ ∈ LinearMap.range (compactPictureMap (E 0).1) at hf
  rw [← compactPictureMap_eq_of_fixedChart E e he 0 t, compactPictureMap_mem_range] at hf
  simpa only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
    changeExponents_self_apply] using hf

/-- Lift a linear map by applying a compact-picture left inverse at exponent
zero and transporting the output to the exponent of the included induction. -/
def compactImageLift {s : Fin B.length → ℂ} {sW : Fin BW.length → ℂ} (sJ : Fin BJ.length → ℂ)
    (R : inducedKFinite πW 0 →ₗ[ℂ] inducedKFinite πJ 0)
    (A : inducedKFinite π s →ₗ[ℂ] inducedKFinite πW sW) :
    inducedKFinite π s →ₗ[ℂ] inducedKFinite πJ sJ :=
  (changeExponents BJ πJ 0 sJ).comp (R.comp ((changeExponents BW πW sW 0).comp A))

/-- Compose through an injective inclusion with fixed compact chart. At a
common regular point, the product denominator is again nonzero. The numerator
is the pointwise composition with the lift to the included induction. -/
theorem MeromorphicFamily.exists_compThroughImage
    [Fintype ι]
    (P : MeromorphicFamily π πW θ θW) (Q : MeromorphicFamily πJ πV θJ θV)
    (E : ∀ t, InducedMap πJ (θJ t) πW (θW t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F BW)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hinj : ∀ t, Function.Injective (E t).1)
    (hrange : ∀ t, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1)
    (hθ : Continuous θ) (hθV : Continuous θV)
    (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (hadmV : ∀ i, IsAdmissibleGKModule (πV i).gkRep)
    (s : ι → ℂ) (hPs : P.den s ≠ 0) (hQs : Q.den s ≠ 0) :
    ∃ U : MeromorphicFamily π πV θ θV, U.den = (fun t => P.den t * Q.den t) ∧
      ∃ L : ∀ t, InducedMap π (θ t) πJ (θJ t), ∀ t f,
        (E t).1 ((L t).1 f) = (P.num t).1 f ∧
        (U.num t).1 f = (Q.num t).1 ((L t).1 f) := by
  classical
  let e₀ := compactPictureMap (E s).1
  obtain ⟨R, hR⟩ := e₀.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactPictureMap_injective (hinj s)))
  let P₀ (t : ι → ℂ) := compactPictureMap (P.num t).1
  let Q₀ (t : ι → ℂ) := compactPictureMap (Q.num t).1
  have hA (t : ι → ℂ) (f : inducedKFinite π 0) :
      compactPictureMap (E t).1 (R (P₀ t f)) = P₀ t f := by
    have hf : P₀ t f ∈ LinearMap.range (compactPictureMap (E t).1) := by
      rw [compactPictureMap_mem_range]
      apply hrange t
      refine ⟨changeExponents B π 0 (θ t) f, ?_⟩
      simp only [P₀, compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
        changeExponents_self_apply]
    rw [compactPictureMap_eq_of_fixedChart E e he s t] at hf ⊢
    obtain ⟨v, hv⟩ := hf
    have hRe : R (e₀ v) = v := LinearMap.congr_fun hR v
    change e₀ (R (P₀ t f)) = P₀ t f
    rw [← hv]
    exact congrArg e₀ hRe
  let L₀ (t : ι → ℂ) : inducedKFinite π (θ t) →ₗ[ℂ] inducedKFinite πJ (θJ t) :=
    compactImageLift (θJ t) R (P.num t).1
  have hL₀ (t : ι → ℂ) (f : inducedKFinite π (θ t)) :
      (E t).1 (L₀ t f) = (P.num t).1 f := by
    have h := congrArg (changeExponents BW πW 0 (θW t))
      (hA t (changeExponents B π (θ t) 0 f))
    simpa only [L₀, compactImageLift, P₀, compactPictureMap, LinearMap.comp_apply,
      changeExponents_trans_apply, changeExponents_self_apply] using h
  let L (t : ι → ℂ) : InducedMap π (θ t) πJ (θJ t) := ⟨L₀ t, by
    obtain ⟨hEK, hEL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp (E t).2
    obtain ⟨hPK, hPL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).2
    refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩
    · intro k f
      apply hinj t
      simp only [hEK, hL₀, hPK]
    · intro Y f
      apply hinj t
      simp only [hEL, hL₀, hPL]⟩
  let A (t : ι → ℂ) (f : inducedKFinite π 0) := Q₀ t (R (P₀ t f))
  have hEntire (f : inducedKFinite π 0) (ℓ : inducedKFinite πV 0 →ₗ[ℂ] ℂ) :
      Differentiable ℂ (fun t => ℓ (A t f)) := by
    obtain ⟨κ, _, k, m, D, _, hD⟩ := P.exists_chartNumerator_expansion hadmW f
    let c : inducedKFinite πW 0 →ₗ[ℂ] CompactChart F BW := compactRestriction
    obtain ⟨T, hT⟩ := c.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (compactRestriction_injective (π := πW) 0))
    have hTc (v : inducedKFinite πW 0) : T (compactRestriction v) = v :=
      LinearMap.congr_fun hT v
    have h (t : ι → ℂ) :
        P₀ t f = ∑ g, P.chartNumerator t (compactRestriction f) (k g) (m g) • T (D g) := by
      simpa only [P₀, ← P.compactRestriction_compactNumerator t f, hTc, map_sum, map_smul]
        using congrArg T (hD t)
    simp only [A, h, map_sum, map_smul, smul_eq_mul]
    exact Differentiable.fun_sum fun g _ =>
      (P.chartNumerator_differentiable _ (k g) (m g)).mul
        (Q.differentiable_compactNumerator hadmV (R (T (D g))) ℓ)
  let M (t : ι → ℂ) : InducedMap π (θ t) πV (θV t) :=
    ⟨(Q.num t).1.comp (L t).1, by
      obtain ⟨hQK, hQL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp (Q.num t).2
      obtain ⟨hLK, hLL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp (L t).2
      refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩
      · intro k f
        simp only [LinearMap.comp_apply, hLK, hQK]
      · intro Y f
        simp only [LinearMap.comp_apply, hLL, hQL]⟩
  have hM (t : ι → ℂ) (f : inducedKFinite π 0) :
      compactPictureMap (M t).1 f = A t f := by
    simp only [M, L, L₀, compactImageLift, A, P₀, Q₀, compactPictureMap, LinearMap.comp_apply]
  obtain ⟨U, hU, hnum⟩ := MeromorphicFamily.exists_of_weaklyEntire A hEntire hθ hθV
    (S := Set.univ) dense_univ (fun t _ => ⟨M t, hM t⟩) (fun t => P.den t * Q.den t)
    (P.den_differentiable.mul Q.den_differentiable) ⟨s, mul_ne_zero hPs hQs⟩
  refine ⟨U, hU, L, fun t f => ⟨hL₀ t f, ?_⟩⟩
  have h := congrArg (changeExponents BV πV 0 (θV t))
    ((hnum t (changeExponents B π (θ t) 0 f)).trans
      (hM t (changeExponents B π (θ t) 0 f)).symm)
  simpa only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
    changeExponents_self_apply, M] using h

end Langlands.NormalizedIntertwining.Archimedean
