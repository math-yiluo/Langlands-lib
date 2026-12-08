import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange

/-! # Transport of meromorphic families in the compact picture -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {C C' D D' : BlockShape N}

private theorem exists_chartExtension {π : Blocks F C} {ρ : Blocks F D}
    {s : Fin C.length → ℂ} {v : Fin D.length → ℂ}
    (A : inducedKFinite π s →ₗ[ℂ] inducedKFinite ρ v) :
    ∃ L : CompactChart F C →ₗ[ℂ] inducedKFinite ρ v,
      ∀ f, L (compactRestriction f) = A f := by
  let e := compactRestrictionEquivRange π s
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (A.comp e.symm.toLinearMap)
  refine ⟨L, fun f => ?_⟩
  have h := DFunLike.congr_fun hL (e f)
  change L (compactRestriction f) = A (e.symm (e f)) at h
  simpa only [e.symm_apply_apply] using h

/-- Composing a meromorphic family with two intertwining families whose maps on compact
restrictions are constant preserves the entire denominator. Admissibility of the middle
target blocks gives finite-dimensional ranges for fixed compact inputs. -/
theorem MeromorphicFamily.exists_comp_of_compactConstant
    {ι : Type} [Fintype ι] {π : Blocks F C} {π' : Blocks F C'}
    {ρ : Blocks F D} {ρ' : Blocks F D'}
    {θ : (ι → ℂ) → Fin C.length → ℂ} {θ' : (ι → ℂ) → Fin C'.length → ℂ}
    {ψ : (ι → ℂ) → Fin D.length → ℂ} {ψ' : (ι → ℂ) → Fin D'.length → ℂ}
    (P : MeromorphicFamily ρ ρ' ψ ψ')
    (hadm : ∀ i, IsAdmissibleGKModule (ρ' i).gkRep)
    (A : ∀ t, InducedMap π (θ t) ρ (ψ t))
    (B : ∀ t, InducedMap ρ' (ψ' t) π' (θ' t))
    (hA : ∀ t f, compactRestriction ((A t).1 f) =
      compactRestriction ((A 0).1 (changeExponents C π (θ t) (θ 0) f)))
    (hB : ∀ t g, compactRestriction ((B t).1 g) =
      compactRestriction ((B 0).1 (changeExponents D' ρ' (ψ' t) (ψ' 0) g))) :
    ∃ Q : MeromorphicFamily π π' θ θ', Q.den = P.den ∧
      ∀ t f, (Q.num t).1 f = (B t).1 ((P.num t).1 ((A t).1 f)) := by
  obtain ⟨pre, hpre⟩ := exists_chartExtension (A 0).1
  obtain ⟨post, hpost⟩ := exists_chartExtension (B 0).1
  let num (t : ι → ℂ) : InducedMap π (θ t) π' (θ' t) :=
    ⟨(B t).1.comp ((P.num t).1.comp (A t).1), by
      have hAt := HarishChandraPair.mem_coefficientIntertwiners.mp (A t).2
      have hPt := HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).2
      have hBt := HarishChandraPair.mem_coefficientIntertwiners.mp (B t).2
      apply HarishChandraPair.mem_coefficientIntertwiners.mpr
      constructor
      · intro k f
        simp only [LinearMap.comp_apply, hAt.1, hPt.1, hBt.1]
      · intro X f
        simp only [LinearMap.comp_apply, hAt.2, hPt.2, hBt.2]⟩
  refine ⟨{
    den := P.den
    den_differentiable := P.den_differentiable
    den_ne_zero := P.den_ne_zero
    chartNumerator := fun t =>
      (compactRestriction.comp post).comp ((P.chartNumerator t).comp
        (compactRestriction.comp pre))
    chartNumerator_differentiable := ?_
    num := num
    chart := ?_ }, rfl, fun _ _ => rfl⟩
  · intro φ k m
    let R : MeromorphicFamily (ι := Unit) ρ' π' (fun _ => ψ' 0) (fun _ => θ' 0) :=
      { den := fun _ => 1
        den_differentiable := differentiable_const _
        den_ne_zero := ⟨0, one_ne_zero⟩
        chartNumerator := fun _ => compactRestriction.comp post
        chartNumerator_differentiable := fun _ _ _ => differentiable_const _
        num := fun _ => B 0
        chart := fun _ g => (congrArg (fun v => compactRestriction v) (hpost g)).symm }
    exact P.differentiable_comp_chartNumerator D R hadm
      (u := fun _ => 0) (differentiable_const _) (pre φ) k m
  · intro t f
    let g := (P.num t).1 ((A t).1 f)
    change compactRestriction ((B t).1 g) =
      compactRestriction (post (P.chartNumerator t (compactRestriction (pre (compactRestriction f)))))
    rw [hB, ← hpost (changeExponents D' ρ' (ψ' t) (ψ' 0) g),
      compactRestriction_changeExponents]
    change compactRestriction (post (compactRestriction ((P.num t).1 ((A t).1 f)))) = _
    rw [P.chart, hA, ← hpre (changeExponents C π (θ t) (θ 0) f),
      compactRestriction_changeExponents]

end Langlands.NormalizedIntertwining.Archimedean
