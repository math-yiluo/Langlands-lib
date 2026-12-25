import Langlands.Endoscopy.Tempered.FullLocalizationStatement
import Langlands.Endoscopy.Tempered.SimultaneousTraceProof
import Langlands.Endoscopy.Tempered.TableTraceProof
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.PseudoCoefficient

/-! # The averaged full-group test in a simultaneous comparison -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory Langlands.Endoscopy.Classification BaseChange

universe u v w i g r o a x c G V f h

namespace FullLocalization

private theorem inner_trace {Y : Type g} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsHaarMeasure]
    (σ : Y ≃ₜ* Y) (ε : Y) (hε : ∀ y, y * ε = ε * σ y) (hσ : MeasurePreserving σ μ μ)
    {Z : Type r} [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ Y Z)
    (ha : IsAdmissible ρ) (T : ρ.IntertwiningMap ρ) (f : SchwartzBruhat Y) :
    twistedDistribution μ ρ ha T.toLinearMap (outerAverage σ f) =
      twistedDistribution μ ρ ha T.toLinearMap f := by
  obtain ⟨hs, ht⟩ := twistedDistributionEquiv Y Y σ μ Z ρ ha
  have he : twistedDistribution μ (ρ.comp σ.toMonoidHom) hs T.toLinearMap =
      twistedDistribution μ ρ ha T.toLinearMap := by
    refine twistedDistribution_eq_of_equivariant μ _ hs _ ha _ _
      (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom ε)) ?_ ?_
    · intro y z
      change ρ ε (ρ (σ y) z) = ρ y (ρ ε z)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hε]
    · exact fun z => (Representation.IntertwiningMap.isIntertwining ρ ρ T ε z).symm
  have h := ht T.toLinearMap f
  simp only [hσ.map_eq, he] at h
  rw [outerAverage, map_smul, map_add, ← h, smul_eq_mul]
  ring

private theorem transport {Y : Type g} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsHaarMeasure]
    {Z : Type r} [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ Y Z)
    (ha : IsAdmissible ρ) {F : Type f} {S : Space.{G,f} F} (M : Model.{G,V,f} S)
    (e : S.G ≃ₜ* Y) (he : Measure.map e S.μ = μ) (j : Z →ₗ[ℂ] M.V)
    (hj : ∀ y z, M.π y (j z) = j (ρ (e y) z))
    (hint : ∀ t z (ℓ : M.V →ₗ[ℂ] ℂ), ℓ (M.action t z) = ∫ y, S.eval t y * ℓ (M.π y z) ∂S.μ)
    (f : SchwartzBruhat Y) (t : F) (ht : S.eval t = f ∘ e) (z : Z) :
    M.action t (j z) = j ((Character.finiteRankIntegratedAction μ ρ ha f).val z) := by
  have hp : MeasurePreserving e S.μ μ := ⟨e.continuous.measurable, he⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero, hint, ht]
  change _ = (ℓ ∘ₗ j) (Hecke.integratedAction μ ρ ha.1 f z)
  rw [Hecke.integratedAction_dual, ← hp.integral_comp e.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    congrArg (fun a => f (e y) * ℓ a) (hj y z))

private theorem resolved_trace {Y : Type g} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsHaarMeasure]
    {J : Type o} [Fintype J] {Z : J → Type r} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]
    (ρ : ∀ j, Representation ℂ Y (Z j)) (ha : ∀ j, IsAdmissible (ρ j))
    (T : ∀ j, (ρ j).IntertwiningMap (ρ j)) (w : ℂ)
    {F : Type f} {S : Space.{G,f} F} (M : Model.{G,V,f} S)
    (e : S.G ≃ₜ* Y) (he : Measure.map e S.μ = μ)
    (σ : Y ≃ₜ* Y) (ε : Y) (hε : ∀ y, y * ε = ε * σ y) (hσ : MeasurePreserving σ μ μ)
    (inc : ∀ j, Z j →ₗ[ℂ] M.V) (proj : ∀ j, M.V →ₗ[ℂ] Z j)
    (hr : ∑ j, inc j ∘ₗ proj j = LinearMap.id)
    (hd : ∀ j y, proj j (M.R (inc j y)) = w • T j y)
    (hi : ∀ j y z, M.π y (inc j z) = inc j (ρ j (e y) z))
    (hint : ∀ t z (ℓ : M.V →ₗ[ℂ] ℂ), ℓ (M.action t z) = ∫ y, S.eval t y * ℓ (M.π y z) ∂S.μ)
    (f : SchwartzBruhat Y) (t : F) (ht : S.eval t = outerAverage σ f ∘ e) :
    (M.block t).matrix.trace =
      w * ∑ j, twistedDistribution μ (ρ j) (ha j) (T j).toLinearMap f := by
  let A (j : J) (_ : Unit) :=
    Character.finiteRankIntegratedAction μ (ρ j) (ha j) (outerAverage σ f)
  let B : OccurrenceAction.{0,o,r,V} (Z := Z) (fun j => (T j).toLinearMap)
      (fun _ => w) A (fun _ => (M.block t).matrix.trace) :=
    { V := M.V
      inc := inc
      proj := proj
      resolve := hr
      R := M.R
      diagonal := hd
      action := fun _ => M.action t
      acts := fun j _ => transport μ (ρ j) (ha j) M e he (inc j) (hi j) hint (outerAverage σ f) t ht
      trace := fun _ => (M.hasFiniteTrace t).1 }
  refine (B.trace_eq ()).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (w * ·)
    (inner_trace μ σ ε hε hσ (ρ j) (ha j) (T j) f)

variable (P : TablePlace.{u,v,w,i,g,r,o,a}) {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    (D : Place.{x,c,G,V,f,h} N F) (k : X) (e : D.space.G ≃ₜ* (P.B.group P.x).X)
    (σ : (P.B.group P.x).X ≃ₜ* (P.B.group P.x).X)

set_option maxHeartbeats 900000 in
private theorem operator_value (hs : P.FullSourceAt D k e σ)
    (f : P.B.S.Test (P.B.P P.x).group) (t : F) (ht : D.space.eval t = outerAverage σ f ∘ e) :
    (D.pair k).op t = P.R.value P.p P.z f := by
  obtain ⟨he, ⟨ε, hε⟩, hσ, _, inc, proj, hr, hd, hi, hint⟩ := hs
  let d := (P.B.packet P.p.residual).toSupport
  exact resolved_trace (Z := P.occurrenceSpace) (P.B.group P.x).haar
    (fun j => P.R.ind P.p (d j)) (fun j => P.R.adm P.p (d j))
    (fun j => P.R.selfMap P.p P.z (d j)) (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹
    (TablePlace.localModel D k) e he σ ε hε hσ inc proj hr hd hi hint f t ht

end FullLocalization

theorem fullLocalization : FullLocalizationStatement.{u,v,w,i,g,r,o,a,x,c,G,V,f,h} := by
  intro P X N F D k e σ hs f hf
  obtain ⟨t, ht⟩ := hs.2.2.2.1 f hf
  refine ⟨t, ht, FullLocalization.operator_value P D k e σ hs f t ht, ?_⟩
  rintro ⟨δ, A, hp, hv, hc, hi, hm⟩ p hmatch
  let u := pairRestriction P.positiveGroup P.negativeGroup δ (P.productTest p)
  obtain ⟨q, hq⟩ := hp u
  refine ⟨q, ?_, ?_⟩
  · intro γ
    have hσ : Measure.map σ.symm (P.B.group P.x).haar = (P.B.group P.x).haar :=
      (MeasurePreserving.symm σ.toHomeomorph.toMeasurableEquiv hs.2.2.1).map_eq
    change ((D.target k).transfer γ).raw (D.space.eval t) =
      ((D.target k).stable γ).raw ((D.target k).target.eval q)
    rw [ht, hq, (hc γ).some.raw_comp hs.1 (outerAverage σ f),
      (A γ).raw_average σ hσ (hi γ).some, hm f hf p hmatch γ]
    rfl
  · rw [Transfer.value, hq, hv]
    exact (congrArg P.productForm (pairExtension_restriction _ _ δ _
      (P.productTest_support p))).trans (P.productForm_test p)

end Langlands.Endoscopy.Tempered
