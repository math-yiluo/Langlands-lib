import Langlands.BaseChange.Unitary.UnramifiedSimpleRegularization
import Langlands.BaseChange.Unitary.UnramifiedBorelModelFacts

/-! # Simple operators for all representatives of a reflection -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData LaurentRows
attribute [local instance] subgroupMeasurableSpace

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]

namespace SimpleStep

variable {i : Fin R.count} {s : B.WeylRepresentative} (H : SimpleStep M D i s)

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem radical_mem (n : B.WeylRepresentative) (x : G) :
    x ∈ B.intertwiningRadical n ↔ x ∈ B.borel.U ∧ (n.element : G)⁻¹ * x * n.element ∈ B.opposite := by
  change x ∈ B.borel.U ∧ (MulAut.conj (n.element : G)⁻¹) x ∈ B.opposite ↔ _
  rw [MulAut.conj_apply, inv_inv]

include H in
theorem radical_eq (n : B.WeylRepresentative) (h : n.classOf = s.classOf) :
    B.intertwiningRadical s = B.intertwiningRadical n := by
  obtain ⟨hop, -⟩ := H.moduli.2
  ext x
  rw [radical_mem, radical_mem]
  rw [Subgroup.mem_normalizer_iff.mp (hop (D.ratio_mem h))]
  group

private theorem transport {U V : Subgroup G} (hU : IsClosed (U : Set G))
    (hV : IsClosed (V : Set G)) (he : U = V) {F F' : G → ℂ} (h : ∀ x, F x = F' x)
    {a b : ℂ} (hi : Integrable (fun x : U => F x) (levelHaarOn B.level U hU) ∧
      a = b * ∫ x : U, F x ∂(levelHaarOn B.level U hU)) :
    Integrable (fun x : V => F' x) (levelHaarOn B.level V hV) ∧
      a = b * ∫ x : V, F' x ∂(levelHaarOn B.level V hV) := by
  subst V
  rw [← funext h]; exact hi

open Langlands.ClosedSemidirect

theorem integral_rep (n : B.WeylRepresentative) (h : n.classOf = s.classOf)
    (χ : B.UnramifiedCharacter) (hz : ‖R.z χ i‖ < 1) (f : B.principalSeries χ) :
    Integrable (raw n χ f) (radicalHaar n) ∧ H.regular χ f =
      R.factorDen i (R.z χ i) * ∫ x, raw n χ f x ∂(radicalHaar n) := by
  refine transport (B := B) (B.isClosed_intertwiningRadical s) (B.isClosed_intertwiningRadical n)
    (H.radical_eq n h) (F := fun x => B.eval χ f ((s.element : G)⁻¹ * x))
    (F' := fun x => B.eval χ f ((n.element : G)⁻¹ * x)) ?_ (H.integral χ hz f)
  intro x
  let m : B.borel.M := ⟨_, D.ratio_mem h⟩
  have hm : (m : G) ∈ B.level.subgroup := B.level.subgroup.mul_mem
    (B.level.subgroup.inv_mem n.mem_level) s.mem_level
  have he : (n.element : G)⁻¹ * x = (B.borel.sectionM m : G) * ((s.element : G)⁻¹ * x) := by
    rw [Triple.sectionM_val]; dsimp [m]; group
  have ht := sphericalCharacter_eq_one χ hm
  rw [he, eval_left, Triple.projection_sectionM,
    ← Units.val_mul, ← MonoidHom.mul_apply, show (B.borel.halfModulus * χ.toMonoidHom) m = 1 from ht,
    Units.val_one, one_mul]

/-- The simple operator has uniform Laurent rows, the spherical numerator,
and the cleared integral formula for every representative. -/
theorem polynomial (hinv : R.inversions (R.reflection i) = {i}) :
    IsPolynomialIntertwiningFamily R (R.reflection i) H.operator := by
  refine ⟨?_, ?_, ?_⟩
  · intro J κ
    obtain ⟨m, a, t, x, hr⟩ := (H.flat.translate H.fac H.iwasawa κ).row H.fac H.iwasawa J
    refine ⟨m, a, t, x, fun χ ψ h f hf => ?_⟩
    rw [eval_operator]
    exact hr χ f (invariant_of_fixed hf)
  · intro χ ψ h f hf κ
    have he : (B.principalSeries χ).representation κ f = f := hf.1 κ
    rw [eval_operator, he, H.standard χ f hf, RootData.cNum, hinv, Finset.prod_singleton]
  · intro n hn U du χ ψ h f hz g
    have hi : ‖R.z χ i‖ < 1 := hz i (by simp [hinv])
    have he := H.integral_rep n (hn.trans H.rep.symm) χ hi ((B.principalSeries χ).representation g f)
    refine ⟨he.1, ?_⟩
    dsimp only
    rw [eval_operator, RootData.cDen, hinv, Finset.prod_singleton]
    exact he.2

end SimpleStep

end Langlands.BaseChange.Unitary.PrincipalSeries
