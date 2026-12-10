import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.LanglandsClassification
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicClosedChamberConjugation

/-!
# Transport of Langlands data by compact conjugation

Compact conjugation identifies the zero Levi subgroups, transports
temperedness using pushforward Haar measure, and preserves the parameter
inequalities under the dual action on the split subspace.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory

open private ambientAdjoint positiveRoots_conjugate_iff from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

universe u v w

section Transport

variable {A B : Type v} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

private def subgroupEquiv (e : A ≃ₜ* B) (S : Subgroup A) (T : Subgroup B)
    (h : ∀ a, e a ∈ T ↔ a ∈ S) : S ≃ₜ* T where
  toFun a := ⟨e a, (h a).mpr a.property⟩
  invFun b := ⟨e.symm b, (h (e.symm b)).mp (by simpa only [e.apply_symm_apply] using b.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv b := Subtype.ext (e.apply_symm_apply b)
  map_mul' a b := Subtype.ext (map_mul e (a : A) (b : A))
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem characterSquares_equiv (e : A ≃ₜ* B) (a : A) :
    (∀ χ : B →* ℝˣ, Continuous χ → χ (e a) ^ 2 = 1) ↔
      ∀ χ : A →* ℝˣ, Continuous χ → χ a ^ 2 = 1 := by
  refine ⟨fun h χ hχ => ?_, fun h χ hχ => ?_⟩
  · have hComp := h (χ.comp e.symm.toMonoidHom) (hχ.comp e.symm.continuous)
    change χ (e.symm (e a)) ^ 2 = 1 at hComp
    simpa only [e.symm_apply_apply] using hComp
  · exact h (χ.comp e.toMonoidHom) (hχ.comp e.continuous)

private abbrev transportHilbert (e : A ≃ₜ* B) (σ : HilbertRepresentation.{v, w} A) :
    HilbertRepresentation.{v, w} B where
  Space := σ.Space
  action := σ.action.comp e.symm.toMonoidHom
  continuous_action := σ.continuous_action.comp
    ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)

private theorem transportHilbert_irreducible (e : A ≃ₜ* B) (σ : HilbertRepresentation.{v, w} A)
    (hσ : σ.IsIrreducible) : (transportHilbert e σ).IsIrreducible := by
  refine ⟨hσ.1, fun W hClosed hStable => hσ.2 W hClosed fun g x hx => ?_⟩
  have hg := hStable (e g) x hx
  change σ.action (e.symm (e g)) x ∈ W at hg
  simpa only [e.symm_apply_apply] using hg

end Transport

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

private def continuousConjugation (g : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := IsTopologicalGroup.continuous_conj g
  continuous_invFun := by
    change Continuous (fun x : G => g⁻¹ * x * g)
    simpa only [inv_inv] using IsTopologicalGroup.continuous_conj g⁻¹

private theorem levi_mem_compactConjugate_iff (P : ParabolicPair R) (k : R.maximalCompact)
    (g : G) : continuousConjugation (k : G) g ∈ (P.compactConjugate k).leviSubgroup ↔
      g ∈ P.leviSubgroup := by
  have hAd (X : 𝔸) : R.ad (continuousConjugation (k : G) g) (R.ad (k : G) X) =
      R.ad (k : G) (R.ad g X) := by
    change R.ad ((k : G) * g * (k : G)⁻¹) (R.ad (k : G) X) = _
    simp only [← R.ad_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [mem_leviSubgroup, mem_leviSubgroup]
  refine ⟨fun h X hX => (ambientAdjoint R (k : G)).injective ?_, ?_⟩
  · exact (hAd X).symm.trans (h _ (Submodule.mem_map_of_mem hX))
  · rintro h _ ⟨X, hX, rfl⟩
    rw [hAd, h X hX]

private theorem zeroLevi_mem_compactConjugate_iff (P : ParabolicPair R) (k : R.maximalCompact)
    (g : G) : continuousConjugation (k : G) g ∈ (P.compactConjugate k).zeroLeviSubgroup ↔
      g ∈ P.zeroLeviSubgroup := by
  let c := continuousConjugation (k : G)
  let e := subgroupEquiv c P.leviSubgroup (P.compactConjugate k).leviSubgroup
    (P.levi_mem_compactConjugate_iff k)
  refine ⟨?_, ?_⟩
  · rintro ⟨hg, hχ⟩
    let m : P.leviSubgroup := ⟨g, (P.levi_mem_compactConjugate_iff k g).mp hg⟩
    exact ⟨m.property, (characterSquares_equiv e m).mp hχ⟩
  · rintro ⟨hg, hχ⟩
    let m : P.leviSubgroup := ⟨g, hg⟩
    exact ⟨(e m).property, (characterSquares_equiv e m).mpr hχ⟩

private theorem transportHilbert_tempered (P : ParabolicPair R) (k : R.maximalCompact)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) :
    IsIrreducibleTemperedInducingRepresentation (P.compactConjugate k)
      (transportHilbert (subgroupEquiv (continuousConjugation (k : G)) P.zeroLeviSubgroup
        (P.compactConjugate k).zeroLeviSubgroup (P.zeroLevi_mem_compactConjugate_iff k)) σ) := by
  let Q := P.compactConjugate k
  let e := subgroupEquiv (continuousConjugation (k : G)) P.zeroLeviSubgroup Q.zeroLeviSubgroup
    (P.zeroLevi_mem_compactConjugate_iff k)
  let τ := transportHilbert e σ
  refine ⟨transportHilbert_irreducible e σ hσ.1, ?_⟩
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace Q.zeroLevi.zeroGroup := borel _
  let : BorelSpace Q.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨μ, hHaar, hTempered⟩ := hσ.2
  have hZero (g : P.zeroLeviSubgroup) : e g ∈ Q.zeroLevi.zeroGroup ↔ g ∈ P.zeroLevi.zeroGroup :=
    characterSquares_equiv e g
  let e₀ := subgroupEquiv e P.zeroLevi.zeroGroup Q.zeroLevi.zeroGroup hZero
  have hK (g : P.zeroLeviSubgroup) : e g ∈ Q.zeroLevi.maximalCompact ↔ g ∈ P.zeroLevi.maximalCompact := by
    rw [Q.zeroLevi_maximalCompact, P.zeroLevi_maximalCompact]
    change (k : G) * (g : G) * (k : G)⁻¹ ∈ R.maximalCompact ↔ (g : G) ∈ R.maximalCompact
    exact ⟨fun h => by
      have h' := R.maximalCompact.mul_mem (R.maximalCompact.inv_mem k.property)
        (R.maximalCompact.mul_mem h k.property)
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h',
      fun h => R.maximalCompact.mul_mem (R.maximalCompact.mul_mem k.property h)
        (R.maximalCompact.inv_mem k.property)⟩
  let eK := subgroupEquiv e P.zeroLevi.maximalCompact Q.zeroLevi.maximalCompact hK
  have hFinite (x : σ.Space) (hx : x ∈ kFiniteVectors (linearRepresentation τ.action)
      Q.zeroLevi.maximalCompact) :
      x ∈ kFiniteVectors (linearRepresentation σ.action) P.zeroLevi.maximalCompact := by
    rw [mem_kFiniteVectors_iff] at hx ⊢
    have hRange : Set.range (fun j : Q.zeroLevi.maximalCompact => τ.action j x) =
        Set.range (fun j : P.zeroLevi.maximalCompact => σ.action j x) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        exact ⟨eK.symm j, rfl⟩
      · rintro ⟨j, rfl⟩
        refine ⟨eK j, ?_⟩
        change σ.action (e.symm (e j)) x = σ.action j x
        rw [e.symm_apply_apply]
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : P.zeroLevi.maximalCompact =>
      σ.action j x))
    rw [← hRange]
    exact hx
  change ∃ μ' : Measure Q.zeroLevi.zeroGroup, μ'.IsHaarMeasure ∧ IsTempered Q.zeroLevi τ μ'
  refine ⟨μ.map e₀, e₀.isHaarMeasure_map μ, ?_, ?_⟩
  · intro j x y
    exact hTempered.1 (e₀.symm j) x y
  · intro p hp x hx y hy
    have hLp := hTempered.2 p hp x (hFinite x hx) y (hFinite y hy)
    have hMeas := (continuous_coefficient Q.zeroLevi τ x y).aestronglyMeasurable
      (μ := μ.map e₀)
    apply (memLp_map_measure_iff hMeas e₀.continuous.measurable.aemeasurable).mpr
    have hCoeff : (fun j : Q.zeroLevi.zeroGroup => ⟪x, τ.action j y⟫_ℂ) ∘ e₀ =
        fun j : P.zeroLevi.zeroGroup => ⟪x, σ.action j y⟫_ℂ := by
      funext j
      change ⟪x, σ.action (e.symm (e j)) y⟫_ℂ = ⟪x, σ.action j y⟫_ℂ
      rw [e.symm_apply_apply]
    rwa [hCoeff]

end ParabolicPair

/-- Every compact conjugate of a parabolic pair carries the transported Langlands datum. -/
def CompactConjugateLanglandsDataStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (k : R.maximalCompact)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    ∃ (τ : HilbertRepresentation.{v, w} (P.compactConjugate k).zeroLeviSubgroup)
      (η : (P.compactConjugate k).ComplexDual),
      IsLanglandsData (P.compactConjugate k) τ η ∧
      IsKConjugateLanglandsData P σ ν (P.compactConjugate k) τ η

theorem compactConjugateLanglandsData : CompactConjugateLanglandsDataStatement.{u, v, w} R := by
  intro P k σ ν hData
  let Q := P.compactConjugate k
  let f := subgroupEquiv (ParabolicPair.continuousConjugation (k : G))
    P.zeroLeviSubgroup Q.zeroLeviSubgroup (P.zeroLevi_mem_compactConjugate_iff k)
  let τ := transportHilbert f σ
  let e := P.conjugateSplitEquiv (P' := Q) (g := (k : G)) rfl
  let η : Q.ComplexDual := (show P.splitPart →ₗ[ℝ] ℂ from ν).comp e.symm.toLinearMap
  have hν (H : P.splitPart) (H' : Q.splitPart) (hH : (H' : 𝔸) = R.ad (k : G) H) :
      η H' = ν H := by
    have he : H' = e H := Subtype.ext hH
    change ν (e.symm H') = ν H
    rw [he, e.symm_apply_apply]
  have hPar := P.parabolicSubgroup_compactConjugate k
  refine ⟨τ, η, ⟨P.transportHilbert_tempered k σ hData.1, ?_⟩,
    k, hPar, rfl, hν, ?_, ContinuousLinearEquiv.refl ℂ σ.Space, ?_⟩
  · intro β hβ Y hDual
    obtain ⟨α, rfl⟩ := e.symm.dualMap.surjective β
    have hα : α ∈ P.positiveRoots := (positiveRoots_conjugate_iff hPar rfl α).mp hβ
    let X := e.symm Y
    have hTrace (Z : P.splitPart) : traceForm (e X : 𝔸) (e Z : 𝔸) = traceForm (X : 𝔸) (Z : 𝔸) := by
      change traceForm (R.ad (k : G) X) (R.ad (k : G) Z) = traceForm (X : 𝔸) (Z : 𝔸)
      simpa only [R.ad_apply, R.coe_adjoint_apply] using
        R.traceForm_adjoint (k : G) ⟨X, P.splitPart_le X.property⟩ ⟨Z, P.splitPart_le Z.property⟩
    have hX : P.IsTraceDual α X := by
      intro Z
      rw [← hTrace Z, e.apply_symm_apply, hDual (e Z)]
      change α (e.symm (e Z)) = α Z
      rw [e.symm_apply_apply]
    exact hData.2 α hα X hX
  · ext y
    refine ⟨?_, ?_⟩
    · intro hy
      obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
      exact ⟨x, x.property, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact (P.zeroLevi_mem_compactConjugate_iff k x).mpr hx
  · intro m m' hm x
    have hm' : m' = f m := Subtype.ext hm
    change σ.action m x = σ.action (f.symm m') x
    rw [hm', f.symm_apply_apply]

end Langlands.RealReductive
