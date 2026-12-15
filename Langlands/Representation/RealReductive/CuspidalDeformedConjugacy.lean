import Langlands.Representation.RealReductive.CuspidalStagesDeformation
import Langlands.Representation.RealReductive.LanglandsClassification.InductionConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeGeometry
import Langlands.Representation.RealReductive.TemperedInductionDecompositionProof
import Langlands.Representation.RealReductive.InductionNontrivial

/-! # Common irreducible sources after imaginary deformation -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory
open private positiveRoots_conjugate_iff map_rootSpace parabolicSubgroup_map_inv
  conjugateSplitEquiv_inv from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P P' : ParabolicPair R} {ν : P.ComplexDual} {ν' : P'.ComplexDual}

namespace ParabolicPair

variable {g : G}

private theorem conjugate_mem_of_opposite
    (hp : P'.opposite.parabolicSubgroup = P.opposite.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) {x : G} (hx : x ∈ P.parabolicSubgroup) :
    g * x * g⁻¹ ∈ P'.parabolicSubgroup := by
  let e := (conjugateSplitEquiv P h).symm.dualMap
  have hn (D : ParabolicPair R) (α : Module.Dual ℝ D.splitPart) :
      -α ∈ D.opposite.positiveRoots ↔ α ∈ D.positiveRoots := by
    rw [TemperedOpposite.mem_opposite_positiveRoots_iff]
    exact neg_injective.mem_set_image
  have hr (α : Module.Dual ℝ P.splitPart) : e α ∈ P'.positiveRoots ↔ α ∈ P.positiveRoots := by
    rw [← hn P', ← hn P, ← map_neg]
    exact positiveRoots_conjugate_iff hp h (-α)
  have he : P.parabolicSubalgebra.map (R.ad g) = P'.parabolicSubalgebra := by
    rw [parabolicSubalgebra, parabolicSubalgebra, Submodule.map_sup, map_rootSpace h, map_zero]
    congr 1
    rw [nilradical, Submodule.map_iSup]
    simp only [Submodule.map_iSup, map_rootSpace h]
    refine le_antisymm (iSup₂_le fun α hα => ?_) (iSup₂_le fun β hβ => ?_)
    · exact le_iSup₂ (f := fun β (_ : β ∈ P'.positiveRoots) => P'.rootSpace β)
        (e α) ((hr α).mpr hα)
    · obtain ⟨α, rfl⟩ := e.surjective β
      exact le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P'.rootSpace (e α))
        α ((hr α).mp hβ)
  have ha : R.ad (g * x * g⁻¹) ∘ₗ R.ad g = R.ad g ∘ₗ R.ad x := by
    ext Y
    simp only [LinearMap.comp_apply, ← R.ad_mul, inv_mul_cancel_right]
  rw [mem_parabolicSubgroup, ← he, ← Submodule.map_comp, ha, Submodule.map_comp,
    P.mem_parabolicSubgroup.mp hx]

theorem conjugate_of_opposite
    (hp : P'.opposite.parabolicSubgroup = P.opposite.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) :
    P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom := by
  apply le_antisymm
  · intro y hy
    refine ⟨_, conjugate_mem_of_opposite (parabolicSubgroup_map_inv hp) (conjugateSplitEquiv_inv h) hy, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  · rintro _ ⟨x, hx, rfl⟩
    exact conjugate_mem_of_opposite hp h hx

end ParabolicPair

variable {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup}

private theorem equivalent_deformed_of_opposite
    (h : IsKConjugateLanglandsData P.opposite σ ν P'.opposite σ' ν') (t : ℕ) :
    (P.normalizedInduction σ (P.imaginaryDeformation ν t)).IsEquivalent
      (P'.normalizedInduction σ' (P'.imaginaryDeformation ν' t)) := by
  obtain ⟨k, hp, ha, hn, hm, he⟩ := h
  apply inductionConjugation
  refine ⟨k, ParabolicPair.conjugate_of_opposite hp ha, ha, ?_, hm, he⟩
  intro H H' hH
  rw [ParabolicPair.imaginaryDeformation_apply, ParabolicPair.imaginaryDeformation_apply,
    show ν' H' = ν H from hn H H' hH]

/-- An intertwining equivalence at each imaginary deformation, chosen from
conjugacy of the opposite Langlands data. -/
def deformedConjugacyEquiv
    (h : IsKConjugateLanglandsData P.opposite σ ν P'.opposite σ' ν') (t : ℕ) :
    (P.normalizedInduction σ (P.imaginaryDeformation ν t)).Space ≃L[ℂ]
      (P'.normalizedInduction σ' (P'.imaginaryDeformation ν' t)).Space :=
  (equivalent_deformed_of_opposite h t).choose

private theorem exists_irreducible_source (hR : R.IsConnectedRealPoints)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) (hν : ∀ a, (ν a).re = 0) :
    ∃ (π : HilbertRepresentation.{v, max v w} G)
      (e : π.Space →ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space), π.IsIrreducible ∧
      ∀ g x, e (π.action g x) = (P.normalizedInduction σ ν).action g (e x) := by
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace R.zeroGroup := borel _
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  let := R.locallyCompactSpace_zeroGroup
  let := R.t2Space
  let μG : Measure R.zeroGroup := Measure.haar
  obtain ⟨hi, μ, hμ, ht⟩ := hσ
  obtain ⟨n, π, j, _, _, hj, _, hs, _, _, hp⟩ := temperedInductionDecomposition A G R P μ μG
    σ ν hR hi ht hν
  have hn : Nonempty (Fin n) := by
    by_contra! h
    let : Nontrivial σ.Space := hi.1
    let := P.nontrivial_normalizedInduction σ ν
    exact bot_ne_top ((iSup_of_empty _).symm.trans hs)
  obtain ⟨a⟩ := hn
  exact ⟨π a, j a, (hp a).1, hj a⟩

namespace CuspidalInductionSummands

variable {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {δ' : HilbertRepresentation.{v, max v w} P'.zeroLeviSubgroup}
  {d : CuspidalInductionStages P δ ν} {d' : CuspidalInductionStages P' δ' ν'}
  (S : CuspidalInductionSummands d) (S' : CuspidalInductionSummands d') (i : Fin S.count)
  (j : Fin S'.count)

/-- A common irreducible source for two outer summands gives one for the full
principal series at each imaginary deformation. The new source may depend on `t`. -/
theorem deformed_common_source (hR : R.IsConnectedRealPoints) {τ : HilbertRepresentation.{v, max v w} G}
    (ht : τ.IsIrreducible)
    (h : ∃ f : τ.Space →L[ℂ] (S.induce i).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (S.induce i).action g (f x))
    (h' : ∃ f : τ.Space →L[ℂ] (S'.induce j).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (S'.induce j).action g (f x)) (t : ℕ) :
    ∃ π : HilbertRepresentation.{v, max v w} G, π.IsIrreducible ∧
      (∃ f : π.Space →L[ℂ] (d.deformedPrincipal t).Space, Function.Injective f ∧
        ∀ g x, f (π.action g x) = (d.deformedPrincipal t).action g (f x)) ∧
      (∃ f : π.Space →L[ℂ] (d'.deformedPrincipal t).Space, Function.Injective f ∧
        ∀ g x, f (π.action g x) = (d'.deformedPrincipal t).action g (f x)) := by
  have hc := S.outer_conjugacy S' i j (connectedRealPointsInnerType A G R hR) ht h h'
  let E := deformedConjugacyEquiv hc t
  have hE := (equivalent_deformed_of_opposite hc t).choose_spec
  obtain ⟨π, a, hπ, ha⟩ := exists_irreducible_source hR (S.outerCoefficient_tempered i)
    (d.refiningParabolic.imaginaryDeformation_re d.refiningExponent t)
  obtain ⟨b, hb⟩ := S.deformed_embedding i t
  obtain ⟨c, hc'⟩ := S'.deformed_embedding j t
  refine ⟨π, hπ, ⟨(b.comp a).toContinuousLinearMap, (b.comp a).injective, fun g x => ?_⟩,
    ⟨c.toContinuousLinearMap.comp (E.toContinuousLinearMap.comp a.toContinuousLinearMap),
      c.injective.comp (E.injective.comp a.injective), fun g x => ?_⟩⟩
  · exact (congrArg b (ha g x)).trans (hb g (a x))
  · exact (congrArg (fun y => c (E y)) (ha g x)).trans
      ((congrArg c (hE g (a x))).trans (hc' g (E (a x))))

end CuspidalInductionSummands
end Langlands.RealReductive
