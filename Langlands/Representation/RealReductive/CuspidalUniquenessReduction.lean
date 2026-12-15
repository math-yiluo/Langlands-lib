import Langlands.Representation.RealReductive.CuspidalDeformedConjugacy
import Langlands.Representation.RealReductive.ImaginaryCuspidalDisjointnessStatement

/-! # Reduction of cuspidal uniqueness to imaginary disjointness -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P P' : ParabolicPair R} {ν : P.ComplexDual} {ν' : P'.ComplexDual}
  {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {δ' : HilbertRepresentation.{v, max v w} P'.zeroLeviSubgroup}

namespace CuspidalInductionStages

variable (d : CuspidalInductionStages P δ ν)

local notation "D" => d.fullParabolic

/-- Canonical identification of the original zero Levi with the zero Levi used
for the full principal series. -/
def fullCoefficientEquiv : P.zeroLeviSubgroup ≃ₜ* (D).zeroLeviSubgroup where
  toMulEquiv := MulEquiv.subgroupCongr d.fullZeroLevi.symm
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

local notation "σ" => δ.comapEquiv d.fullCoefficientEquiv.symm

private theorem full_discrete (hδ : IsVoganCuspidalRepresentation P δ) :
    (D).IsCuspidal ∧ (D).zeroLevi.IsIrreducibleDiscreteSeries (σ) := by
  refine ⟨P.isCuspidal_toUnitsEquiv (D) d.fullCoefficientEquiv (fun _ => rfl) rfl hδ.1, ?_⟩
  have hd : P.zeroLevi.dagger = (D).zeroLevi.dagger := by rw [zeroLevi_dagger, zeroLevi_dagger]
  apply P.zeroLevi.isIrreducibleDiscreteSeries_toUnitsEquiv (D).zeroLevi d.fullCoefficientEquiv
    (fun _ => rfl) hd
  exact ⟨hδ.2.1, hδ.2.2.1, borel _, ⟨rfl⟩, hδ.2.2.2⟩

private theorem source_comap (t : ℕ) {π : HilbertRepresentation.{v, max v w} G}
    (h : ∃ f : π.Space →L[ℂ] (d.deformedPrincipal t).Space, Function.Injective f ∧
      ∀ g x, f (π.action g x) = (d.deformedPrincipal t).action g (f x)) :
    let I := (D).normalizedInduction (σ) ((D).imaginaryDeformation d.fullExponent t)
    ∃ f : π.Space →L[ℂ] I.Space, Function.Injective f ∧
      ∀ g x, f (π.action g x) = I.action g (f x) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨e, ha⟩ := d.sameActionOnFull
  have hb : ∀ m x, e.symm (d.onFull.action m x) = (σ).action m (e.symm x) := by
    intro m x
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((ha (d.fullCoefficientEquiv.symm m) m rfl (e.symm x)).trans
      (congrArg (d.onFull.action m) (e.apply_symm_apply x))).symm
  let μ := (D).imaginaryDeformation d.fullExponent t
  let E := (D).normalizedInductionCoeffEquiv («σ» := d.onFull) (τ := σ) μ e.symm hb
  exact ⟨E.toLinearIsometry.toContinuousLinearMap.comp f, E.injective.comp hf,
    fun g x => (congrArg E (he g x)).trans
      ((D).normalizedInductionCoeffEquiv_intertwines («σ» := d.onFull) (τ := σ) μ e.symm hb g (f x))⟩

private theorem full_levi : (D).leviSubgroup = P.leviSubgroup := by
  ext g
  rw [mem_leviSubgroup, mem_leviSubgroup, d.fullSplitPart]

private theorem conjugate_of_full (d' : CuspidalInductionStages P' δ' ν')
    (h : IsKConjugateCuspidalData (D) (σ) d.fullExponent d'.fullParabolic
      (δ'.comapEquiv d'.fullCoefficientEquiv.symm) d'.fullExponent) :
    IsKConjugateCuspidalData P δ ν P' δ' ν' := by
  obtain ⟨k, hL, hM, hA, hn, e, he⟩ := h
  rw [d.full_levi, d'.full_levi] at hL
  rw [d.fullZeroLevi, d'.fullZeroLevi] at hM
  rw [d.fullSplitPart, d'.fullSplitPart] at hA
  refine ⟨k, hL, hM, hA, ?_, e, ?_⟩
  · intro H H' hH
    let X : (D).splitPart := ⟨H, d.fullSplitPart.ge H.prop⟩
    let Y : d'.fullParabolic.splitPart := ⟨H', d'.fullSplitPart.ge H'.prop⟩
    exact (d'.fullExponentRestriction Y H' rfl).symm.trans
      ((hn X Y hH).trans (d.fullExponentRestriction X H rfl))
  · intro m m' hm x
    exact he (d.fullCoefficientEquiv m) (d'.fullCoefficientEquiv m') hm x

end CuspidalInductionStages

namespace CuspidalInductionSummands

variable {d : CuspidalInductionStages P δ ν} {d' : CuspidalInductionStages P' δ' ν'}
  (S : CuspidalInductionSummands d) (S' : CuspidalInductionSummands d') (i : Fin S.count)
  (j : Fin S'.count)

/-- Disjointness for imaginary exponents suffices for uniqueness of the complex
cuspidal data behind the irreducible sources of the outer inductions. -/
theorem conjugate_of_imaginary_disjointness
    (hd : ImaginaryCuspidalDisjointnessStatement.{u,v,w} R)
    (hR : R.IsConnectedRealPoints) (hδ : IsVoganCuspidalRepresentation P δ)
    (hδ' : IsVoganCuspidalRepresentation P' δ') {τ : HilbertRepresentation.{v, max v w} G}
    (ht : τ.IsIrreducible)
    (h : ∃ f : τ.Space →L[ℂ] (S.induce i).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (S.induce i).action g (f x))
    (h' : ∃ f : τ.Space →L[ℂ] (S'.induce j).Space, Function.Injective f ∧
      ∀ g x, f (τ.action g x) = (S'.induce j).action g (f x)) :
    IsKConjugateCuspidalData P δ ν P' δ' ν' := by
  apply d.conjugate_of_full d'
  apply isKConjugateCuspidalData_of_imaginaryDeformation
  intro t
  obtain ⟨π, hπ, hf, hg⟩ := S.deformed_common_source S' i j hR ht h h' t
  obtain ⟨hc, hs⟩ := d.full_discrete hδ
  obtain ⟨hc', hs'⟩ := d'.full_discrete hδ'
  exact hd hR _ _ _ _ _ _ hc hc' hs hs' (d.fullParabolic.imaginaryDeformation_re _ t)
    (d'.fullParabolic.imaginaryDeformation_re _ t) π hπ (d.source_comap t hf) (d'.source_comap t hg)

end CuspidalInductionSummands
end Langlands.RealReductive
