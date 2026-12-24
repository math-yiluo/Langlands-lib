import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLaw
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamber
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationProof

/-! # Opposition of the split Weyl lift -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory Langlands.LinearLieGroup

open private map_rootSpace ambientAdjoint from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

section Opposition

include p

theorem eq_one_of_mem (hw : ι sl2Weyl = w.rep) (n : P.nilradicalSubgroup)
    (hn : w.rep⁻¹ * (n : G) * w.rep ∈ P.nilradicalSubgroup) : n = 1 := by
  apply (p.projection hw).injective
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change w.rep⁻¹ * ((n : G) * (1 : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P
  rwa [inv_one, mul_one, inv_inv, radical, P.coverN_id]

theorem eq_zero_of_mem (hw : ι sl2Weyl = w.rep) (Y : R.lieAlgebra)
    (hY : (Y : 𝔸) ∈ P.nilradical) (hY' : R.ad w.rep⁻¹ (Y : 𝔸) ∈ P.nilradical) : Y = 0 := by
  let n := P.nilradicalExpHomeomorph ⟨Y, hY⟩
  have hn : w.rep⁻¹ * (n : G) * w.rep ∈ P.nilradicalSubgroup := by
    change w.rep⁻¹ * R.exp Y * w.rep ∈ _
    have hm := P.exp_mem_nilradicalSubgroup (Y := R.adjoint w.rep⁻¹ Y)
      (by rwa [R.coe_adjoint_apply, ← R.ad_apply])
    rwa [R.exp_adjoint_eq, inv_inv] at hm
  have he := p.eq_one_of_mem hw n hn
  rw [← P.nilradicalExpHomeomorph_zero] at he
  have hz : (⟨Y, hY⟩ : P.nilradical) = 0 := P.nilradicalExpHomeomorph.injective he
  exact Subtype.ext (congrArg (fun x : P.nilradical => (x : 𝔸)) hz)

omit p in
private theorem root_map (w : WeylLift P P) (β : Module.Dual ℝ P.splitPart) :
    (P.rootSpace β).map (R.ad w.rep⁻¹) = P.rootSpace (w.split.symm.dualMap β) := by
  have h : P.splitPart.map (R.ad w.rep⁻¹) = P.splitPart := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      rw [← show (w.split ⟨X,hX⟩ : 𝔸) = R.ad w.rep⁻¹ X from w.split_eq_ad _]
      exact (w.split _).property
    · intro X hX
      refine ⟨_, (w.split.symm ⟨X,hX⟩).property, ?_⟩
      rw [← w.split_eq_ad, LinearEquiv.apply_symm_apply]
  have he : w.split = ParabolicPair.conjugateSplitEquiv P h := by
    apply LinearEquiv.ext
    intro X
    exact Subtype.ext (w.split_eq_ad X)
  rw [he, map_rootSpace h]

/-- Every positive root becomes negative, since its root space cannot be carried
back into the nilradical. -/
theorem opposite (hw : ι sl2Weyl = w.rep) {β : Module.Dual ℝ P.splitPart}
    (hβ : β ∈ P.positiveRoots) : -w.split.symm.dualMap β ∈ P.positiveRoots := by
  have hr := w.isRoot_split hβ.1
  refine ⟨P.isRoot_neg hr, ?_⟩
  rw [LinearMap.neg_apply, neg_pos]
  by_contra! hn
  have hp : w.split.symm.dualMap β ∈ P.positiveRoots :=
    ⟨hr, lt_of_le_of_ne hn (P.isRoot_apply_regularElement_ne_zero hr).symm⟩
  obtain ⟨Y, hY, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.1.2
  have hy' : R.ad w.rep⁻¹ Y ∈ P.rootSpace (w.split.symm.dualMap β) := by
    rw [← root_map w]
    exact ⟨Y, hY, rfl⟩
  have hz := p.eq_zero_of_mem hw ⟨Y, hY.1⟩ (P.rootSpace_le_nilradical hβ hY)
    (P.rootSpace_le_nilradical hp hy')
  exact hne (congrArg Subtype.val hz)

theorem rho_split (hw : ι sl2Weyl = w.rep) (X : P.splitPart) :
    P.rho (w.split X) = -P.rho X := by
  classical
  let f := fun β : Module.Dual ℝ P.splitPart => -w.split.symm.dualMap β
  have hi : Function.Injective f := neg_injective.comp w.split.symm.dualMap.injective
  have hm : Set.MapsTo f P.positiveRoots P.positiveRoots := fun _ => p.opposite hw
  have hb := (P.positiveRoots_finite.injOn_iff_bijOn_of_mapsTo hm).mp hi.injOn
  rw [P.rho_apply, P.rho_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  symm
  apply Finset.sum_bij (fun β _ => f β)
  · exact fun _ h => P.positiveRoots_finite.mem_toFinset.mpr
      (hm (P.positiveRoots_finite.mem_toFinset.mp h))
  · exact fun _ _ _ _ he => hi he
  · intro β hβ
    obtain ⟨α, hα, he⟩ := hb.surjOn (P.positiveRoots_finite.mem_toFinset.mp hβ)
    exact ⟨α, P.positiveRoots_finite.mem_toFinset.mpr hα, he⟩
  · intro β _
    have he := ((ambientAdjoint R w.rep⁻¹).ofSubmodules _ _ (root_map w β)).finrank_eq
    rw [he]
    simp [f, P.finrank_rootSpace_neg]

end Opposition

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  (μ : AdditiveHaarMeasure F) [MeasurableSpace w.domain] [BorelSpace w.domain]
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}

theorem law (hw : ι sl2Weyl = w.rep) : w.MeasureLaw (p.quotientMeasure μ w) :=
  p.measureLaw μ hw (p.rho_split hw)

/-- The unnormalized integral for the pinned split lift with its transported Haar measure. -/
def standardOperator (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) (hσ : σ.IsUnitary) :
    w.Operator σ ν := p.operator μ hw hν hσ (p.law μ hw)

theorem realizes_standard (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) (hσ : σ.IsUnitary) :
    w.Realizes (p.quotientMeasure μ w) (p.standardOperator μ hw hν hσ) :=
  p.realizes μ hw hν hσ (p.law μ hw)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
