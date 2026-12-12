import Langlands.Representation.RealReductive.Vogan.CoinductionInStages

/-! # Derived coinduction after a degree-zero stage -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

universe u v u' v' u'' v'' w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {S : HarishChandraPair K'' L''}

namespace ModuleCochainComplex

/-- An exact positive tail of injective modules and its degree-zero cohomology
form an injective resolution of that cohomology module. -/
theorem isInjectiveResolution_of_cohomology_zero
    {J : ModuleCochainComplex.{u, v, w} P} {V : ModuleRep.{u, v, w} P}
    (hInjective : ∀ k, (J.term k).IsInjective)
    (hExact : ∀ k, LinearMap.range (J.d k) = LinearMap.ker (J.d (k + 1)))
    (hZero : J.IsCohomology 0 V) : J.IsInjectiveResolution V := by
  obtain ⟨p, hpSurj, hpKer, hpK, hpL⟩ := hZero
  have hpInj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    rw [hpKer]
    ext x
    change (x : (J.term 0).Space) = 0 ↔ x = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e := LinearEquiv.ofBijective p ⟨hpInj, hpSurj⟩
  let f := (LinearMap.ker (J.d 0)).subtype.comp e.symm.toLinearMap
  have he (x : V.Space) : p (e.symm x) = x := e.apply_symm_apply x
  refine ⟨hInjective, f, ?_, Subtype.val_injective.comp e.symm.injective, ?_, hExact⟩
  · constructor
    · intro k x
      obtain ⟨hy, h⟩ := hpK k (e.symm x)
      have h' : e.symm (V.groupAction k x) = ⟨(J.term 0).groupAction k (e.symm x), hy⟩ := by
        apply hpInj
        rw [he, h, he]
      exact congrArg Subtype.val h'
    · intro a x
      obtain ⟨hy, h⟩ := hpL a (e.symm x)
      have h' : e.symm (V.lieAction a x) = ⟨(J.term 0).lieAction a (e.symm x), hy⟩ := by
        apply hpInj
        rw [he, h, he]
      exact congrArg Subtype.val h'
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      change ((e.symm (e ⟨x, hx⟩) : LinearMap.ker (J.d 0)) : (J.term 0).Space) = x
      rw [LinearEquiv.symm_apply_apply]

end ModuleCochainComplex

/-- For a right-adjoint complex acyclic in positive degrees, the degree-zero
value can serve as the input of the next derived stage. -/
def CoinductionDegreeZeroStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (K' : Type u') [Group K'] [TopologicalSpace K'] (L' : Type v') [LieRing L'] [LieAlgebra ℂ L']
    (K'' : Type u'') [Group K''] [TopologicalSpace K''] (L'' : Type v'') [LieRing L''] [LieAlgebra ℂ L'']
    (P : HarishChandraPair K L) (Q : HarishChandraPair K' L') (S : HarishChandraPair K'' L'')
    (i : P.RelativePairHom Q) (j : Q.RelativePairHom S)
    (W : ModuleRep.{u, v, w} P) (V : ModuleRep.{u', v', w} Q) (H : ModuleRep.{u'', v'', w'} S)
    (I : ModuleCochainComplex.{u, v, w} P) (J : ModuleCochainComplex.{u', v', w} Q)
    (A : ModuleCochainComplex.{u'', v'', w} S) (d : ℕ),
    I.IsInjectiveResolution W → I.IsRightAdjointComplex i J →
    (∀ k, LinearMap.range (J.d k) = LinearMap.ker (J.d (k + 1))) →
    J.IsCohomology 0 V → J.IsRightAdjointComplex j A → A.IsCohomology d H →
      IsDerivedRightAdjointValue j d V H ∧ IsDerivedRightAdjointValue (j.comp i) d W H

theorem coinductionDegreeZero : CoinductionDegreeZeroStatement.{u, v, u', v', u'', v'', w, w'} := by
  intro K _ _ L _ _ K' _ _ L' _ _ K'' _ _ L'' _ _
    P Q S i j W V H I J A d hI hIJ hJExact hJZero hJA hA
  have hJInj (k : ℕ) : (J.term k).IsInjective := by
    obtain ⟨c, hc, _⟩ := hIJ
    exact (hc k).injective (hI.1 k)
  have hJ := ModuleCochainComplex.isInjectiveResolution_of_cohomology_zero hJInj hJExact hJZero
  exact ⟨⟨J, A, hJ, hJA, hA⟩, ⟨I, A, hI, hIJ.comp hJA, hA⟩⟩

#check CoinductionDegreeZeroStatement

end Langlands.Archimedean.HarishChandraPair
