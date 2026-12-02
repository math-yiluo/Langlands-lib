import Langlands.AbelianScheme.CurveJacobianPair

/-! # The Abel difference map of a curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- On a smooth proper curve `c : C ⟶ Spec k`, the class `𝒪(D) ⊗ 𝒪(E)⁻¹` in `Pic (C ×_k T)` of
two points `D, E` of the Hilbert functor `Hilb^d_{C/k}(T)`, the family of divisor classes
`[D] - [E]`. Its fibres have degree `d - d = 0`, so it is a section over `T` of the degree-zero
Picard subfunctor. -/
def curveDivisorDifference [SmoothOfRelativeDimension 1 c] [IsProper c] {d : ℕ}
    {T : Over (Spec (.of k))} (D E : (hilbertPresheaf c d).obj (.op T)) :
    (picardSubfunctorDegree c 0).toFunctor.obj (.op T) :=
  ⟨abelClass c D * (abelClass c E)⁻¹, fun K _ _ t ↦ by
      have h₁ := abelClass_mem c D K t
      have h₂ := abelClass_mem c E K t
      have h₃ := picardFibreDegree_mul c t (abelClass c E)⁻¹ (abelClass c E)
      rw [inv_mul_cancel, picardFibreDegree_one, h₂] at h₃
      rw [picardFibreDegree_mul, h₁]
      push_cast at h₃ ⊢
      omega⟩

/-- The class `[D] - [E]` is compatible with base change. -/
theorem curveDivisorDifference_map [SmoothOfRelativeDimension 1 c] [IsProper c] {d : ℕ}
    {T T' : Over (Spec (.of k))} (φ : T' ⟶ T) (D E : (hilbertPresheaf c d).obj (.op T)) :
    (picardSubfunctorDegree c 0).toFunctor.map φ.op (curveDivisorDifference c D E) =
      curveDivisorDifference c ((hilbertPresheaf c d).map φ.op D)
        ((hilbertPresheaf c d).map φ.op E) := by
  apply Subtype.ext
  change Scheme.Pic.map (baseChangeMap c φ) (_ * _⁻¹) = _ * _⁻¹
  rw [← Scheme.Pic.mapHom_apply, map_mul, map_inv, Scheme.Pic.mapHom_apply,
    Scheme.Pic.mapHom_apply, pic_map_abelClass, pic_map_abelClass]

/-- **The Abel difference map** `α : H ×_k H ⟶ J`, `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]`, of a smooth proper
curve `c : C ⟶ Spec k`, for a `k`-scheme `H` representing `Hilb^d_{C/k}` by `e` and a `k`-scheme
`J` representing the degree-zero Picard functor `Pic^0_{C/k}` by `r`: the morphism classifying
the class `𝒪(D₁) ⊗ 𝒪(D₂)⁻¹` on `C ×_k (H ×_k H)` of the two pulled-back universal divisors
`D₁, D₂`. -/
def curveAbelDifferenceMap [SmoothOfRelativeDimension 1 c] [IsProper c]
    {J : Over (Spec (.of k))} (r : (picardFunctorDegree c 0).obj.RepresentableBy J) {d : ℕ}
    {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H) : H ⊗ H ⟶ J :=
  r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
    (picardSubfunctorDegree c 0).toFunctor).app (.op (H ⊗ H))
      (curveDivisorDifference c (e.homEquiv (fst H H)) (e.homEquiv (snd H H))))

/-- The Abel difference map sends the pair of points `(D, E)` of `H` to the point of `J`
classifying `𝒪(D) ⊗ 𝒪(E)⁻¹`. -/
theorem lift_comp_curveAbelDifferenceMap [SmoothOfRelativeDimension 1 c] [IsProper c]
    {J : Over (Spec (.of k))} (r : (picardFunctorDegree c 0).obj.RepresentableBy J) {d : ℕ}
    {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H)
    {T : Over (Spec (.of k))} (D E : (hilbertPresheaf c d).obj (.op T)) :
    lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ curveAbelDifferenceMap c r e =
      r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app (.op T) (curveDivisorDifference c D E)) := by
  refine (r.comp_homEquiv_symm _ _).trans (congrArg r.homEquiv.symm ?_)
  refine (NatTrans.naturality_apply (toSheafify _ _) _ _).symm.trans (congrArg _ ?_)
  rw [curveDivisorDifference_map, ← e.homEquiv_comp, ← e.homEquiv_comp, lift_fst, lift_snd,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Langlands.AbelianScheme
