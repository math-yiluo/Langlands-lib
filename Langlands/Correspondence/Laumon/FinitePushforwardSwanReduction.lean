import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FinitePushforwardMonodromy
import Langlands.Correspondence.Laumon.InducedCompletionSwan
import Langlands.Correspondence.Laumon.LocalTermsSwan
import Langlands.Correspondence.Laumon.BoundaryMonodromyRestriction
import Langlands.Correspondence.Laumon.UnramifiedCompletionSwan
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Weil.Representation.Restriction
import Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction

/-!
# Reduction of the Swan formula for a finite direct image

Let `f : Y → X` be a finite morphism of smooth integral curves over a finite field with
separable extension of function fields, `K` a constructible `ℓ`-adic complex on `Y` and `x` a
closed point of `X`. `FinitePushforwardSwanStatement` asserts

`deg x · s_x(f_! K) = Σ_{y ↦ x} deg y · (s_y(K) + (δ_y + 1 − e_y) r(K))`.

This is the degree-weighted ℓ-adic version of the Swan comparison used in Raynaud 1965, §4,
proof of Lemme 1, p. 134. The correction comes from Serre's induction formula (*Local Fields*,
VI §2, Proposition 4 and its corollary) after subtracting the tame contribution. The proof
combines three statements.

* `LocalTermsStatement` (Laumon 1987, (2.2.1)): the local terms are finite sums, every
  cohomology sheaf is lisse on a nonempty open, and its Swan conductor at a closed point is
  `completionSwan` for any completion choice;
* `FinitePushforwardGenericMonodromyStatement`: the generic monodromy of `𝓗^i(f_! K)` is
  induced from that of `𝓗^i(K)`;
* `InducedCompletionSwanStatement`: the Swan conductors of an induced representation at `x`
  in terms of those of the inducing representation at the points above `x`.

## Main results

* `exists_separableClosure_ringEquiv`: an isomorphism of separable closures over the base field.
* `completionSwan_eq_ladicSwan_restrict`: `completionSwan` is the Swan conductor of the
  restriction of the generic monodromy to the decomposition group.
* `finrank_genericMonodromy_eq_finrank_genericStalk`: the generic monodromy has the dimension
  of the generic geometric stalk.
* `degreeOver_mul_sheafSwan_lowerShriek`: the formula for one cohomology sheaf `𝓗^i`.
* `finitePushforwardSwan_of_inputs`: the reduction.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Monodromy

variable {C : Scheme.{u}} [IsIntegral C] {ℓ : ℕ} [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
/-- `completionSwan U ℓ F D` is the Swan conductor of the restriction of the generic monodromy
of `F` to the decomposition group `Gal(K^sep / placeDecompositionField C W Q)` of the place of the
completion datum `D`, transported along `D.φ⁻¹`: the boundary monodromy is equivalent to that
restriction (`boundaryMonodromyRestrictionEquiv`). -/
theorem completionSwan_eq_ladicSwan_restrict {W : C.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
    (U : C.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U) (D : PlaceCompletionDatum C W Q) :
    completionSwan U ℓ F D = ladicSwan D.φ.symm.toMulEquiv.toMonoidHom
      (FiniteRepresentation.restrict
        (AlgEquiv.restrictScalarsHom C.functionField :
          Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) →*
            Gal(SeparableClosure C.functionField/C.functionField))
        (genericMonodromy C U ℓ F)) :=
  ladicSwan_eq_of_equiv _ (boundaryMonodromyRestrictionEquiv C U ℓ W F Q)

/-- The generic monodromy of the restriction of `H` to a nonempty open `U` where it is lisse has
the dimension of the generic geometric stalk of `H`: both are geometric stalks of a lisse sheaf
at geometric points over the generic point of `C`, which lies in `U`. -/
theorem finrank_genericMonodromy_eq_finrank_genericStalk (U : C.Opens) [Nonempty U]
    (H : ProEtale.AdicSheaf ℓ C) (hH : ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj H)) :
    Module.finrank (PadicAlgCl ℓ) (genericMonodromy C U ℓ ⟨_, hH⟩) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ C H) := by
  rw [finrank_genericMonodromy, genericStalk_finrank_eq]
  change Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
    ((geometricStalkFunctor ℓ (fieldGeometricPoint C.functionField
      (SeparableClosure C.functionField) ≫ curveGenericPoint C U)).obj ((U.ι)^*ᵃ[ℓ].obj H))) = _
  rw [← finrank_geometricStalkFunctor_comp]
  have hη : genericPoint C ∈ U := by
    obtain ⟨⟨z, hz⟩⟩ := ‹Nonempty U›
    exact ((genericPoint_spec C).mem_open_set_iff U.2).mpr ⟨z, trivial, hz⟩
  refine finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf U hH _ ?_ _ ?_
  · rw [Category.assoc, curveGenericPoint_ι]
    change (C.fromSpecStalk (genericPoint C)).base _ ∈ U
    have h (p : Spec C.functionField) : C.fromSpecStalk (genericPoint C) p = genericPoint C :=
      (congrArg (fun q => C.fromSpecStalk (genericPoint C) q)
        (Subsingleton.elim (α := PrimeSpectrum C.functionField) p _)).trans
          C.fromSpecStalk_closedPoint
    exact (h _).symm ▸ hη
  · rw [genericGeometricPoint_base]
    exact hη

end Monodromy

section Degree

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom] [IsIntegral X.left]
  [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
  [QuasiCompact Y.hom] [IsIntegral Y.left]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan formula for one cohomology sheaf.** Under `LocalTermsStatement`,
`FinitePushforwardGenericMonodromyStatement` and `InducedCompletionSwanStatement`, for a finite
morphism `f : Y → X` of smooth integral curves over a finite field with separable extension of
function fields, a constructible complex `K` on `Y`, an integer `i` and a closed point `x` of `X`:
`deg x · sw_x(𝓗^i(f_! K)) = Σ_{y ↦ x} deg y · (sw_y(𝓗^i K) + (δ_y + 1 − e_y) dim 𝓗^i(K)_η̄)`,
where `𝓗^i(K)_η̄` is the generic geometric stalk. -/
theorem degreeOver_mul_sheafSwan_lowerShriek (hLT : LocalTermsStatement.{u})
    (hMon : FinitePushforwardGenericMonodromyStatement.{u})
    (hInd : InducedCompletionSwanStatement.{u, u + 1})
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (hsep : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField)
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (x : X.left.finitePoints) :
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    (X.hom.degreeOver x.1 : ℝ) * sheafSwan X.left ℓ
        (curveCohomologySheaf ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) i) x.1 =
      ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
        (sheafSwan Y.left ℓ (curveCohomologySheaf ℓ Y.left K i) y.1 +
          ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 : ℤ) *
            (Module.finrank (PadicAlgCl ℓ)
              (genericStalk ℓ Y.left (curveCohomologySheaf ℓ Y.left K i)) : ℤ)) := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  obtain ⟨τ, hτ⟩ := exists_separableClosure_ringEquiv X.left.functionField Y.left.functionField
  let L := (boundedConstructibleLowerShriek ℓ f).obj K
  obtain ⟨-, hXTerms, hXCompletion⟩ := hLT k ℓ X
  obtain ⟨-, hYTerms, hYCompletion⟩ := hLT k ℓ Y
  obtain ⟨-, -, -, -, hXLisse, hXSwan, -, -⟩ := hXTerms L
  obtain ⟨-, -, -, -, hYLisse, hYSwan, -, -⟩ := hYTerms K
  obtain ⟨U, hUne, hU⟩ := hXLisse i
  obtain ⟨V, hVne, hV⟩ := hYLisse i
  rw [hXSwan i U hU x.1]
  obtain ⟨⟨cx⟩, hcx⟩ := hXCompletion U ⟨_, hU⟩ x.1 x.2
  rw [hcx cx, completionSwan_eq_ladicSwan_restrict]
  obtain ⟨e⟩ := hMon k ℓ X Y f hgen hsep τ hτ K i U hU V hV
  rw [ladicSwan_eq_of_equiv _ (FiniteRepresentation.restrictEquiv _ e)]
  have hA : IsLadicContinuous ℓ (genericMonodromy Y.left V ℓ ⟨_, hV⟩) :=
    isLadicContinuous_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph _ _).continuous _
  have hA' : IsLadicDefinedOverFiniteExtension ℓ (genericMonodromy Y.left V ℓ ⟨_, hV⟩) :=
    isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph _ _) _
  let cy : ∀ y : Y.left.finitePoints, PointCompletionChoice Y.left y.1 := fun y ↦
    Classical.choice (hYCompletion V ⟨_, hV⟩ y.1 y.2).1
  rw [hInd k ℓ X Y f hgen hsep τ hτ _ hA hA' x cx cy]
  refine finsum_congr fun y ↦ finsum_congr fun _ ↦ ?_
  rw [hYSwan i V hV y.1, (hYCompletion V ⟨_, hV⟩ y.1 y.2).2 (cy y),
    completionSwan_eq_ladicSwan_restrict, finrank_genericMonodromy_eq_finrank_genericStalk]

end Degree

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction of the Swan formula for a finite direct image.** `LocalTermsStatement`,
`FinitePushforwardGenericMonodromyStatement` and `InducedCompletionSwanStatement` imply
`FinitePushforwardSwanStatement`: the formula for each cohomology sheaf
(`degreeOver_mul_sheafSwan_lowerShriek`), summed over the degrees with the signs `(-1)^i`. -/
theorem finitePushforwardSwan_of_inputs (hLT : LocalTermsStatement.{u})
    (hMon : FinitePushforwardGenericMonodromyStatement.{u})
    (hInd : InducedCompletionSwanStatement.{u, u + 1}) :
    FinitePushforwardSwanStatement.{u} := by
  intro k _ _ ℓ _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep K x
  classical
  set L := (boundedConstructibleLowerShriek ℓ f).obj K
  obtain ⟨-, hXTerms, -⟩ := hLT k ℓ X
  obtain ⟨-, hYTerms, -⟩ := hLT k ℓ Y
  obtain ⟨-, hXFinite, -⟩ := hXTerms L
  obtain ⟨hR, hYFinite, -⟩ := hYTerms K
  have hX := hXFinite x.1
  have hY (y : Y.left.finitePoints) := hYFinite y.1
  let T : Finset ℤ :=
    hX.toFinset ∪ hR.toFinset ∪ (fibreFinset f x.1).biUnion fun y ↦ (hY y).toFinset
  have hTX : (Function.support fun i : ℤ ↦
      sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left L i) x.1) ⊆ T := fun i hi ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (hX.mem_toFinset.2 hi))
  have hTR : (Function.support fun i : ℤ ↦ Module.finrank (PadicAlgCl ℓ)
      (genericStalk ℓ Y.left (curveCohomologySheaf ℓ Y.left K i))) ⊆ T := fun i hi ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (hR.mem_toFinset.2 hi))
  have hTY : ∀ y ∈ fibreFinset f x.1, (Function.support fun i : ℤ ↦
      sheafSwan Y.left ℓ (curveCohomologySheaf ℓ Y.left K i) y.1) ⊆ T := fun y hy i hi ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, (hY y).mem_toFinset.2 hi⟩)
  have eX : localSwanTerm X.left ℓ L x.1 = ∑ i ∈ T, (i.negOnePow : ℝ) *
      sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left L i) x.1 :=
    finsum_eq_sum_of_support_subset _ ((Function.support_mul_subset_right _ _).trans hTX)
  have eY : ∀ y ∈ fibreFinset f x.1, localSwanTerm Y.left ℓ K y.1 = ∑ i ∈ T,
      (i.negOnePow : ℝ) * sheafSwan Y.left ℓ (curveCohomologySheaf ℓ Y.left K i) y.1 :=
    fun y hy ↦
      finsum_eq_sum_of_support_subset _ ((Function.support_mul_subset_right _ _).trans (hTY y hy))
  have eR : genericRank ℓ Y.left K = ∑ i ∈ T, (i.negOnePow : ℤ) *
      (Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y.left (curveCohomologySheaf ℓ Y.left K i)) :
        ℤ) := by
    refine finsum_eq_sum_of_support_subset _ ((Function.support_mul_subset_right _ _).trans ?_)
    intro i hi
    exact hTR (by simpa using hi)
  rw [finsum_finitePoints_fibre_eq_sum f x.1, eX, Finset.mul_sum]
  calc ∑ i ∈ T, (X.hom.degreeOver x.1 : ℝ) * ((i.negOnePow : ℝ) *
        sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left L i) x.1)
      = ∑ i ∈ T, (i.negOnePow : ℝ) * ((X.hom.degreeOver x.1 : ℝ) *
        sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left L i) x.1) :=
        Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    _ = ∑ i ∈ T, (i.negOnePow : ℝ) * ∑ y ∈ fibreFinset f x.1, (Y.hom.degreeOver y.1 : ℝ) *
        (sheafSwan Y.left ℓ (curveCohomologySheaf ℓ Y.left K i) y.1 +
          ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 : ℤ) *
            (Module.finrank (PadicAlgCl ℓ)
              (genericStalk ℓ Y.left (curveCohomologySheaf ℓ Y.left K i)) : ℤ)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [degreeOver_mul_sheafSwan_lowerShriek hLT hMon hInd f hgen hsep K i x,
            finsum_finitePoints_fibre_eq_sum f x.1]
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [eY y hy, eR]
        simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

end Langlands.Henniart.Laumon
