import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.OriginEndFieldComparison
import Langlands.Correspondence.Laumon.InfinityFunctionField
import Langlands.Correspondence.Laumon.PlaceCompletionOfEmbedding
import Langlands.Correspondence.Laumon.CompletionSwanLaurent
import Langlands.Correspondence.Laumon.CompletionLisse
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof

/-!
# The Swan conductor at the origin of a lisse sheaf on `𝔾_m`

For a lisse sheaf `F` on `𝔾_m` over a finite field `k`, the Swan conductor `lissePointSwan` of `F`
at the origin of `A` is the Swan conductor of the field monodromy of
`F.upperStar ℓ (puncturedEndToGm k .zero)` restricted along `completionRestriction k`
(`OriginLisseSwanStatement`; Laumon 1987, (2.2.1), with the local monodromy of (2.1.1) and the
Swan conductor of (2.1.2.5)). `originLisseSwan` proves it.

The proof follows `InfinitySheafSwanProof`. The embedding `originLaurentHom k : K(A) → k((x))` is
`originFunctionFieldHom k` followed by the inclusion of the end field. It has dense range
(`denseRange_originLaurentHom`), and on the sections over an affine open `W` containing the origin
its valuation is at most `1`, and less than `1` exactly on the prime of the origin
(`valued_v_originLaurentHom_section`). So `exists_placeCompletion_of_embedding` gives a completion
datum `D` at a place above the origin whose embedding restricts to `originLaurentHom k`. By
`localTermsStatement`, `lissePointSwan` is the completion Swan conductor of `D`, and by
`completionSwan_eq_ladicSwan_laurentPoint` it is the Swan conductor of the monodromy of the
pullback of `F` to the Laurent series point `Spec k((x)) → 𝔾_m` of `D`. That point is
`endCompletionMap k` followed by `puncturedEndToGm k .zero`, so the pullback is the completion of
the pullback of `F` to the punctured trait at `0`, whose monodromy is the restriction along
`completionRestriction k` (`endCompletionMonodromyEquiv`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale WithZero

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The Swan conductor at the origin is that of the local monodromy** (Laumon 1987, (2.1.1),
p. 151, (2.1.2.5), p. 152, and (2.2.1), p. 155). For a lisse sheaf `F` on `𝔾_m`, the Swan
conductor `lissePointSwan` of `F` at the origin of `A`, computed at a place above the origin with
a completion datum, is the Swan conductor of the monodromy of the pullback of `F` to the
punctured henselian trait at the origin, restricted along `completionRestriction k` to the
absolute Galois group of `k((x))`. `InfinitySheafSwanStatement` is the corresponding statement
at the point `∞` of the projective line. -/
def OriginLisseSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)),
    lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) =
      ladicSwan (MonoidHom.id _)
        ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
          (F.upperStar ℓ (puncturedEndToGm k .zero))).restrict (completionRestriction k))

section Embedding

variable (k : Type u) [Field k]

/-- The embedding `K(A) → k((x))` at the origin: `originFunctionFieldHom` followed by the
inclusion of the end field into the Laurent series. -/
def originLaurentHom : (affineLine k).functionField →+* LaurentSeries k :=
  (algebraMap (endField k) (LaurentSeries k)).comp (originFunctionFieldHom k)

/-- `originLaurentHom` has dense range: its image contains the rational functions. -/
theorem denseRange_originLaurentHom : DenseRange (originLaurentHom k) := by
  refine Dense.mono ?_ (LaurentSeries.coe_range_dense (K := k))
  rintro _ ⟨f, rfl⟩
  obtain ⟨x, hx⟩ := exists_originFunctionFieldHom_eq k f
  refine ⟨x, ?_⟩
  rw [originLaurentHom, RingHom.comp_apply, hx]
  rfl

/-- On an affine open `W` of `A` containing the origin, a section `r` has `v(α r) ≤ 1` for the
embedding `α = originLaurentHom k`, with `v(α r) < 1` exactly when `r` lies in the prime ideal
of the origin. -/
theorem valued_v_originLaurentHom_section {W : (affineLine k).Opens} [Nonempty W]
    (hW : IsAffineOpen W)
    (h0 : originPoint k ∈ W) (r : Γ(affineLine k, W)) :
    Valued.v (originLaurentHom k (algebraMap Γ(affineLine k, W) (affineLine k).functionField r)) ≤
        (1 : ℤᵐ⁰) ∧
      (Valued.v (originLaurentHom k
          (algebraMap Γ(affineLine k, W) (affineLine k).functionField r)) < (1 : ℤᵐ⁰) ↔
        r ∈ (hW.primeIdealOf ⟨_, h0⟩).asIdeal) := by
  have hr : algebraMap Γ(affineLine k, W) (affineLine k).functionField r =
      algebraMap _ (affineLine k).functionField ((affineLine k).presheaf.germ W _ h0 r) :=
    (Scheme.algebraMap_germ_eq_germToFunctionField (affineLine k) h0 r).symm
  have hx : originLaurentHom k
      (algebraMap _ (affineLine k).functionField ((affineLine k).presheaf.germ W _ h0 r)) =
      HahnSeries.ofPowerSeries ℤ k (endPowerSeriesHom k
        ((Scheme.stalkClosedPointTo (endTraitToChart k .zero)).hom
          ((affineLine k).presheaf.germ W _ h0 r))) := by
    rw [originLaurentHom, RingHom.comp_apply, originFunctionFieldHom_algebraMap]
    exact congr($(algebraMap_comp_subtype_endRing k)
      ((Scheme.stalkClosedPointTo (endTraitToChart k .zero)).hom
        ((affineLine k).presheaf.germ W _ h0 r)))
  rw [hr, hx, valued_v_ofPowerSeries_lt_one_iff, ← mem_maximalIdeal_endRing_iff, mem_maximalIdeal,
    mem_nonunits_iff, isUnit_map_iff (Scheme.stalkClosedPointTo (endTraitToChart k .zero)).hom]
  refine ⟨valued_v_ofPowerSeries_le_one k _, ?_⟩
  let := (affineLine k).presheaf.algebra_section_stalk ⟨_, h0⟩
  have := hW.isLocalization_stalk ⟨_, h0⟩
  have h := IsLocalization.AtPrime.isUnit_to_map_iff
    ((affineLine k).presheaf.stalk (originPoint k)) (hW.primeIdealOf ⟨_, h0⟩).asIdeal r
  change IsUnit (algebraMap _ _ r) ↔ _ at h
  rw [show algebraMap Γ(affineLine k, W) ((affineLine k).presheaf.stalk (originPoint k)) r =
    (affineLine k).presheaf.germ W _ h0 r from rfl] at h
  rw [h]
  simp [Ideal.primeCompl]

variable {k}

/-- If an embedding `ι₀ : K(A)_Q → k((x))` of a decomposition field restricts to
`originLaurentHom k` on `K(A)`, then the composite `Spec k((x)) → Spec K(A) → A` is the completion
map of the end field, followed by the punctured end at `0` and the inclusion of `𝔾_m`. -/
theorem specMap_comp_fromSpecStalk_genericPoint_origin
    {W : (affineLine k).Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(affineLine k, W)
      (SeparableClosure (affineLine k).functionField))}
    (ι₀ : placeDecompositionField (affineLine k) W Q →+* LaurentSeries k)
    (hj : ∀ a : (affineLine k).functionField,
      ι₀ (algebraMap _ (placeDecompositionField (affineLine k) W Q) a) = originLaurentHom k a) :
    Spec.map (CommRingCat.ofHom (ι₀.comp (algebraMap (affineLine k).functionField
        (placeDecompositionField (affineLine k) W Q)))) ≫
        (affineLine k).fromSpecStalk (genericPoint _) =
      endCompletionMap k ≫ puncturedEndToGm k .zero ≫ (gmOpen k).ι := by
  have h : CommRingCat.ofHom (ι₀.comp (algebraMap (affineLine k).functionField
      (placeDecompositionField (affineLine k) W Q))) =
      CommRingCat.ofHom (originFunctionFieldHom k) ≫
        CommRingCat.ofHom (algebraMap (endField k) (LaurentSeries k)) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext hj
  rw [h, Spec.map_comp, Category.assoc, ← curveGenericPoint_ι (gmOpen k), ← Category.assoc
    (Spec.map (CommRingCat.ofHom (originFunctionFieldHom k))),
    specMap_originFunctionFieldHom_comp_curveGenericPoint]
  rfl

/-- For a point `m : Spec k((x)) → 𝔾_m` which is the completion map of the end field followed by
the punctured end at `0`, the Swan conductor of the monodromy of the pullback of a lisse sheaf `F`
along `m` is the Swan conductor of the field monodromy of `F` on the punctured trait at `0`,
restricted along `completionRestriction k`. -/
theorem ladicSwan_upperStar_originLaurentPoint [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (m : Spec (.of (LaurentSeries k)) ⟶ gmOpen k)
    (hm : m = endCompletionMap k ≫ puncturedEndToGm k .zero) :
    ladicSwan (MonoidHom.id _)
        (fieldMonodromyRepresentation ℓ (LaurentSeries k) (SeparableClosure (LaurentSeries k))
          (F.upperStar ℓ m)) =
      ladicSwan (MonoidHom.id _)
        ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
          (F.upperStar ℓ (puncturedEndToGm k .zero))).restrict (completionRestriction k)) := by
  subst hm
  rw [ladicSwan_eq_of_equiv _ (endCompletionMonodromyEquiv k ℓ _)]
  exact ladicSwan_eq_of_equiv _ (FiniteRepresentation.equivOfIso
    ((fieldMonodromyFunctor ℓ (LaurentSeries k) (SeparableClosure (LaurentSeries k))).mapIso
      (ObjectProperty.isoMk _
        ((adicUpperStarComp ℓ (endCompletionMap k) (puncturedEndToGm k .zero)).app F.obj))))

end Embedding

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor at the origin of a lisse sheaf on `𝔾_m`** (`OriginLisseSwanStatement`). -/
theorem originLisseSwan : OriginLisseSwanStatement.{u} := by
  intro k _ _ ℓ _ _ F
  obtain ⟨h0, -, -, -⟩ := fourierLineFinitePoints k
  rw [fourierPoint_zero] at h0 ⊢
  have hfin : originPoint k ∈ (fourierLine k).left.finitePoints := h0
  obtain ⟨W, hW, hor, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (fourierLine k).left) (U := ⊤) (x := originPoint k) trivial
  have : Nonempty W := ⟨⟨_, hor⟩⟩
  have : IsDedekindDomain Γ((fourierLine k).left, W) :=
    isDedekindDomain_of_smoothOfRelativeDimension_one (fourierLine k) hW
  have hp := primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one (fourierLine k) hfin hW hor
  have := functionField_isFractionRing_of_isAffineOpen (fourierLine k).left W hW
  have := hW.isMaximal_primeIdealOf ⟨_, hfin⟩ hor
  have hker : RingHom.ker (algebraMap Γ((fourierLine k).left, W)
      (integralClosure Γ((fourierLine k).left, W)
        (SeparableClosure (fourierLine k).left.functionField))) ≤
        (hW.primeIdealOf ⟨_, hor⟩).asIdeal := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 : algebraMap Γ((fourierLine k).left, W)
        (SeparableClosure (fourierLine k).left.functionField) x = 0 := by
      rw [IsScalarTower.algebraMap_apply Γ((fourierLine k).left, W)
        (integralClosure Γ((fourierLine k).left, W)
          (SeparableClosure (fourierLine k).left.functionField)), hx, map_zero]
    rw [IsScalarTower.algebraMap_apply Γ((fourierLine k).left, W)
      (fourierLine k).left.functionField, map_eq_zero_iff _
      (algebraMap (fourierLine k).left.functionField
        (SeparableClosure (fourierLine k).left.functionField)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective Γ((fourierLine k).left, W)
        (fourierLine k).left.functionField)] at h1
    rw [h1]
    exact Ideal.zero_mem _
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure Γ((fourierLine k).left, W)
      (SeparableClosure (fourierLine k).left.functionField)) _ hker
  have := hQmax.isPrime
  let j : (fourierLine k).left.functionField →+* LaurentSeries k := originLaurentHom k
  have hd : DenseRange j := denseRange_originLaurentHom k
  have hval : ∀ r : Γ((fourierLine k).left, W),
      Valued.v (j (algebraMap _ (fourierLine k).left.functionField r)) ≤ (1 : ℤᵐ⁰) ∧
        (Valued.v (j (algebraMap _ (fourierLine k).left.functionField r)) <
          (1 : ℤᵐ⁰) ↔ r ∈ (hW.primeIdealOf ⟨_, hor⟩).asIdeal) :=
    @valued_v_originLaurentHom_section k _ W ⟨⟨_, hor⟩⟩ hW hor
  obtain ⟨ι₀, ι, φ, hd₀, hι, hφ, hint, hj⟩ := exists_placeCompletion_of_embedding
    (R := Γ((fourierLine k).left, W)) (K := (fourierLine k).left.functionField)
    (Ω := SeparableClosure (fourierLine k).left.functionField) _ hp j hd hval Q hQ
  let D : PlaceCompletionDatum (fourierLine k).left W Q :=
    ⟨k, ι₀, ι, φ, hd₀, hι, hφ, hint⟩
  let c : PointCompletionChoice (fourierLine k).left (originPoint k) :=
    ⟨W, hW, hor, Q, hQmax, hQ, D⟩
  obtain ⟨-, -, hpt⟩ := localTermsStatement k ℓ (fourierLine k)
  refine ((@hpt (gmOpen k) (gmOpen_nonempty_points k) F _ hfin).2 c).trans ?_
  refine (@completionSwan_eq_ladicSwan_laurentPoint _ _ _ c.nonempty _ (gmOpen k)
    (gmOpen_nonempty_points k) ℓ _ F c.datum).trans ?_
  refine ladicSwan_upperStar_originLaurentPoint ℓ F _ ?_
  exact (cancel_mono (gmOpen k).ι).1
    ((@PlaceCompletionDatum.laurentPoint_ι _ _ _ _ _ D (gmOpen k) (gmOpen_nonempty_points k)).trans
      ((@specMap_comp_fromSpecStalk_genericPoint_origin _ _ W ⟨⟨_, hor⟩⟩ _ ι₀ hj).trans
        (Category.assoc _ _ _).symm))

end Langlands.Henniart.Laumon
