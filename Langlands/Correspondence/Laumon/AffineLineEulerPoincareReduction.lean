import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs
import Langlands.Correspondence.Laumon.OpenImmersionFunctionField
import Langlands.Correspondence.Laumon.CurveConstantEulerCharacteristicProof
import Langlands.Correspondence.Laumon.CompactSupportOpenImmersion
import Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.PointSwanInvariance
import Langlands.Correspondence.Laumon.ZeroExtensionWeilStalk
import WeilConjectures.AlgebraicGeometry.ProjectiveLineGenusZero
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-!
# The reduction of the Grothendieck–Ogg–Shafarevich formula on the affine line

This module proves `Langlands.Henniart.Laumon.AffineLineEulerPoincareReductionStatement`: the
ℓ-adic Grothendieck–Ogg–Shafarevich formula `AdicEulerPoincareStatement`, the local terms
`LocalTermsStatement`, the locality of Swan conductors `OpenImmersionSheafSwanStatement` and the
Swan conductor at `∞` `InfinitySheafSwanStatement` imply the formula on the affine line
`AffineLineEulerPoincareStatement` (Laumon 1987, (2.2.1.2), p. 156, applied to the extension by
zero to `ℙ¹`, as in the proof of (2.3.1.1), pp. 158–159).

For a complex `K` on `A = fourierLine k`, let `L = j_!K` be its extension by zero along the
affine chart `j = fourierDualChart k : A → P = fourierDualCompletion k`. The formula for `L` on
the proper curve `P` becomes the formula for `K` on `A` term by term:

* `P` is smooth, proper and geometrically connected of genus `0` over any field
  (`fourierDualCompletion_genus`), so `χ_c(P_k̄, ℚ̄_ℓ) = 2`
  (`compactEulerCharacteristic_fourierDualCompletion_unit`);
* `χ_c(P_k̄, L) = χ_c(A_k̄, K)` and `r(L) = r(K)` (`genericRank_openImmersionLowerShriek`, through
  the generic geometric stalk along an open immersion, `genericStalkOpenImmersionIso`, and
  `j^*j_!K ≅ K`, `openImmersionLowerShriekRestrictionIso`);
* at a closed point `y` of `A`: `deg j(y) = deg y`, `r_{j(y)}(L) = r_y(K)`
  (`stalkRank_openImmersionLowerShriek_map`) and `s_{j(y)}(L) = s_y(K)`
  (`localSwanTerm_openImmersionLowerShriek_map`, from `OpenImmersionSheafSwanStatement`);
* at `∞`: `deg ∞ = 1`, `r_∞(L) = 0` (`stalkRank_openImmersionLowerShriek_eq_zero_of_not_mem_range`)
  and `s_∞(L) = infinitySwan k ℓ K` (`localSwanTerm_fourierDualInfinity`, from
  `InfinitySheafSwanStatement`);
* the closed points of `P` are `∞` and the images of the closed points of `A`
  (`univ_finitePoints_fourierDualCompletion`), so a finitely supported sum over them splits
  (`finsum_finitePoints_fourierDualCompletion`).

Then `χ_c(A_k̄, K) = 2 r(K) - Σ_y deg(y) a_y(K) - (r(K) + s_∞(K))`, which is the target
(`affineLineEulerPoincareReduction`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section ProjectiveLine

variable (k : Type u) [Field k]

/-- The structure morphism of `P = fourierDualCompletion k` is that of `ℙ¹_k`. -/
theorem fourierDualCompletion_hom :
    (fourierDualCompletion k).hom = ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) :=
  Category.comp_id _

/-- `P = ℙ¹_k` is smooth of relative dimension `1` over `k`. -/
instance : SmoothOfRelativeDimension 1 (fourierDualCompletion k).hom := by
  change SmoothOfRelativeDimension 1 (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) ≫ 𝟙 _)
  rw [Category.comp_id]; infer_instance

/-- `P = ℙ¹_k` is proper over `k`. -/
instance : IsProper (fourierDualCompletion k).hom := by
  change IsProper (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) ≫ 𝟙 _)
  rw [Category.comp_id]; infer_instance

/-- `P = ℙ¹_k` is geometrically connected over `k`. -/
instance : GeometricallyConnected (fourierDualCompletion k).hom := by
  change GeometricallyConnected (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) ≫ 𝟙 _)
  rw [Category.comp_id]; infer_instance

/-- **`ℙ¹_k` has genus `0`** over any field `k`: its sheaf of relative differentials is
isomorphic to the twist `𝒪(-2)`, which has no nonzero global sections. -/
theorem fourierDualCompletion_genus : (fourierDualCompletion k).hom.genus = 0 := by
  change (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) ≫ 𝟙 _).genus = 0
  rw [Category.comp_id]
  obtain ⟨e⟩ := ProjectiveLine.nonempty_relativeDifferentials_iso_twist k
  have : Subsingleton ((ProjectiveSpace.twist (ULift.{u} (Fin 2)) (Spec (.of k)) (-2)).H 0) :=
    ProjectiveLine.subsingleton_H_zero_twist_of_neg k (-2) (by decide)
  have : Subsingleton
      ((ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)).relativeDifferentials.H 0) :=
    Scheme.Modules.subsingleton_H_of_iso e.symm 0
  rw [Scheme.Hom.genus_eq_finrankH_zero, Scheme.Modules.finrankH]
  exact Module.finrank_zero_of_subsingleton

/-- `χ_c(P_k̄, ℚ̄_ℓ) = 2 - 2g = 2` for the projective line `P` over a finite field. -/
theorem compactEulerCharacteristic_fourierDualCompletion_unit [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] :
    compactEulerCharacteristic k ℓ (fourierDualCompletion k)
      (𝟙_ (Dᵇc((fourierDualCompletion k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) = 2 := by
  rw [(curveConstantEulerCharacteristic k (fourierDualCompletion k)).2 ℓ |>.2,
    fourierDualCompletion_genus]
  simp

end ProjectiveLine

section Swan

variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Scheme.{u}} [IsIntegral C]

/-- **The Swan conductor of a sheaf is invariant under isomorphism.** -/
theorem sheafSwan_eq_of_iso {F G : AdicSheaf ℓ C} (e : F ≅ G) (z : C) :
    sheafSwan C ℓ F z = sheafSwan C ℓ G z := by
  by_cases h : ∃ U : C.Opens, Nonempty U ∧ IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F)
  · obtain ⟨U, hU, hF⟩ := h
    have hG : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj G) := hF.of_iso (((U.ι)^*ᵃ[ℓ]).mapIso e)
    rw [sheafSwan_eq_lissePointSwan F U hF, sheafSwan_eq_lissePointSwan G U hG]
    exact lissePointSwan_eq_of_iso (ObjectProperty.isoMk _ (((U.ι)^*ᵃ[ℓ]).mapIso e)) z
  · have h' : ¬ ∃ U : C.Opens, Nonempty U ∧ IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj G) := by
      rintro ⟨U, hU, hG⟩
      exact h ⟨U, hU, hG.of_iso (((U.ι)^*ᵃ[ℓ]).mapIso e).symm⟩
    unfold sheafSwan
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

end Swan

section CohomologySheaf

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Isomorphic complexes have isomorphic cohomology sheaves. -/
def curveCohomologySheafMapIso {Z : Scheme.{u}} {K K' : Dᵇc(Z)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (e : K ≅ K') (n : ℤ) : curveCohomologySheaf ℓ Z K n ≅ curveCohomologySheaf ℓ Z K' n :=
  (adicSheafEquivCondensedMod ℓ Z).inverse.mapIso
    ((DerivedCategory.homologyFunctor _ n).mapIso ((boundedConstructible _).ι.mapIso e))

end CohomologySheaf

section InfinitySwan

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The Swan conductor of the local monodromy at `∞` is invariant under isomorphism** of
complexes on `A`. -/
theorem ladicSwan_infinityMonodromy_eq_of_iso
    {K K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧} (e : K ≅ K') (n : ℤ) :
    ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ K n) =
      ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ K' n) := by
  let E : infinityEndSheaf k ℓ K n ≅ infinityEndSheaf k ℓ K' n :=
    ((puncturedEndToLine k .infinity)^*ᵃ[ℓ]).mapIso (curveCohomologySheafMapIso ℓ e n)
  unfold infinityMonodromy
  by_cases h : IsAdicLisseSheaf (infinityEndSheaf k ℓ K n)
  · have h' : IsAdicLisseSheaf (infinityEndSheaf k ℓ K' n) := h.of_iso E
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    exact ladicSwan_eq_of_equiv _ (FiniteRepresentation.restrictEquiv _
      (FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ _ _).mapIso
        (ObjectProperty.isoMk _ E))))
  · have h' : ¬ IsAdicLisseSheaf (infinityEndSheaf k ℓ K' n) := fun h' ↦ h (h'.of_iso E.symm)
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

/-- The signed Swan conductor at `∞` is invariant under isomorphism of complexes on `A`. -/
theorem infinitySwan_eq_of_iso
    {K K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧} (e : K ≅ K') :
    infinitySwan k ℓ K = infinitySwan k ℓ K' :=
  finsum_congr fun n ↦ by rw [ladicSwan_infinityMonodromy_eq_of_iso k ℓ e n]

end InfinitySwan

section OpenImmersion

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (j : Y ⟶ X) [IsOpenImmersion j.left]

/-- `j^* j_! K ≅ K` for the extension by zero along an open immersion `j`: the inverse of the
unit of `j_! ⊣ j^*`. -/
def openImmersionLowerShriekRestrictionIso (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j).obj
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj
          K) ≅ K :=
  (asIso (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
    (Profinite.padicAlgClRingObj ℓ) ℓ j).unit).symm.app K

/-- `j^* 𝓗ⁿ(j_! K) ≅ 𝓗ⁿ(K)` for the extension by zero along an open immersion `j`. -/
def curveCohomologySheafLowerShriekRestrictionIso
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    (j.left)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
        n) ≅
      curveCohomologySheaf ℓ Y.left K n :=
  curveCohomologySheafUpperStarIso ℓ j _ n ≪≫
    curveCohomologySheafMapIso ℓ (openImmersionLowerShriekRestrictionIso ℓ j K) n

variable [IsIntegral X.left] [IsIntegral Y.left]

/-- **The generic rank of an extension by zero** along an open immersion of integral schemes:
`r(j_! K) = r(K)`. -/
theorem genericRank_openImmersionLowerShriek (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    genericRank ℓ X.left
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj
          K) =
      genericRank ℓ Y.left K :=
  finsum_congr fun i ↦ by
    rw [← finrank_genericStalk_openImmersion j.left ℓ,
      finrank_genericStalk_eq_of_iso ℓ (curveCohomologySheafLowerShriekRestrictionIso ℓ j K i)]

end OpenImmersion

section StalkRank

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]

/-- The signed stalk rank of an extension by zero along a quasi-compact open immersion `j`
vanishes at a closed point outside the image of `j`. -/
theorem stalkRank_openImmersionLowerShriek_eq_zero_of_not_mem_range
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : X.left.finitePoints)
    (hz : z.1 ∉ Set.range j.left.base) :
    stalkRank k ℓ X
      ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
        z = 0 := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have hdim : ∀ i : ℤ, stalkDimension k ℓ X
      ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
        i z = 0 := by
    intro i
    have h := subsingleton_stalk_homologySheaf_derivedLowerShriek j.left
      ((weilRealization k ℓ Y).obj K) i z hz
    let e := (WeilComplex.homologySheaf i).mapIso
      (eqToIso (Functor.comp_obj _ _ K).symm ≪≫ (weilRealizationOpenImmersionIso ℓ j).app K ≪≫
        eqToIso (Functor.comp_obj _ _ K))
    have h' := @Equiv.subsingleton _ _ (WeilSheaf.stalkAtLinearEquivOfIso _ _
      (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
        (X.left ↘ Spec (.of k)) z) e).toEquiv h
    have key : ∀ (M : Type (u + 1)) [AddCommGroup M] [Module (PadicAlgCl ℓ) M], Subsingleton M →
        Module.finrank (PadicAlgCl ℓ) M = 0 := fun _ _ _ _ ↦ Module.finrank_zero_of_subsingleton
    exact key _ h'
  simp [stalkRank, hdim]

/-- **Degree-weighted stalk ranks of an extension by zero** along a quasi-compact open immersion
`j : Y → X`: `deg x · r_x(j_!K) = Σ_{y ↦ x} deg y · r_y(K)` at a closed point `x` of `X`. -/
theorem degreeOver_mul_stalkRank_openImmersionLowerShriek
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (x : X.left.finitePoints) :
    (X.hom.degreeOver x.1 : ℤ) * stalkRank k ℓ X
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
          x =
      ∑ᶠ (y : Y.left.finitePoints) (_ : j.left y.1 = x.1),
        (Y.hom.degreeOver y.1 : ℤ) * stalkRank k ℓ Y K y := by
  let : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  let : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  let : QuasiSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated X.hom)
  let E₁ := eqToIso (Functor.comp_obj _ _ K).symm ≪≫ (weilRealizationOpenImmersionIso ℓ j).app K ≪≫
    eqToIso (Functor.comp_obj _ _ K)
  have h : stalkRank k ℓ X
      ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K) x =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank (PadicAlgCl ℓ)
        (((WeilComplex.homologySheaf i).obj ((WeilComplex.derivedLowerShriek k ℓ j.left).obj
          ((weilRealization k ℓ Y).obj K))).stalk x).carrier : ℤ) :=
    finsum_congr fun i ↦ by
      rw [stalkDimension, WeilSheaf.finrank_stalk_congr ((WeilComplex.homologySheaf i).mapIso E₁)]
  rw [h]
  exact WeilComplex.degreeOver_mul_stalkEuler_derivedLowerShriek j.left _ x

/-- **Stalk ranks of an extension by zero on the open**: `r_{j(y)}(j_!K) = r_y(K)` at a closed
point `y` of `Y`. -/
theorem stalkRank_openImmersionLowerShriek_map
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (y : Y.left.finitePoints) :
    stalkRank k ℓ X
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
        ⟨j.left y.1, Scheme.Hom.map_mem_finitePoints j.left y.2⟩ =
      stalkRank k ℓ Y K y := by
  have h := degreeOver_mul_stalkRank_openImmersionLowerShriek ℓ j K
    ⟨j.left y.1, Scheme.Hom.map_mem_finitePoints j.left y.2⟩
  have hsum : (∑ᶠ (y' : Y.left.finitePoints) (_ : j.left y'.1 = j.left y.1),
      (Y.hom.degreeOver y'.1 : ℤ) * stalkRank k ℓ Y K y') =
      (Y.hom.degreeOver y.1 : ℤ) * stalkRank k ℓ Y K y := by
    classical
    rw [finsum_eq_single _ y]
    · rw [finsum_eq_if, ite_eq_left rfl]
    · intro y' hy'
      have hne : j.left y'.1 ≠ j.left y.1 := fun h ↦
        hy' (Subtype.ext (j.left.isOpenEmbedding.injective h))
      rw [finsum_eq_if, ite_eq_right hne]
  have hdeg : X.hom.degreeOver (j.left y.1) = Y.hom.degreeOver y.1 := by
    have := Scheme.Hom.degreeOver_comp_of_isIso j.left X.hom y.1
    rw [Over.w j] at this
    exact this.symm
  dsimp only at h
  rw [hsum, hdeg] at h
  exact mul_left_cancel₀ (by exact_mod_cast Scheme.Hom.degreeOver_ne_zero _ y.2) h

end StalkRank

section SwanTerm

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [IsIntegral X.left]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] [IsIntegral Y.left]
  (j : Y ⟶ X) [IsOpenImmersion j.left]

/-- **Swan terms of an extension by zero on the open**, from the locality of Swan conductors
`OpenImmersionSheafSwanStatement`: `s_{j(y)}(j_!K) = s_y(K)` at a closed point `y` of `Y`. -/
theorem localSwanTerm_openImmersionLowerShriek_map (hOI : OpenImmersionSheafSwanStatement.{u})
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (y : Y.left.finitePoints) :
    localSwanTerm X.left ℓ
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
        (j.left y.1) =
      localSwanTerm Y.left ℓ K y.1 :=
  finsum_congr fun i ↦ by
    rw [← hOI k ℓ X Y.left j.left _ y.1 y.2,
      sheafSwan_eq_of_iso (curveCohomologySheafLowerShriekRestrictionIso ℓ j K i)]

end SwanTerm

section Reduction

variable (k : Type u) [Field k] [Fintype k]

/-- The affine chart `A → P` is quasi-compact, `A` being noetherian. -/
instance : QuasiCompact (fourierDualChart k).left := by
  have : IsLocallyNoetherian (fourierLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (fourierLine k).hom
  have : CompactSpace (fourierLine k).left :=
    QuasiCompact.compactSpace_of_compactSpace (fourierLine k).hom
  have : IsNoetherian (fourierLine k).left := {}
  exact quasiCompact_of_noetherianSpace_source _

omit [Fintype k] in
/-- The point `∞` is a section of `P → Spec k`. -/
theorem fourierDualInfinity_comp_hom :
    ProjectiveLine.infinity (Spec (.of k)) ≫ (fourierDualCompletion k).hom = 𝟙 _ := by
  rw [fourierDualCompletion_hom]
  exact ProjectiveLine.infinity_over

/-- The point `∞` of `P` is a closed point. -/
theorem fourierDualInfinity_mem_finitePoints :
    fourierDualInfinity k ∈ (fourierDualCompletion k).left.finitePoints :=
  Scheme.Hom.mem_finitePoints_of_comp_eq_id (fourierDualCompletion k).hom
    (ProjectiveLine.infinity (Spec (.of k))) (fourierDualInfinity_comp_hom k)
    (IsLocalRing.closedPoint k)

omit [Fintype k] in
/-- The point `∞` of `P` has degree `1` over `k`. -/
theorem degreeOver_fourierDualInfinity :
    (fourierDualCompletion k).hom.degreeOver (fourierDualInfinity k) = 1 :=
  Scheme.Hom.degreeOver_eq_one_of_comp_eq_id (fourierDualCompletion k).hom
    (ProjectiveLine.infinity (Spec (.of k))) (fourierDualInfinity_comp_hom k)
    (IsLocalRing.closedPoint k)

/-- The point `∞` as a closed point of `P`. -/
def fourierDualInfinityPoint : (fourierDualCompletion k).left.finitePoints :=
  ⟨fourierDualInfinity k, fourierDualInfinity_mem_finitePoints k⟩

/-- The closed points of `A` as closed points of `P`, through the affine chart. -/
def fourierDualChartPoint (x : (fourierLine k).left.finitePoints) :
    (fourierDualCompletion k).left.finitePoints :=
  ⟨(fourierDualChart k).left x.1, Scheme.Hom.map_mem_finitePoints _ x.2⟩

omit [Fintype k] in
/-- Distinct closed points of `A` have distinct images in `P`. -/
theorem fourierDualChartPoint_injective : Function.Injective (fourierDualChartPoint k) := by
  intro x y h
  have h' := congrArg Subtype.val h
  exact Subtype.ext ((fourierDualChart k).left.isOpenEmbedding.injective h')

omit [Fintype k] in
/-- The complement in `P` of the image of the affine chart is the point `∞`. -/
theorem compl_range_fourierDualChart :
    (Set.range (fourierDualChart k).left.base)ᶜ = {fourierDualInfinity k} := by
  rw [← Scheme.Hom.coe_opensRange]
  exact ProjectiveLine.compl_opensRange_affineChart_eq_singleton k

/-- The closed points of `P` are `∞` and the images of the closed points of `A`. -/
theorem univ_finitePoints_fourierDualCompletion :
    (Set.univ : Set (fourierDualCompletion k).left.finitePoints) =
      insert (fourierDualInfinityPoint k) (Set.range (fourierDualChartPoint k)) := by
  refine (Set.eq_univ_of_forall fun z ↦ ?_).symm
  by_cases h : z.1 ∈ Set.range (fourierDualChart k).left.base
  · obtain ⟨x, hx⟩ := h
    have hx' : x ∈ (fourierLine k).left.finitePoints := by
      rw [← Scheme.Hom.mem_finitePoints_iff_of_isIso (fourierDualChart k).left x, hx]
      exact z.2
    exact Or.inr ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  · have : z.1 ∈ (Set.range (fourierDualChart k).left.base)ᶜ := h
    rw [compl_range_fourierDualChart] at this
    exact Or.inl (Subtype.ext this)

/-- The point `∞` is not the image of a closed point of `A`. -/
theorem fourierDualInfinityPoint_not_mem_range :
    fourierDualInfinityPoint k ∉ Set.range (fourierDualChartPoint k) := by
  rintro ⟨x, hx⟩
  have h : fourierDualInfinity k ∈ (Set.range (fourierDualChart k).left.base)ᶜ := by
    rw [compl_range_fourierDualChart]; rfl
  exact h ⟨x.1, congrArg Subtype.val hx⟩

/-- **A finitely supported sum over the closed points of `P`** splits into the term at `∞` and
the sum over the closed points of `A`. -/
theorem finsum_finitePoints_fourierDualCompletion {M : Type*} [AddCommMonoid M]
    (g : (fourierDualCompletion k).left.finitePoints → M) (hg : (Function.support g).Finite) :
    ∑ᶠ z, g z = g (fourierDualInfinityPoint k) + ∑ᶠ x, g (fourierDualChartPoint k x) := by
  rw [← finsum_mem_univ, univ_finitePoints_fourierDualCompletion,
    finsum_mem_insert' _ (fourierDualInfinityPoint_not_mem_range k)
      (hg.subset Set.inter_subset_right),
    finsum_mem_range (fourierDualChartPoint_injective k)]

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **The Swan term at `∞` of `j_!K`**, from `InfinitySheafSwanStatement`:
`s_∞(j_!K) = infinitySwan k ℓ K`. -/
theorem localSwanTerm_fourierDualInfinity [Fact (ringChar k).Prime]
    (hInf : InfinitySheafSwanStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    localSwanTerm (fourierDualCompletion k).left ℓ
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierDualChart k)).obj K) (fourierDualInfinity k) =
      infinitySwan k ℓ K :=
  finsum_congr fun n ↦ by
    rw [hInf k ℓ _ n, ladicSwan_infinityMonodromy_eq_of_iso k ℓ
      (openImmersionLowerShriekRestrictionIso ℓ (fourierDualChart k) K) n]

end Reduction

/-- **The Grothendieck–Ogg–Shafarevich formula on the affine line from its inputs.** -/
theorem affineLineEulerPoincareReduction : AffineLineEulerPoincareReductionStatement.{u} := by
  intro hEP hLT hOI hInf k _ _ ℓ _ _ K
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  set L := (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
    (fourierDualChart k)).obj K with hL
  have h1 := (hEP k ℓ (fourierDualCompletion k)).2 L
  have hfin := ((hLT k ℓ (fourierDualCompletion k)).2.1 L).2.2.2.2.2.2.2
  rw [finsum_finitePoints_fourierDualCompletion k _ (hfin.subset fun z hz ↦ by
      simp only [Function.mem_support] at hz
      exact right_ne_zero_of_mul hz)] at h1
  have hχ : compactEulerCharacteristic k ℓ (fourierDualCompletion k) L =
      compactEulerCharacteristic k ℓ (fourierLine k) K :=
    compactEulerCharacteristic_openImmersionLowerShriek k ℓ (fourierDualChart k) K
  have hr : genericRank ℓ (fourierDualCompletion k).left L = genericRank ℓ (fourierLine k).left K :=
    genericRank_openImmersionLowerShriek ℓ (fourierDualChart k) K
  have hinf : ((fourierDualCompletion k).hom.degreeOver (fourierDualInfinityPoint k).1 : ℝ) *
      totalConductor k ℓ (fourierDualCompletion k) L (fourierDualInfinityPoint k) =
      genericRank ℓ (fourierLine k).left K + infinitySwan k ℓ K := by
    have hs := stalkRank_openImmersionLowerShriek_eq_zero_of_not_mem_range ℓ (fourierDualChart k) K
      (fourierDualInfinityPoint k) fun h ↦
        fourierDualInfinityPoint_not_mem_range k ⟨⟨h.choose, ?_⟩, Subtype.ext h.choose_spec⟩
    · simp only [fourierDualInfinityPoint, degreeOver_fourierDualInfinity, totalConductor]
      rw [hr, localSwanTerm_fourierDualInfinity k ℓ hInf K]
      simp only [fourierDualInfinityPoint] at hs
      rw [hs]
      simp
    · rw [← Scheme.Hom.mem_finitePoints_iff_of_isIso (fourierDualChart k).left, h.choose_spec]
      exact fourierDualInfinity_mem_finitePoints k
  have hx : ∀ x : (fourierLine k).left.finitePoints,
      ((fourierDualCompletion k).hom.degreeOver (fourierDualChartPoint k x).1 : ℝ) *
        totalConductor k ℓ (fourierDualCompletion k) L (fourierDualChartPoint k x) =
      ((fourierLine k).hom.degreeOver x.1 : ℝ) * totalConductor k ℓ (fourierLine k) K x := by
    intro x
    have hdeg : (fourierDualCompletion k).hom.degreeOver ((fourierDualChart k).left x.1) =
        (fourierLine k).hom.degreeOver x.1 := by
      have := Scheme.Hom.degreeOver_comp_of_isIso (fourierDualChart k).left
        (fourierDualCompletion k).hom x.1
      rw [Over.w (fourierDualChart k)] at this
      exact this.symm
    simp only [fourierDualChartPoint, totalConductor]
    rw [hdeg, hr, stalkRank_openImmersionLowerShriek_map ℓ (fourierDualChart k) K x,
      localSwanTerm_openImmersionLowerShriek_map ℓ (fourierDualChart k) hOI K x]
  rw [hinf, finsum_congr hx, hχ, hr, compactEulerCharacteristic_fourierDualCompletion_unit] at h1
  rw [h1]
  push_cast
  ring

end Langlands.Henniart.Laumon
