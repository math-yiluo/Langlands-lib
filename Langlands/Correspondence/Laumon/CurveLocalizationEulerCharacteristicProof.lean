import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.AdicEulerPoincareInputs
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.WeilOpenClosedEuler
import Langlands.Correspondence.Laumon.WeilRealizationEulerCharacteristic
import WeilConjectures.WeilSheaf.UpperStarConstant
import WeilConjectures.WeilSheaf.SmoothPurityDescentUnit
import WeilConjectures.WeilSheaf.ProperBaseChange
import WeilConjectures.ZetaFunction.TraceFormula
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.GlobalSections

/-!
# Localization of `ℓ`-adic Euler characteristics on a smooth curve

This file proves `Langlands.Henniart.Laumon.CurveLocalizationEulerCharacteristicStatement`
(`Langlands.Henniart.Laumon.curveLocalizationEulerCharacteristic`). Let `X` be a smooth
integral curve over a finite field `k`, `ℓ ≠ char k` a prime and `U ⊆ X` a nonempty open.

* `Langlands.Henniart.Laumon.compactEulerCharacteristic_eq_upperStar_add_finsum`:
  `χ_c(X_k̄, K) = χ_c(U_k̄, (R K)|_U) + Σ_{z ∉ U} deg(z) · r_z(K)`, with `R K` the Weil
  realization of `K`, from
  `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_eq_add_finsum_compl`, the complement
  of `U` being finite (`finite_compl_of_smoothOfRelativeDimension_one`).
* `Langlands.Henniart.Laumon.compactEulerCharacteristic_upperStar_eq_finsum_zeroExtendedLisse`:
  when every `𝓗^i K` is lisse on `U`, `χ_c(U_k̄, (R K)|_U) = Σ_i (-1)^i χ_c(X_k̄, j_! j^* 𝓗^i K)`,
  by dévissage along the cohomology sheaves of `(R K)|_U`
  (`AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_eq_finsum_homologySheaf`).
* `Langlands.Henniart.Laumon.compactEulerCharacteristic_upperStar_unit` and
  `Langlands.Henniart.Laumon.stalkRank_unit`: for the unit `𝟙 = ℚ̄_ℓ`, the restriction of its
  Weil realization to `U` has Euler characteristic `χ_c(U_k̄, ℚ̄_ℓ)`, and `r_z(ℚ̄_ℓ) = 1`.
* `Langlands.Henniart.Laumon.finrank_genericStalk_upperStar`: the generic geometric stalk of an
  `ℓ`-adic sheaf does not change under restriction to `U`, since the generic geometric point of
  `U` followed by `U ↪ X` is the generic geometric point of `X` up to an isomorphism of spectra
  of algebraic closures of the function field (`genericGeometricPoint_comp_ι`).

This is the dévissage of Raynaud, Séminaire Bourbaki 286 (1965), §3, printed p. 133, and §4,
printed p. 136. The Euler characteristic `χ_c` is the alternating sum of the dimensions of the
compactly supported cohomology groups. The stalk term `r_z(K)` is the local integer of a complex
that Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil* (1987), (2.2.1), printed p. 155, extends to complexes by additivity; in the Library it is
`stalkRank`, `r_z(K) = Σ_i (-1)^i dim (𝓗^i(R K))_z̄`, with `R K` the Weil realization of `K`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section GenericStalk

variable {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U]

/-- The function field of an integral scheme `X` is that of a nonempty open `U ⊆ X`: the stalk
map of the open immersion `U ↪ X` at the generic point of `U`, which lies over the generic point
of `X`. -/
def functionFieldOpenIso : X.functionField ≅ (U : Scheme.{u}).functionField :=
  X.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion U.ι).symm) ≪≫
    asIso (U.ι.stalkMap (genericPoint U))

/-- An isomorphism of the algebraic closures of the function fields of `X` and of a nonempty
open `U ⊆ X`, extending `functionFieldOpenIso`. -/
def algebraicClosureFunctionFieldOpenEquiv :
    AlgebraicClosure X.functionField ≃+* AlgebraicClosure (U : Scheme.{u}).functionField :=
  IsAlgClosure.equivOfEquiv _ _ (functionFieldOpenIso U).commRingCatIsoToRingEquiv

/-- The isomorphism of the spectra of the algebraic closures of the function fields of `U` and
of `X` induced by `algebraicClosureFunctionFieldOpenEquiv`. -/
def genericGeometricPointOpenIso :
    Spec (.of (AlgebraicClosure (U : Scheme.{u}).functionField)) ≅
      Spec (.of (AlgebraicClosure X.functionField)) :=
  asIso (Spec.map (algebraicClosureFunctionFieldOpenEquiv U).toCommRingCatIso.hom)

/-- The generic geometric point of a nonempty open `U ⊆ X`, followed by the inclusion, is the
generic geometric point of `X` up to the isomorphism `genericGeometricPointOpenIso`. -/
theorem genericGeometricPoint_comp_ι :
    genericGeometricPoint U ≫ U.ι =
      (genericGeometricPointOpenIso U).hom ≫ genericGeometricPoint X := by
  have h : U.ι (genericPoint U) ⤳ genericPoint X :=
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion U.ι)).specializes
  simp only [genericGeometricPoint, genericGeometricPointOpenIso, asIso_hom, Category.assoc]
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk U.ι,
    ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext x
  exact (IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure X.functionField)
    (AlgebraicClosure (U : Scheme.{u}).functionField)
    (functionFieldOpenIso U).commRingCatIsoToRingEquiv x).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The generic geometric stalk is unchanged by restriction to a nonempty open.** For an
`ℓ`-adic sheaf `G` on `X` and a nonempty open `U ⊆ X`, `(G|_U)_η̄ ≅ G_η̄`: the stalk of `G|_U` at
the generic geometric point of `U` is the stalk of `G` at the composite with `U ↪ X`, which is
the generic geometric point of `X` precomposed with an isomorphism of spectra of algebraically
closed fields, and the global sections are unchanged by pullback along an isomorphism. -/
def genericStalkUpperStarIso (G : ProEtale.AdicSheaf ℓ X) :
    genericStalk ℓ U ((U.ι)^*ᵃ[ℓ].obj G) ≅ genericStalk ℓ X G :=
  (WeilCoefficients.toModuleCat ℓ).mapIso
    ((Sheaf.Γ _ _).mapIso
        (((ProEtale.upperStarComp _ (genericGeometricPoint U) U.ι).app
            ((ProEtale.AdicSheaf.forget X).obj G)).symm ≪≫
          eqToIso (congrArg (fun s ↦ (s)^*[WeilCoefficients.{u} ℓ].obj
            ((ProEtale.AdicSheaf.forget X).obj G)) (genericGeometricPoint_comp_ι U)) ≪≫
          (ProEtale.upperStarComp _ (genericGeometricPointOpenIso U).hom
            (genericGeometricPoint X)).app ((ProEtale.AdicSheaf.forget X).obj G)) ≪≫
      (ProEtale.globalSectionsUpperStarIso _ (genericGeometricPointOpenIso U)).app
        ((genericGeometricPoint X)^*[WeilCoefficients.{u} ℓ].obj
          ((ProEtale.AdicSheaf.forget X).obj G)))

/-- The generic rank of an `ℓ`-adic sheaf is unchanged by restriction to a nonempty open. -/
theorem finrank_genericStalk_upperStar (G : ProEtale.AdicSheaf ℓ X) :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ U ((U.ι)^*ᵃ[ℓ].obj G)) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X G) :=
  (genericStalkUpperStarIso U ℓ G).toLinearEquiv.finrank_eq

end GenericStalk

section Localization

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

attribute [local instance] instIsSeparatedLeft instLocallyOfFiniteTypeLeft instQuasiCompactLeft

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

/-- The signed stalk rank of the unit `𝟙 = ℚ̄_ℓ` is `1` at every closed point: the Weil
realization of `𝟙` is the constant Weil sheaf placed in degree `0`, whose geometric stalks are
one-dimensional. -/
theorem stalkRank_unit (z : X.left.finitePoints) :
    stalkRank k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) z = 1 := by
  let E : (weilRealization k ℓ X).obj (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) ≅
      WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k ℓ X.left) :=
    WeilComplex.finiteBaseNativeDescentUnitIso (k₀ := k) (l := ℓ) (X := X.left)
  dsimp only [stalkRank, stalkDimension]
  rw [finsum_eq_single _ 0 fun i hi ↦ ?_]
  · rw [WeilSheaf.finrank_stalk_congr ((WeilComplex.homologySheaf 0).mapIso E ≪≫
      WeilSheaf.toComplexCompHomologySheafIso.app _)]
    simp only [Int.negOnePow_zero, Units.val_one, one_mul, Nat.cast_eq_one]
    exact WeilSheaf.finrank_stalkAt_adicConstant k ℓ _ _ _
  · rw [WeilSheaf.finrank_stalk_eq_zero_of_isZero, Nat.cast_zero, mul_zero]
    exact (WeilComplex.isZero_homologySheaf_singleComplex hi _).of_iso
      ((WeilComplex.homologySheaf i).mapIso E)

/-- The restriction to a nonempty open `U` of the Weil realization of the unit `𝟙` of
`Dᵇc(X)` has the compact-support Euler characteristic `χ_c(U_k̄, ℚ̄_ℓ)`: both are the constant
Weil sheaf on `U` placed in degree `0`. -/
theorem compactEulerCharacteristic_upperStar_unit (U : X.left.Opens) :
    ((WeilComplex.upperStar (openOverHom X U).left).obj ((weilRealization k ℓ X).obj
        (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)))).compactEulerCharacteristic =
      compactEulerCharacteristic k ℓ (openOver X U)
        (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) := by
  have : IsSeparated ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (openOver X U).hom)
  have : LocallyOfFiniteType ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (openOver X U).hom)
  have : QuasiCompact ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (openOver X U).hom)
  rw [compactEulerCharacteristic_eq_weilRealization]
  exact WeilComplex.compactEulerCharacteristic_congr
    ((WeilComplex.upperStar (openOverHom X U).left).mapIso
        (WeilComplex.finiteBaseNativeDescentUnitIso (k₀ := k) (l := ℓ) (X := X.left)) ≪≫
      WeilSheaf.upperStarToComplexIso _ _ ≪≫
      WeilSheaf.toComplex.mapIso (WeilSheaf.upperStarAdicConstantIso _) ≪≫
      (WeilComplex.finiteBaseNativeDescentUnitIso (k₀ := k) (l := ℓ)
        (X := (openOver X U).left)).symm)

/-- The compact-support Euler characteristic of the restriction to an open `U` of the Weil
realization of `K`, when all cohomology sheaves of `K` are lisse on `U`, is
`Σ_i (-1)^i χ_c(X_k̄, j_!((𝓗^i K)|_U))`: dévissage along the cohomology sheaves on `U`, which are
the Weil realizations of the lisse sheaves `(𝓗^i K)|_U`, and invariance of the Euler
characteristic under extension by zero. -/
theorem compactEulerCharacteristic_upperStar_eq_finsum_zeroExtendedLisse (U : X.left.Opens)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hU : ∀ i : ℤ,
      ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) :
    ((WeilComplex.upperStar (openOverHom X U).left).obj
        ((weilRealization k ℓ X).obj K)).compactEulerCharacteristic =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        compactEulerCharacteristic k ℓ X (zeroExtendedLisse k ℓ X U ⟨_, hU i⟩) := by
  have : IsSeparated ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (openOver X U).hom)
  have : LocallyOfFiniteType ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (openOver X U).hom)
  have : QuasiCompact ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (openOver X U).hom)
  rw [WeilComplex.compactEulerCharacteristic_eq_finsum_homologySheaf]
  refine finsum_congr fun i ↦ ?_
  rw [zeroExtendedLisse, compactEulerCharacteristic_openOverLowerShriek,
    compactEulerCharacteristic_eq_weilRealization,
    WeilComplex.compactEulerCharacteristic_congr (weilRealizationLisseComplexIso X U K i (hU i))]

/-- **Localization of `χ_c` along a nonempty open of a smooth curve.** For a nonempty open `U`
of a smooth integral curve `X` over `k` and a bounded constructible complex `K` on `X`,
`χ_c(X_k̄, K) = χ_c(U_k̄, (R K)|_U) + Σ_{z ∉ U} deg(z) · r_z(K)`, where `R K` is the Weil
realization of `K`: the complement of `U` is a finite set of closed points. -/
theorem compactEulerCharacteristic_eq_upperStar_add_finsum [SmoothOfRelativeDimension 1 X.hom]
    [IsIntegral X.left] (U : X.left.Opens) [Nonempty U]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    compactEulerCharacteristic k ℓ X K =
      ((WeilComplex.upperStar (openOverHom X U).left).obj
          ((weilRealization k ℓ X).obj K)).compactEulerCharacteristic +
        ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
          (X.hom.degreeOver z.1 : ℤ) * stalkRank k ℓ X K z := by
  have : IsSeparated ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (openOver X U).hom)
  have : LocallyOfFiniteType ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (openOver X U).hom)
  have : QuasiCompact ((openOver X U).left ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (openOver X U).hom)
  have hr : Set.range (openOverHom X U).left.base = (U : Set X.left) := Scheme.Opens.range_ι U
  have hU : (Set.range (openOverHom X U).left.base)ᶜ.Finite := by
    rw [hr]
    exact finite_compl_of_smoothOfRelativeDimension_one X U
  rw [compactEulerCharacteristic_eq_weilRealization,
    WeilComplex.compactEulerCharacteristic_eq_add_finsum_compl (openOverHom X U).left hU, hr]
  rfl

end Localization

/-- **Localization of `ℓ`-adic Euler characteristics on a smooth curve over a finite field**
(`CurveLocalizationEulerCharacteristicStatement`). The finiteness of the complement of `U` is
`finite_compl_of_smoothOfRelativeDimension_one`; the formula for `ℚ̄_ℓ` is the case `K = 𝟙` of
`compactEulerCharacteristic_eq_upperStar_add_finsum`, with
`compactEulerCharacteristic_upperStar_unit` and `stalkRank_unit`. The second clause is
`finrank_genericStalk_upperStar`. In the third, a nonempty open on which every `𝓗^i K` is lisse
is `exists_isAdicLisseSheaf_curveCohomologySheaf`, and the formula combines
`compactEulerCharacteristic_eq_upperStar_add_finsum` with
`compactEulerCharacteristic_upperStar_eq_finsum_zeroExtendedLisse`. -/
theorem curveLocalizationEulerCharacteristic :
    CurveLocalizationEulerCharacteristicStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _
  refine ⟨fun U _ ↦ ⟨?_, ?_⟩, fun G U _ ↦ finrank_genericStalk_upperStar U ℓ G,
    fun K ↦ ⟨?_, fun U _ hU ↦ ?_⟩⟩
  · exact (finite_compl_of_smoothOfRelativeDimension_one X U).preimage
      Subtype.val_injective.injOn
  · rw [compactEulerCharacteristic_eq_upperStar_add_finsum X U,
      compactEulerCharacteristic_upperStar_unit X U]
    congr 1
    refine finsum_congr fun z ↦ finsum_congr fun _ ↦ ?_
    rw [stalkRank_unit, mul_one]
  · have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    have : IsNoetherian X.left := {}
    exact exists_isAdicLisseSheaf_curveCohomologySheaf ℓ X.left K
  · rw [compactEulerCharacteristic_eq_upperStar_add_finsum X U K,
      compactEulerCharacteristic_upperStar_eq_finsum_zeroExtendedLisse X U K hU]

end Langlands.Henniart.Laumon
