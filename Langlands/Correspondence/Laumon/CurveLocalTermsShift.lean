import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import Langlands.Correspondence.Laumon.SlopesProof

/-!
# Local terms of a shifted complex

The local terms of the module `Langlands.Correspondence.Laumon.EulerPoincare` change sign under
an odd shift. For a complex `K` and `n : ℤ`:

* `curveCohomologySheafShiftIso`: `𝓗ᵃ(K[n]) ≅ 𝓗ⁿ⁺ᵃ(K)`;
* `genericRank_shift`, `stalkRank_shift`: `r(K[n]) = (-1)ⁿ r(K)` and `r_z(K[n]) = (-1)ⁿ r_z(K)`;
* `localSwanTerm_shift`, `totalConductor_shift`: given `LocalTermsStatement`,
  `s_z(K[n]) = (-1)ⁿ s_z(K)` and `a_z(K[n]) = (-1)ⁿ a_z(K)`.

The Swan term `sheafSwan` of a sheaf is defined with a chosen dense open on which the sheaf is
lisse, so its invariance under isomorphism (`sheafSwan_congr_of_localTerms`) uses the clause of
`LocalTermsStatement` that every such open gives the same value. Along the way the module proves
that `ladicSwan`, the dimensions of the slope summands and `lissePointSwan` depend only on the
isomorphism class.
-/

noncomputable section

universe u uK uΩ uH uV

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Signs

/-- Reindexing a signed sum over the degrees by `i ↦ n + i` multiplies it by `(-1)ⁿ`. -/
theorem finsum_negOnePow_mul_add_int (f : ℤ → ℤ) (n : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * f (n + i) =
      (n.negOnePow : ℤ) * ∑ᶠ j : ℤ, (j.negOnePow : ℤ) * f j := by
  have ha : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [mul_finsum]
  symm
  rw [← finsum_comp_equiv (Equiv.addLeft n)]
  refine finsum_congr fun i => ?_
  simp only [Equiv.coe_addLeft]
  rw [Int.negOnePow_add, Units.val_mul]
  linear_combination ((i.negOnePow : ℤ) * f (n + i)) * ha

/-- Reindexing a real signed sum over the degrees by `i ↦ n + i` multiplies it by `(-1)ⁿ`. -/
theorem finsum_negOnePow_mul_add_real (f : ℤ → ℝ) (n : ℤ) :
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : ℝ) * f (n + i) =
      ((n.negOnePow : ℤ) : ℝ) * ∑ᶠ j : ℤ, ((j.negOnePow : ℤ) : ℝ) * f j := by
  have ha : ((n.negOnePow : ℤ) : ℝ) * ((n.negOnePow : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [mul_finsum]
  symm
  rw [← finsum_comp_equiv (Equiv.addLeft n)]
  refine finsum_congr fun i => ?_
  simp only [Equiv.coe_addLeft]
  rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  linear_combination (((i.negOnePow : ℤ) : ℝ) * f (n + i)) * ha

end Signs

section Slopes

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- A slope summand of `A` has at most the dimension of the same slope summand of an isomorphic
representation `B`. -/
theorem finrank_slopeSummand_le_of_iso {A B : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (e : A ≅ B) (μ : ℝ) :
    Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) ≤
      Module.finrank (PadicAlgCl ℓ) (slopeSummand f B μ) := by
  let E := FiniteRepresentation.equivOfIso e
  rw [← LinearEquiv.finrank_map_eq E.toLinearEquiv]
  exact Submodule.finrank_mono (slopeSummand_map_le f E.toIntertwiningMap μ)

/-- Isomorphic representations have slope summands of the same dimensions. -/
theorem finrank_slopeSummand_congr {A B : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (e : A ≅ B) (μ : ℝ) :
    Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) =
      Module.finrank (PadicAlgCl ℓ) (slopeSummand f B μ) :=
  le_antisymm (finrank_slopeSummand_le_of_iso f e μ) (finrank_slopeSummand_le_of_iso f e.symm μ)

/-- Isomorphic representations have the same Swan conductor. -/
theorem ladicSwan_congr {A B : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H} (e : A ≅ B) :
    ladicSwan f A = ladicSwan f B := by
  unfold ladicSwan
  exact finsum_congr fun μ => by rw [finrank_slopeSummand_congr f e μ]

end Slopes

section Lisse

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The pullback of an isomorphism of lisse sheaves. -/
def lisseUpperStarIso {Y Z : Scheme.{u}} (g : Z ⟶ Y) {F G : ProEtale.LisseSheaf ℓ Y}
    (e : F ≅ G) : F.upperStar ℓ g ≅ G.upperStar ℓ g :=
  ObjectProperty.isoMk _ ((g)^*ᵃ[ℓ].mapIso ((ObjectProperty.ι _).mapIso e))

/-- The Swan conductor of a lisse sheaf at a point depends only on its isomorphism class. -/
theorem lissePointSwan_congr (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U]
    {F G : ProEtale.LisseSheaf ℓ U} (e : F ≅ G) (z : C) :
    lissePointSwan C ℓ U F z = lissePointSwan C ℓ U G z := by
  unfold lissePointSwan
  split_ifs with h
  · unfold completionSwan
    exact ladicSwan_congr _ ((fieldMonodromyFunctor ℓ _ _).mapIso (lisseUpperStarIso ℓ _ e))
  · rfl

end Lisse

section Shift

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The cohomology sheaves of a shifted complex: `𝓗ᵃ(K[n]) ≅ 𝓗ᵃ'(K)` for `n + a = a'`. -/
def curveCohomologySheafShiftIso (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n a a' : ℤ)
    (h : n + a = a') :
    curveCohomologySheaf ℓ X ((shiftFunctor _ n).obj K) a ≅ curveCohomologySheaf ℓ X K a' :=
  (ProEtale.adicSheafEquivCondensedMod ℓ X).inverse.mapIso
    ((DerivedCategory.homologyFunctor _ a).mapIso
        (((boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)).ι.commShiftIso
          n).app K) ≪≫
      ((DerivedCategory.homologyFunctor _ 0).shiftIso n a a' h).app K.obj)

variable [IsIntegral X]

/-- Isomorphic sheaves have generic stalks of the same dimension. -/
theorem finrank_genericStalk_congr {F G : ProEtale.AdicSheaf ℓ X} (e : F ≅ G) :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X F) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X G) :=
  ((WeilCoefficients.toModuleCat ℓ).mapIso
    ((ProEtale.stalkFunctor ℓ (genericGeometricPoint X)).mapIso
      ((ProEtale.AdicSheaf.forget X).mapIso e))).toLinearEquiv.finrank_eq

/-- The generic rank of a shifted complex: `r(K[n]) = (-1)ⁿ r(K)`. -/
theorem genericRank_shift (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    genericRank ℓ X ((shiftFunctor _ n).obj K) = (n.negOnePow : ℤ) * genericRank ℓ X K := by
  unfold genericRank
  rw [finsum_congr fun i => by
    rw [finrank_genericStalk_congr ℓ X (curveCohomologySheafShiftIso ℓ X K n i (n + i) rfl)]]
  exact finsum_negOnePow_mul_add_int
    (fun j => (Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X (curveCohomologySheaf ℓ X K j)) : ℤ))
    n

end Shift

section Weil

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The stalk dimensions of a shifted complex: `dim 𝓗ⁱ(K[n])_z̄ = dim 𝓗ⁱ'(K)_z̄` for
`n + i = i'`. -/
theorem stalkDimension_shift (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n i i' : ℤ)
    (h : n + i = i') (z : X.left.finitePoints) :
    stalkDimension k ℓ X ((shiftFunctor _ n).obj K) i z = stalkDimension k ℓ X K i' z := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  obtain ⟨E⟩ := WeilSheaf.nonempty_equiv_stalk_of_iso
    ((WeilComplex.homologySheaf i).mapIso ((weilRealizationShiftIso ℓ X n).app K) ≪≫
      WeilComplex.homologySheafShiftIso _ n i i' h) z
  exact E.toLinearEquiv.finrank_eq

/-- The stalk rank of a shifted complex: `r_z(K[n]) = (-1)ⁿ r_z(K)`. -/
theorem stalkRank_shift (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (z : X.left.finitePoints) :
    stalkRank k ℓ X ((shiftFunctor _ n).obj K) z = (n.negOnePow : ℤ) * stalkRank k ℓ X K z := by
  unfold stalkRank
  rw [finsum_congr fun i => by rw [stalkDimension_shift k ℓ X K n i (n + i) rfl z]]
  exact finsum_negOnePow_mul_add_int (fun j => (stalkDimension k ℓ X K j z : ℤ)) n

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]

/-- Given the local terms, the Swan conductors of isomorphic cohomology sheaves agree. -/
theorem sheafSwan_congr_of_localTerms (hLT : LocalTermsStatement.{u})
    (K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i i' : ℤ)
    (e : curveCohomologySheaf ℓ X.left K i ≅ curveCohomologySheaf ℓ X.left K' i') (z : X.left) :
    sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z =
      sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K' i') z := by
  obtain ⟨-, hK, -⟩ := hLT k ℓ X
  obtain ⟨-, -, -, -, hdense, hswan, -, -⟩ := hK K
  obtain ⟨-, -, -, -, -, hswan', -, -⟩ := hK K'
  obtain ⟨U, hU, hl⟩ := hdense i
  have hl' : ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K' i')) :=
    hl.of_iso ((U.ι)^*ᵃ[ℓ].mapIso e)
  rw [hswan i U hl z, hswan' i' U hl' z]
  exact lissePointSwan_congr ℓ X.left U (ObjectProperty.isoMk _ ((U.ι)^*ᵃ[ℓ].mapIso e)) z

/-- Given the local terms, the Swan term of a shifted complex: `s_z(K[n]) = (-1)ⁿ s_z(K)`. -/
theorem localSwanTerm_shift (hLT : LocalTermsStatement.{u})
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) (z : X.left) :
    localSwanTerm X.left ℓ ((shiftFunctor _ n).obj K) z =
      ((n.negOnePow : ℤ) : ℝ) * localSwanTerm X.left ℓ K z := by
  unfold localSwanTerm
  rw [finsum_congr fun i => by
    rw [sheafSwan_congr_of_localTerms k ℓ X hLT _ K i (n + i)
      (curveCohomologySheafShiftIso ℓ X.left K n i (n + i) rfl) z]]
  exact finsum_negOnePow_mul_add_real
    (fun j => sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K j) z) n

/-- Given the local terms, the total conductor of a shifted complex:
`a_z(K[n]) = (-1)ⁿ a_z(K)`. -/
theorem totalConductor_shift (hLT : LocalTermsStatement.{u})
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) (z : X.left.finitePoints) :
    totalConductor k ℓ X ((shiftFunctor _ n).obj K) z =
      ((n.negOnePow : ℤ) : ℝ) * totalConductor k ℓ X K z := by
  unfold totalConductor
  rw [genericRank_shift, localSwanTerm_shift k ℓ X hLT, stalkRank_shift]
  push_cast
  ring

end Weil

end Langlands.Henniart.Laumon
