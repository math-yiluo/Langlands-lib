import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseTorsionModelInputs
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.GlobalSections

/-!
# Lattice reductions have the rank of the sheaf

The theorem `latticeReductionRank` proves `LatticeReductionRankStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`): if an étale sheaf `F₀` of modules over
a field `Λ` on a nonempty open `U` of an integral scheme `C` is a lattice reduction of a lisse
`ℓ`-adic sheaf `F` on `U` (`IsLatticeReduction`), then `torsionGenericRank Λ U F₀ = lisseRank ℓ U F`.

The two bases in `IsLatticeReduction` are indexed by the same `Fin n`, so the generic monodromy
`genericMonodromy C U ℓ F` of `F` and the generic Galois module `torsionGenericMonodromy Λ U F₀` of
`F₀` both have dimension `n`. It remains to identify these dimensions with the two ranks, which
are dimensions of stalks at geometric generic points:

* `finrank_torsionGenericMonodromy`: the generic Galois module of `F₀` is the fibre of the
  pullback of `F₀` to `Spec K(C)` at `Spec K(C)^sep`, that is the stalk of `F₀` at the composite
  `Spec K(C)^sep → U` (`curveGeometricGenericPoint`) whose dimension is `torsionGenericRank`;
* `finrank_genericMonodromy_eq_lisseRank`: the generic monodromy of `F` is the stalk of `F` at
  the geometric point `Spec (K(C)^sep)‾ → Spec K(C) → U`, while `lisseRank` is the dimension of
  the stalk at `genericGeometricPoint U : Spec K(U)‾ → U`, where `K(U)` is the function field of
  the scheme `U`. The two geometric points differ by an isomorphism of schemes
  `genericClosureSpecIso U : Spec (K(C)^sep)‾ ≅ Spec K(U)‾` over `U`
  (`genericClosureSpecIso_hom_comp`), built from the isomorphism `functionFieldIso U` of
  function fields and the uniqueness of algebraic closures (`genericClosureEquiv`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Torsion

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The generic Galois module `torsionGenericMonodromy Λ U F` of an étale sheaf `F` of
`Λ`-modules on `U` has dimension `torsionGenericRank Λ U F`. Its underlying module is the fibre
at the Galois point `Spec K(C)^sep → Spec K(C)` of the pullback of `F` along `curveGenericPoint`;
weil-conjectures's `Etale.upperStarCompUliftSheafFiberIso` identifies it with the fibre of `F` at
the composite `curveGeometricGenericPoint U`, for the point lifted to the universe of the
coefficients, and `uliftSheafFiberIso` with the fibre at the point itself. -/
theorem finrank_torsionGenericMonodromy
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    Module.finrank Λ (torsionGenericMonodromy Λ U F) = torsionGenericRank Λ U F := by
  let i := (Etale.upperStarCompUliftSheafFiberIso (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)
      (Scheme.specAlgebraMap C.functionField (SeparableClosure C.functionField))).app F ≪≫
    ((Scheme.pointSmallEtale (curveGeometricGenericPoint U)).uliftSheafFiberIso
      (ModuleCat.{u + 1} Λ)).app F
  exact i.toLinearEquiv.finrank_eq

end Torsion

section Adic

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The inclusion of a nonempty open `U` of an integral scheme `C` sends the generic point of the
scheme `U` to the generic point of `C`. -/
theorem ι_genericPoint : U.ι (genericPoint U) = genericPoint C :=
  genericPoint_eq_of_isOpenImmersion U.ι

/-- The isomorphism `K(C) ≅ K(U)` between the function field of `C` and that of the scheme `U`:
the stalk of `C` at its generic point is the stalk at the image of the generic point of `U`
(`ι_genericPoint`, `TopCat.Presheaf.stalkCongr`), and the stalk map of the open immersion
`U.ι` at the generic point of `U` is an isomorphism. -/
def functionFieldIso : C.functionField ≅ (U : Scheme.{u}).functionField :=
  (C.presheaf.stalkCongr (Inseparable.of_eq (ι_genericPoint U))).symm ≪≫
    asIso (U.ι.stalkMap (genericPoint U))

/-- A ring isomorphism from the algebraic closure of `K(U)` to the algebraic closure of the
separable closure of `K(C)`, extending the inverse of `functionFieldIso U`
(`genericClosureEquiv_algebraMap`). The second field is an algebraic closure of `K(C)`, since
`K(C)^sep` is algebraic over `K(C)`; the isomorphism is `IsAlgClosure.equivOfEquiv`. -/
def genericClosureEquiv :
    AlgebraicClosure (U : Scheme.{u}).functionField ≃+*
      AlgebraicClosure (SeparableClosure C.functionField) :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure (U : Scheme.{u}).functionField)
    (AlgebraicClosure (SeparableClosure C.functionField))
    (functionFieldIso U).symm.commRingCatIsoToRingEquiv

/-- `genericClosureEquiv U` sends the image in `K(U)‾` of `functionFieldIso U a` to the image of
`a` in `(K(C)^sep)‾`. -/
theorem genericClosureEquiv_algebraMap (a : C.functionField) :
    genericClosureEquiv U (algebraMap _ _ ((functionFieldIso U).hom a)) =
      algebraMap C.functionField (AlgebraicClosure (SeparableClosure C.functionField)) a := by
  rw [genericClosureEquiv, IsAlgClosure.equivOfEquiv_algebraMap]
  congr 1
  exact (functionFieldIso U).hom_inv_id_apply a

/-- The isomorphism `Spec (K(C)^sep)‾ ≅ Spec K(U)‾` of spectra induced by
`genericClosureEquiv U`. -/
def genericClosureSpecIso :
    Spec (.of (AlgebraicClosure (SeparableClosure C.functionField))) ≅
      Spec (.of (AlgebraicClosure (U : Scheme.{u}).functionField)) :=
  Scheme.Spec.mapIso (genericClosureEquiv U).toCommRingCatIso.op

/-- The two geometric generic points of `U` agree up to `genericClosureSpecIso U`: the generic
geometric point `genericGeometricPoint U : Spec K(U)‾ → U` of the scheme `U`, precomposed with
`genericClosureSpecIso U`, is the geometric point
`Spec (K(C)^sep)‾ → Spec K(C) → U` (`fieldGeometricPoint` followed by `curveGenericPoint`).
Both sides are checked after composition with the monomorphism `U.ι`, where they become
`Spec` of ring homomorphisms `K(C) → (K(C)^sep)‾` followed by the canonical morphism from the
spectrum of the stalk of `C` at its generic point; the ring homomorphisms agree by
`genericClosureEquiv_algebraMap`. -/
theorem genericClosureSpecIso_hom_comp :
    (genericClosureSpecIso U).hom ≫ genericGeometricPoint (U : Scheme.{u}) =
      fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
        curveGenericPoint C U := by
  have he : (genericClosureSpecIso U).hom =
      Spec.map (CommRingCat.ofHom (genericClosureEquiv U : _ →+* _)) := rfl
  rw [← cancel_mono U.ι]
  simp only [genericGeometricPoint, curveGenericPoint, Category.assoc,
    Scheme.Opens.fromSpecStalkOfMem_ι]
  rw [he, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq (ι_genericPoint U)).le,
    Category.id_comp, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext a
  exact genericClosureEquiv_algebraMap U a

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The generic monodromy `genericMonodromy C U ℓ F` of a lisse `ℓ`-adic sheaf `F` on `U` has
dimension `lisseRank ℓ U F`. The underlying space of the generic monodromy is the stalk of the
pullback of `F` along `curveGenericPoint` at `fieldGeometricPoint`, which is the stalk of `F` at
the composite (weil-conjectures's `upperStarStalkIso`). By `genericClosureSpecIso_hom_comp` this
composite is `genericGeometricPoint U` precomposed with the isomorphism `genericClosureSpecIso U`,
and the global sections of a pullback along an isomorphism are the global sections of the sheaf
(`globalSectionsUpperStarIso`); so the stalk is isomorphic to the generic stalk
`genericStalk ℓ U F`, whose dimension is `lisseRank ℓ U F`. -/
theorem finrank_genericMonodromy_eq_lisseRank (F : ProEtale.LisseSheaf ℓ U) :
    Module.finrank (PadicAlgCl ℓ) (genericMonodromy C U ℓ F) = lisseRank ℓ U F := by
  let G := (AdicSheaf.forget (U : Scheme.{u})).obj F.obj
  let i : (stalkFunctor ℓ (fieldGeometricPoint C.functionField
        (SeparableClosure C.functionField))).obj
        ((curveGenericPoint C U)^*[WeilCoefficients.{u} ℓ].obj G) ≅
      (stalkFunctor ℓ (genericGeometricPoint (U : Scheme.{u}))).obj G :=
    (upperStarStalkIso ℓ _ _ G).symm ≪≫
      eqToIso (by rw [← genericClosureSpecIso_hom_comp]) ≪≫
      upperStarStalkIso ℓ _ (genericClosureSpecIso U).hom G ≪≫
      (globalSectionsUpperStarIso _ (genericClosureSpecIso U)).app _
  exact ((WeilCoefficients.toModuleCat ℓ).mapIso i).toLinearEquiv.finrank_eq

end Adic

/-- If `F₀` is a lattice reduction of the lisse `ℓ`-adic sheaf `F`, then
`torsionGenericRank Λ U F₀ = lisseRank ℓ U F`: both are the common length `n` of the bases in
`IsLatticeReduction` (`finrank_torsionGenericMonodromy`,
`finrank_genericMonodromy_eq_lisseRank`). -/
theorem torsionGenericRank_eq_lisseRank (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}}
    [IsIntegral C] (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
    (F : ProEtale.LisseSheaf ℓ U) (F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (h : IsLatticeReduction Λ U ℓ F F₀) : torsionGenericRank Λ U F₀ = lisseRank ℓ U F := by
  obtain ⟨E, _, φ, n, b, b₀, A, hA⟩ := h
  have h₀ : Module.finrank Λ (torsionGenericMonodromy Λ U F₀) = n :=
    (Module.finrank_eq_card_basis b₀).trans (Fintype.card_fin n)
  have h₁ : Module.finrank (PadicAlgCl ℓ) (genericMonodromy C U ℓ F) = n :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  exact (finrank_torsionGenericMonodromy Λ U F₀).symm.trans
    (h₀.trans (h₁.symm.trans (finrank_genericMonodromy_eq_lisseRank U ℓ F)))

/-- **A lattice reduction has the same rank** (`LatticeReductionRankStatement`). -/
theorem latticeReductionRank : LatticeReductionRankStatement.{u} :=
  fun _ _ U _ ℓ _ Λ _ F F₀ h ↦ torsionGenericRank_eq_lisseRank Λ U ℓ F F₀ h

end Langlands.Henniart.Laumon
