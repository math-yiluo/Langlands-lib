import Langlands.Correspondence.Laumon.NearbyGenericFibre
import Langlands.Correspondence.Laumon.NearbyCyclesExtendScalarsId
import Langlands.Tactic.GeneralizeUnchecked

/-!
# The generic-fibre comparison and changes of coefficients

The module proves the fifth part of `NearbyGenericFibreComparisonStatement`
(`nearbyGenericFibreComparison_extendScalars`). For a map `a : Λ ⟶ Λ'` of commutative condensed
rings and `T_a = L(Mod.extendScalars (coefficientMap a _))`, the image of the generic-fibre
comparison under `T_a`, followed by `NearbyCyclesModel.extendScalarsComparison` of `M_a`, equals
`chartNearbyCyclesCoefficientMap f a K` followed by the comparison at `T_a K`.

`chartNearbyCyclesCoefficientMap f a K` is `NearbyCyclesModel.extendScalarsComparison` of `M_s`
(`chartNearbyCyclesCoefficientMap_eq`). The weil-conjectures theorem
`NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app` relates the pullback exchanges of
`algebraicGenericFibreHom ι f` for `Λ` and for `Λ'` through the comparisons of the two models and
the (Pull) isomorphisms of the identities. With `extendScalarsComparison_naturality` and with
`derivedUpperStarExtendScalarsIso_id_hom_app_comp` on `X^nr` and on its special fibre, the
diagram chase `exchange_extendScalars_aux` in arbitrary categories gives the statement.

The statement elaborates the extensions of scalars and the derived categories with instance terms
that differ from, though they are definitionally equal to, those of the weil-conjectures
theorems. Applied directly, the abstract lemma exceeds the heartbeat limit: comparing
applications of `NatTrans.app` or `Functor.map` to the concrete isomorphisms with differing
arguments unfolds the isomorphisms. The proof therefore first replaces each isomorphism and
comparison map of the goal and of the hypotheses by a variable, with the tactic
`generalize_unchecked` of `Langlands.Tactic.GeneralizeUnchecked`, and closes the generalized goal
with the abstract lemma.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-- The abstract form of the compatibility of the comparisons `I'⁻¹ ≫ α ≫ Ψ_M(I)` with changes
of coefficients `T`, `T'`. -/
theorem exchange_extendScalars_aux {DX DX' EX EX' : Type*} [Category DX] [Category DX']
    [Category EX] [Category EX'] {T : DX ⥤ EX} {T' : DX' ⥤ EX'} {ΨN ΨM : DX ⥤ DX'}
    {ΨN' ΨM' : EX ⥤ EX'} {L1 : DX ⥤ DX} {L1' : DX' ⥤ DX'} {E1 : EX ⥤ EX} {E1' : EX' ⥤ EX'}
    (I : L1 ≅ 𝟭 DX) (I' : L1' ≅ 𝟭 DX') (J : E1 ≅ 𝟭 EX) (J' : E1' ≅ 𝟭 EX')
    (δ : L1 ⋙ T ≅ T ⋙ E1) (δ' : L1' ⋙ T' ≅ T' ⋙ E1')
    (α : ΨN ⋙ L1' ⟶ L1 ⋙ ΨM) (α' : ΨN' ⋙ E1' ⟶ E1 ⋙ ΨM') (K : DX)
    (ΦM₁ : T'.obj (ΨM.obj (L1.obj K)) ⟶ ΨM'.obj (T.obj (L1.obj K)))
    (ΦM₀ : T'.obj (ΨM.obj K) ⟶ ΨM'.obj (T.obj K))
    (ΦN ΦN' : T'.obj (ΨN.obj K) ⟶ ΨN'.obj (T.obj K)) (hΦ : ΦN = ΦN')
    (hX : T'.map (α.app K) ≫ ΦM₁ ≫ ΨM'.map (δ.hom.app K) =
      δ'.hom.app (ΨN.obj K) ≫ E1'.map ΦN' ≫ α'.app (T.obj K))
    (hnat : T'.map (ΨM.map (I.hom.app K)) ≫ ΦM₀ = ΦM₁ ≫ ΨM'.map (T.map (I.hom.app K)))
    (hid : δ.hom.app K ≫ J.hom.app (T.obj K) = T.map (I.hom.app K))
    (hid' : δ'.hom.app (ΨN.obj K) ≫ J'.hom.app (T'.obj (ΨN.obj K)) =
      T'.map (I'.hom.app (ΨN.obj K))) :
    T'.map (I'.inv.app (ΨN.obj K) ≫ α.app K ≫ ΨM.map (I.hom.app K)) ≫ ΦM₀ =
      ΦN ≫ J'.inv.app (ΨN'.obj (T.obj K)) ≫ α'.app (T.obj K) ≫
        ΨM'.map (J.hom.app (T.obj K)) := by
  subst hΦ
  have hinv : T'.map (I'.inv.app (ΨN.obj K)) ≫ δ'.hom.app (ΨN.obj K) =
      J'.inv.app (T'.obj (ΨN.obj K)) := by
    rw [← cancel_mono (J'.hom.app (T'.obj (ΨN.obj K))), Category.assoc, hid', ← T'.map_comp,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    exact T'.map_id _
  have hJ : J'.inv.app (T'.obj (ΨN.obj K)) ≫ E1'.map ΦN =
      ΦN ≫ J'.inv.app (ΨN'.obj (T.obj K)) :=
    (J'.inv.naturality ΦN).symm
  rw [T'.map_comp, T'.map_comp, Category.assoc, Category.assoc, hnat, ← hid, ΨM'.map_comp,
    reassoc_of% hX, reassoc_of% hinv, reassoc_of% hJ]

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The chart's coefficient comparison is the coefficient comparison of the model `M_s`. -/
theorem chartNearbyCyclesCoefficientMap_eq {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartNearbyCyclesCoefficientMap f a K = (traitNearbyModel ι f).extendScalarsComparison a K := by
  unfold chartNearbyCyclesCoefficientMap NearbyCyclesModel.extendScalarsComparison
  rw [Functor.map_comp]
  rfl

/-- The generic-fibre comparison is compatible with every change of coefficients. -/
theorem nearbyGenericFibreComparison_extendScalars
    (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (nearbyGenericFibreComparison Λ ι f K) ≫
      (algebraicTraitNearbyModel ι f).extendScalarsComparison a K =
    chartNearbyCyclesCoefficientMap f a K ≫
      nearbyGenericFibreComparison Λ' ι f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) := by
  have hX := NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app a
    (algebraicGenericFibreHom ι f) K
  have hnat := extendScalarsComparison_naturality a (algebraicTraitNearbyModel ι f)
    (A₁ := L((𝟙 (strictChart ι f))^*⟦Λ⟧).obj K) (A₂ := K)
    ((leftDerivedUpperStarId Λ (strictChart ι f)).hom.app K)
  have hid := derivedUpperStarExtendScalarsIso_id_hom_app_comp a (strictChart ι f) K
  have hid' := derivedUpperStarExtendScalarsIso_id_hom_app_comp a (strictChartSpecial ι f)
    (((traitNearbyModel ι f).nearbyCycles Λ).obj K)
  have hΦ := chartNearbyCyclesCoefficientMap_eq Λ f a K
  unfold nearbyGenericFibreComparison
  -- replace the isomorphisms and comparison maps by variables, so that the abstract lemma is
  -- checked against the goal with these maps opaque
  revert hX hnat hid hid' hΦ
  generalize_unchecked ΦN := chartNearbyCyclesCoefficientMap f a K
  generalize_unchecked ΦN' := (traitNearbyModel ι f).extendScalarsComparison a K
  generalize_unchecked ΦM₁ := (algebraicTraitNearbyModel ι f).extendScalarsComparison a
    (L((𝟙 (strictChart ι f))^*⟦Λ⟧).obj K)
  generalize_unchecked ΦM₀ := (algebraicTraitNearbyModel ι f).extendScalarsComparison a K
  generalize_unchecked α := (algebraicGenericFibreHom ι f).pullbackExchange Λ
  generalize_unchecked α' := (algebraicGenericFibreHom ι f).pullbackExchange Λ'
  generalize_unchecked δ := derivedUpperStarExtendScalarsIso a (𝟙 (strictChart ι f))
  generalize_unchecked δ' := derivedUpperStarExtendScalarsIso a (𝟙 (strictChartSpecial ι f))
  generalize_unchecked I := leftDerivedUpperStarId Λ (strictChart ι f)
  generalize_unchecked I' := leftDerivedUpperStarId Λ (strictChartSpecial ι f)
  generalize_unchecked J := leftDerivedUpperStarId Λ' (strictChart ι f)
  generalize_unchecked J' := leftDerivedUpperStarId Λ' (strictChartSpecial ι f)
  exact id (fun J' J I' I δ' δ α' α ΦM₀ ΦM₁ ΦN' ΦN hX hnat hid hid' hΦ =>
    exchange_extendScalars_aux I I' J J' δ δ' α α' K ΦM₁ ΦM₀ ΦN ΦN' hΦ hX hnat hid hid')

end Langlands.Henniart.Laumon
