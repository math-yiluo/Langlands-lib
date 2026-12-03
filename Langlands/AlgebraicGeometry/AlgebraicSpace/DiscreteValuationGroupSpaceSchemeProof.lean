import Langlands.AlgebraicGeometry.AlgebraicSpace.DiscreteValuationGroupSpaceSchemeStatement
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldGroupSpaceScheme
import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupSpaceSpecialFibre
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationChart
import Langlands.AlgebraicGeometry.SmoothDvrAffineOpenGeometry
import Langlands.CommutativeAlgebra.AlgClosedResidueDvrExtension
import Langlands.CommutativeAlgebra.StrictHenselianDvrExtension
import Langlands.GroupScheme.Descent.DvrSmoothEffectivityProof

/-! # Scheme representability of smooth separated group spaces over DVRs -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

open Langlands.CommutativeAlgebra
open Langlands.GroupScheme.Descent
open RepresentedGroupDescent

private theorem exists_henselian_algClosed_residue_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : HenselianLocalRing R') (_ : IsAlgClosed (IsLocalRing.ResidueField R')) (_ : Algebra R R'),
      Module.FaithfullyFlat R R' := by
  let Ω := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr (by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) Ω]
    exact (algebraMap (FractionRing R) Ω).injective.comp (IsFractionRing.injective R _))
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨R', hR'⟩ := FixedUniformizer.exists_maximal (Ω := Ω) ht
  have : IsDiscreteValuationRing R' := FixedUniformizer.isDiscreteValuationRing ht.ne_zero hR'.1
  have : HenselianLocalRing R' := FixedUniformizer.henselianLocalRing hR'
  have : IsAlgClosed (IsLocalRing.ResidueField R') := FixedUniformizer.isAlgClosed_residueField hR'
  have : IsLocalHom (algebraMap R R') := FixedUniformizer.isLocalHom ht hR'.1
  have : Module.Flat R R' := inferInstance
  exact ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Module.FaithfullyFlat.of_flat_of_isLocalHom⟩

private theorem generic_atlas_chart
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Presheaf (Spec (CommRingCat.of R))}
    {W : Over (Spec (CommRingCat.of R))} (a : (schemeYoneda _).obj W ⟶ F)
    {P : Over (Spec (CommRingCat.of (FractionRing R)))}
    (e : (schemeYoneda _).obj P ≅ (restrictPresheaf (Spec.algebraMap R (FractionRing R))).obj F) :
    ∀ x : W.left, W.hom x ≠ IsLocalRing.closedPoint R →
      ∃ (V D : Over (Spec (CommRingCat.of R))) (b : (schemeYoneda _).obj V ⟶ F)
        (j : D ⟶ W) (c : D ⟶ V) (d : D.left),
        IsOpenImmersion b ∧ (schemeYoneda _).map j ≫ a = (schemeYoneda _).map c ≫ b ∧
        j.left d = x := by
  let g := Spec.algebraMap R (FractionRing R)
  let W' := (Over.pullback g).obj W
  let j := (Over.mapPullbackAdj g).counit.app W
  let b := LocalRepresentation.chart g P e
  let c : W' ⟶ P := (schemeYoneda _).preimage (restrictAtlas g a ≫ e.inv)
  have hc : (schemeYoneda _).map c ≫ e.hom = restrictAtlas g a := by
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcomm : (schemeYoneda _).map j ≫ a = (schemeYoneda _).map ((Over.map g).map c) ≫ b := by
    let M := (Over.map g).obj W'
    have eval {N : Over (Spec (CommRingCat.of R))} (t : M ⟶ N)
        (v : (schemeYoneda _).obj N ⟶ F) :
        v.app (op M) (ULift.up t) = uliftYonedaEquiv ((schemeYoneda _).map t ≫ v) :=
      (schemeYoneda_app_up v t).trans (uliftYonedaEquiv_naturality v t.op)
    have ha : a.app (op M) (ULift.up j) = e.hom.app (op W') (ULift.up c) := by
      have h := types_congr_hom (NatTrans.congr_app hc (op W'))
        (show ULift.{u + 1} (W' ⟶ W') from ULift.up (𝟙 W'))
      let j' : M ⟶ W := ((Over.mapPullbackAdj g).homEquiv W' W).symm (𝟙 W')
      have hj' : j' = j := (Over.mapPullbackAdj g).homEquiv_symm_id W
      calc
        _ = a.app (op M) (ULift.up j') :=
          congrArg (fun f : M ⟶ W => a.app (op M) (ULift.up f)) hj'.symm
        _ = e.hom.app (op W') (ULift.up (𝟙 W' ≫ c)) := h.symm
        _ = _ := congrArg (fun f : W' ⟶ P => e.hom.app (op W') (ULift.up f)) (Category.id_comp c)
    apply uliftYonedaEquiv.injective
    calc
      _ = a.app (op M) (ULift.up j) := (eval j a).symm
      _ = e.hom.app (op W') (ULift.up c) := ha
      _ = b.app (op M) (ULift.up ((Over.map g).map c)) :=
        (LocalRepresentation.chart_app_map g P e c).symm
      _ = _ := eval ((Over.map g).map c) b
  have : _root_.AlgebraicGeometry.IsOpenImmersion g :=
    isOpenImmersion_spec_fractionRing_of_dvr R (FractionRing R)
  intro x hx
  have hη : W.hom x = (⊥ : PrimeSpectrum R) :=
    (SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R (W.hom x)).resolve_right hx
  let z : PrimeSpectrum (FractionRing R) := ⊥
  have hz : g z = (⊥ : PrimeSpectrum R) := PrimeSpectrum.ext
    (Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R)))
  obtain ⟨d, hd, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := g)
    x z (hη.trans hz.symm)
  have hj : j.left = pullback.fst W.hom g := by simp [j]
  exact ⟨(Over.map g).obj P, (Over.map g).obj W', b, j, (Over.map g).map c, d,
    LocalRepresentation.chart_isOpenImmersion g P e, hcomm, hj.symm ▸ hd⟩

private theorem henselian_dvr_group_space_scheme
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    (X : AlgebraicSpace (Spec (CommRingCat.of R)))
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ GrpCat.{u + 1})
    (α : G ⋙ forget GrpCat.{u + 1} ≅ X.presheaf)
    (hsep : IsSeparated X) (hatlas : HasAtlasProperty (@Smooth.{u} ⊓ @QuasiCompact.{u}) X) :
    ∃ P : Over (Spec (CommRingCat.of R)),
      Smooth P.hom ∧ _root_.AlgebraicGeometry.IsSeparated P.hom ∧ QuasiCompact P.hom ∧
        Nonempty (X.presheaf.RepresentableBy P) := by
  let K := FractionRing R
  let g := Spec.algebraMap R K
  let Xe := baseChange g X
  let Ge := (Over.map g).op ⋙ G
  have αe : Ge ⋙ forget GrpCat.{u + 1} ≅ Xe.presheaf :=
    Functor.isoWhiskerLeft (Over.map g).op α
  obtain ⟨Pe, -, -, -, ⟨ee⟩⟩ :=
    fieldGroupSpaceScheme K Xe Ge ⟨αe⟩
      (hsep.baseChange (g := g)) (hasSmoothQuasiCompactAtlas_baseChange hatlas g)
  let ee' := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} Xe.presheaf Pe) ee
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
  obtain ⟨W, a, hW, ha, hs, hsm⟩ :=
    FinitePresentationEtaleAtlas.exists_affine_atlas_of_zariskiLocalAtSource @Smooth hatlas
  have hcharts : HasPointLiftedOpenCharts a := by
    intro x
    by_cases hx : W.hom x = IsLocalRing.closedPoint R
    · exact exists_scheme_chart_at_specialFibre_point R X hsep α W a ha hs x hx
    · exact generic_atlas_chart R a ee' x hx
  obtain ⟨P, ⟨e⟩⟩ :=
    exists_representation_of_point_lifted_open_charts X.toSheaf a ha hs hcharts
  let rep := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} X.presheaf P).symm e
  have : QuasiCompact W.hom := inferInstance
  obtain ⟨hPsm, hPsep, hPqc⟩ := smooth_separated_quasiCompact_of_representableBy rep hsep a ha hs
  exact ⟨P, hPsm, hPsep, hPqc, ⟨rep⟩⟩

/-- A smooth separated group algebraic space of finite type over a DVR is
represented by a smooth separated scheme of finite type over that DVR. -/
theorem discreteValuationGroupSpaceScheme : DiscreteValuationGroupSpaceSchemeStatement.{u} := by
  intro R _ _ _ H G ⟨α⟩ hX hsep hatlas
  let X : AlgebraicSpace (Spec (CommRingCat.of R)) := ⟨H, hX⟩
  obtain ⟨R', _, _, _, _, _, _, _⟩ := exists_henselian_algClosed_residue_extension R
  let p := Spec.algebraMap R R'
  let X' := baseChange p X
  let G' := (Over.map p).op ⋙ G
  have α' : G' ⋙ forget GrpCat.{u + 1} ≅ X'.presheaf :=
    Functor.isoWhiskerLeft (Over.map p).op α
  have hXsep : IsSeparated X := hsep
  have hXatlas : HasAtlasProperty (@Smooth.{u} ⊓ @QuasiCompact.{u}) X := by
    obtain ⟨U, a, ha, hs, hsm, hqc⟩ := hatlas
    exact ⟨U, a, ha, hs, hsm, hqc⟩
  obtain ⟨P, hsm, hsep', hqc, ⟨e⟩⟩ :=
    henselian_dvr_group_space_scheme R' X' G' α'
      (hXsep.baseChange (g := p)) (hasSmoothQuasiCompactAtlas_baseChange hXatlas p)
  let ρ := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} X'.presheaf P) e
  let C := groupScheme p (representation p α ρ)
  let D := datum p (representation p α ρ)
  obtain ⟨_, _, _⟩ := flat_quasiCompact_surjective_specMap_algebraMap R R'
  obtain ⟨sol, hsolsm, hsolsep, -, hsolqc⟩ :=
    dvrSmoothGroupSchemeDescent R R' C hsm hsep'
      (inferInstanceAs (LocallyOfFiniteType P.hom)) hqc D
  exact ⟨sol.obj.X, hsolsm, hsolsep, hsolqc,
    representableBy_of_solution p X hXsep α ρ sol⟩

end Langlands.AlgebraicGeometry.AlgebraicSpace
