import Langlands.GroupScheme.Descent.DvrGenericOpenBaseChange
import Langlands.GroupScheme.Descent.FpqcInvariantOpenQuotient
import Langlands.GroupScheme.Descent.SchemeSolutionSections
import Langlands.GroupScheme.Descent.ReindexTransport
import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen
import Langlands.GroupScheme.Descent.FieldSmoothEffectivityStatement

/-! # The quotient of the generic fibre from field descent -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent

variable {R R' : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [Module.FaithfullyFlat R R']

local notation "K" => FractionRing R
local notation "K'" => FractionRing R'
private local instance : Algebra K K' := FractionRing.liftAlgebra R K'

local instance (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    IsOpenImmersion (Spec.algebraMap A (FractionRing A)) :=
  dvrFractionSpec_isOpenImmersion A

/-- The open immersion of the generic point of a DVR spectrum has the generic open as range. -/
theorem dvrFractionSpec_opensRange :
    (Spec.algebraMap R' K').opensRange = SmoothDvrCodimensionOneOpen.genericOpen R' := by
  refine SetLike.ext fun x ↦ ?_
  change x ∈ Set.range (Spec.algebraMap R' K') ↔ x ≠ IsLocalRing.closedPoint R'
  rw [dvrFractionSpec_mem_range_iff]
  constructor
  · rintro rfl h
    exact IsDiscreteValuationRing.not_a_field R' (congrArg PrimeSpectrum.asIdeal h).symm
  · exact (SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R' x).resolve_right

variable {G : GroupScheme (Spec (CommRingCat.of R'))} (D : Datum (Spec.algebraMap R R') G)

/-- The square relating the spectra of the two DVRs and of their fraction fields. -/
theorem dvrFraction_square :
    Spec.algebraMap R' K' ≫ Spec.algebraMap R R' =
      Spec.algebraMap K K' ≫ Spec.algebraMap R K :=
  (dvrFractionSpec_isPullback R R').w.symm

/-- The restriction of a DVR datum to the fraction fields. -/
def Datum.genericDatum : Datum (Spec.algebraMap K K')
    ((GroupScheme.baseChange (Spec.algebraMap R' K')).obj G) :=
  D.reindex (Spec.algebraMap K K') (Spec.algebraMap R' K') (Spec.algebraMap R K)
    dvrFraction_square

variable (G) in
/-- The open generic fibre of the group. -/
abbrev genericPart : G.X.left.Opens :=
  G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R'

variable (G) in
/-- The structure map of the generic open, through the generic point of the base. -/
def genericLift : (genericPart G).toScheme ⟶ Spec (CommRingCat.of K') :=
  IsOpenImmersion.lift (Spec.algebraMap R' K') ((genericPart G).ι ≫ G.X.hom) (by
    rintro _ ⟨x, rfl⟩
    rw [← Scheme.Hom.coe_opensRange, dvrFractionSpec_opensRange]
    exact x.2)

variable (G) in
@[reassoc]
theorem genericLift_fac :
    genericLift G ≫ Spec.algebraMap R' K' = (genericPart G).ι ≫ G.X.hom :=
  IsOpenImmersion.lift_fac _ _ _

variable (G) in
/-- The generic open is the base change of the group to the fraction field. -/
theorem genericPart_isPullback :
    IsPullback (genericPart G).ι (genericLift G) G.X.hom (Spec.algebraMap R' K') :=
  (IsOpenImmersion.isPullback _ _ _ _ (genericLift_fac G).symm
    (by rw [dvrFractionSpec_opensRange, Scheme.Opens.opensRange_ι])).flip

/-- The generic open of the group is invariant. -/
theorem Datum.genericPart_invariant :
    D.source ⁻¹ᵁ genericPart G = D.target ⁻¹ᵁ genericPart G := by
  have hp : Surjective (Spec.algebraMap R R') :=
    ((flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  refine SetLike.ext fun x ↦ ?_
  change G.X.hom (D.source x) ≠ IsLocalRing.closedPoint R' ↔
    G.X.hom (D.target x) ≠ IsLocalRing.closedPoint R'
  have hx : G.X.hom (D.source x) = G.X.hom (D.target x) :=
    injective_of_surjective_dvrSpec (Spec.algebraMap R R') (by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun f : D.relationScheme ⟶ Spec (CommRingCat.of R) ↦ f x) D.relation_base)
  rw [hx]

/-- A solution of the generic datum gives a cartesian quotient of the generic open. -/
def Datum.genericOpenQuotient (s : Solution D.genericDatum) :
    InvariantOpenQuotient D (genericPart G) where
  invariant := D.genericPart_invariant
  obj := Over.mk (s.obj.X.hom ≫ Spec.algebraMap R K)
  proj := (genericPart_isPullback G).isoPullback.hom ≫ s.schemeProj
  square := by
    let e := (genericPart_isPullback G).isoPullback
    have AB := s.schemeProj_square.paste_horiz (dvrFractionSpec_isPullback R R').flip
    refine AB.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change e.hom ≫ pullback.snd G.X.hom (Spec.algebraMap R' K') ≫ Spec.algebraMap R' K' = _
      rw [← Category.assoc, IsPullback.isoPullback_hom_snd, genericLift_fac]
      simp
    · simp [e]
    · simp
    · simp
  relation := by
    intro T a b r ha hb
    let e := (genericPart_isPullback G).isoPullback
    have he₁ : e.hom ≫ pullback.fst G.X.hom (Spec.algebraMap R' K') = (genericPart G).ι :=
      IsPullback.isoPullback_hom_fst _
    have he₂ : e.hom ≫ pullback.snd G.X.hom (Spec.algebraMap R' K') = genericLift G :=
      IsPullback.isoPullback_hom_snd _
    let a' := a ≫ e.hom
    let b' := b ≫ e.hom
    let v : T ⟶ Spec (CommRingCat.of K') := b' ≫ pullback.snd G.X.hom (Spec.algebraMap R' K')
    have hbase : a' ≫ ((GroupScheme.baseChange (Spec.algebraMap R' K')).obj G).X.hom ≫ Spec.algebraMap K K' =
        v ≫ Spec.algebraMap K K' := by
      apply (cancel_mono (Spec.algebraMap R K)).mp
      change (a ≫ e.hom ≫ pullback.snd G.X.hom (Spec.algebraMap R' K')) ≫
          Spec.algebraMap K K' ≫ Spec.algebraMap R K =
        (b ≫ e.hom ≫ pullback.snd G.X.hom (Spec.algebraMap R' K')) ≫
          Spec.algebraMap K K' ≫ Spec.algebraMap R K
      rw [← dvrFraction_square, he₂]
      simp only [Category.assoc]
      rw [genericLift_fac_assoc, ← reassoc_of% ha, ← reassoc_of% hb,
        D.relation_base]
    have key : ∀ (x : T ⟶ G.X.left) (y : T ⟶ Spec (CommRingCat.of R'))
        (hxy : x ≫ G.X.hom ≫ Spec.algebraMap R R' = y ≫ Spec.algebraMap R R'),
        x = r ≫ D.source → y = r ≫ D.target ≫ G.X.hom → D.move x y hxy = r ≫ D.target := by
      rintro _ _ _ rfl rfl
      exact D.move_relation r
    have hmove : D.genericDatum.move a' v hbase = b' := by
      refine pullback.hom_ext (f := G.X.hom) (g := Spec.algebraMap R' K') ?_ ?_
      · change (D.reindex _ _ _ dvrFraction_square).move a' v hbase ≫ _ = _
        rw [D.move_reindex_fst]
        rw [key _ _ _ (by simp only [a', Category.assoc]; rw [he₁, ha]) (by
          simp only [v, b', Category.assoc, he₂]
          rw [genericLift_fac, ← reassoc_of% hb])]
        simp [b', he₁, hb]
      · exact D.genericDatum.move_base a' v hbase
    have h := s.schemeSolution.move_proj a' v hbase
    rw [hmove] at h
    have h' : a ≫ e.hom ≫ s.schemeSolution.proj = b ≫ e.hom ≫ s.schemeSolution.proj := by
      simpa only [a', b', Category.assoc] using h
    exact h'

@[simp]
theorem Datum.genericOpenQuotient_obj_hom (s : Solution D.genericDatum) :
    (D.genericOpenQuotient s).obj.hom = s.obj.X.hom ≫ Spec.algebraMap R K :=
  rfl

/-- Effective descent of smooth groups along field extensions gives a cartesian quotient of
the generic open whose structure morphism is smooth, separated, quasi-compact and locally of
finite type. -/
theorem Datum.exists_genericOpenQuotient
    (hF : FieldSmoothGroupSchemeDescentStatement.{u})
    [Smooth G.X.hom] [IsSeparated G.X.hom] [LocallyOfFiniteType G.X.hom]
    [QuasiCompact G.X.hom] :
    ∃ Q : InvariantOpenQuotient D (genericPart G), Smooth Q.obj.hom ∧ IsSeparated Q.obj.hom ∧
      QuasiCompact Q.obj.hom ∧ LocallyOfFiniteType Q.obj.hom := by
  let j := Spec.algebraMap R' K'
  have h₁ : Smooth ((GroupScheme.baseChange j).obj G).X.hom := by
    change Smooth (pullback.snd G.X.hom j)
    infer_instance
  have h₂ : IsSeparated ((GroupScheme.baseChange j).obj G).X.hom := by
    change IsSeparated (pullback.snd G.X.hom j)
    infer_instance
  have h₃ : LocallyOfFiniteType ((GroupScheme.baseChange j).obj G).X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom j)
    infer_instance
  have h₄ : QuasiCompact ((GroupScheme.baseChange j).obj G).X.hom := by
    change QuasiCompact (pullback.snd G.X.hom j)
    infer_instance
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := hF K K' _ h₁ h₂ h₃ h₄ D.genericDatum
  refine ⟨D.genericOpenQuotient s, ?_, ?_, ?_, ?_⟩ <;> rw [Datum.genericOpenQuotient_obj_hom]
    <;> infer_instance

end Langlands.GroupScheme.Descent
