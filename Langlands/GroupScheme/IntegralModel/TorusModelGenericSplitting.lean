import Langlands.GroupScheme.IntegralModel.StrictHenselianModelPinning
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.IntegralModel.BaseChange
import Langlands.GroupScheme.IntegralModel.LieLattice
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.TorusTransportPinning
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Torus.RelativeAdjointWeightBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # The generic fibre of a split integral torus of a model -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
  (T₀ : CommGroupScheme (Spec (CommRingCat.of R)))
  [IsAffineHom T₀.toGrp.X.hom] [Flat T₀.toGrp.X.hom] [LocallyOfFiniteType T₀.toGrp.X.hom]

/-- A commutative group scheme over `R` that is affine, flat and of finite type, read as an
integral model of its own generic fibre with the identity generic identification. -/
def torusSelfModel :
    IntegralModel R K ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T₀).toGrp where
  group := T₀.toGrp
  genericIso := Iso.refl _

/-- An integral homomorphism into the model is a model homomorphism for its generic fibre. -/
def torusSelfModelHom (iT₀ : T₀.toGrp ⟶ M.group) :
    (torusSelfModel (K := K) T₀).Hom M (M.genericTorusMap T₀ iT₀) where
  hom := iT₀
  generic_comm := (Category.id_comp _).symm

variable (A L : Type u) [CommRing A] [IsDomain A] [Field L]
  [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
  {I : Type u} [Fintype I]
  (e : ((CommGroupScheme.baseChange (Spec.algebraMap R A)).obj T₀).toGrp ≅
    splitTorus (Spec (CommRingCat.of A)) I)

/-- A splitting of `T₀` over `A` identifies the coordinate split torus over `L` with the base
change to `L` of the generic fibre of `T₀`. -/
def genericTorusIso :
    splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I ≅
      (CommGroupScheme.baseChange (Spec.algebraMap K L)).obj
        ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T₀) :=
  CommGroupScheme.isoOfGroupIso
    ((splitTorus.baseChangeIso (Spec.algebraMap A L) I).symm ≪≫
      (GroupScheme.baseChange (Spec.algebraMap A L)).mapIso e.symm ≪≫
        (torusSelfModel (K := K) T₀).baseChangeGenericIso A L)

/-- The generic fibre of the coordinate split torus `e⁻¹ ≫ iT₀_A` of `M_A` is the base change
to `L` of the generic fibre of `iT₀`, through `genericTorusIso`. -/
theorem genericSplitTorusHom_baseChange (iT₀ : T₀.toGrp ⟶ M.group) :
    (M.baseChange A L).genericSplitTorusHom
        (e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R A)).map iT₀) =
      CommGroupScheme.groupHom (genericTorusIso (K := K) T₀ A L e).hom ≫
        (GroupScheme.baseChange (Spec.algebraMap K L)).map (M.genericTorusMap T₀ iT₀) := by
  have hnat := (torusSelfModel (K := K) T₀).baseChangeGenericIso_naturality A L M
    (torusSelfModelHom M T₀ iT₀)
  change (splitTorus.baseChangeIso (Spec.algebraMap A L) I).inv ≫
      ((GroupScheme.baseChange (Spec.algebraMap A L)).map
        (e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R A)).map iT₀) ≫
        (M.baseChangeGenericIso A L).hom) = _
  rw [Functor.map_comp, Category.assoc]
  change _ ≫ _ ≫ ((GroupScheme.baseChange (Spec.algebraMap A L)).map
      ((GroupScheme.baseChange (Spec.algebraMap R A)).map (torusSelfModelHom M T₀ iT₀).hom) ≫
        (M.baseChangeGenericIso A L).hom) = _
  rw [hnat]
  simp only [genericTorusIso, CommGroupScheme.isoOfGroupIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rfl

section RootDatum

variable [IsAffineHom G.X.hom]

local instance torusModelGenericSplittingAffine :
    IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap K L)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (Spec.algebraMap K L))
  infer_instance

/-- The coordinate root datum `P` of an integral split torus `e⁻¹ ≫ iT₀_A`, transported to the
characters of the base change of the generic fibre of `T₀`. -/
abbrev genericRootDatum {J : Type u} (P : RootDatum J (I → ℤ) (I → ℤ)) :
    RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (Spec.algebraMap K L)).obj
        ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T₀)))
      (cocharacterLattice ((CommGroupScheme.baseChange (Spec.algebraMap K L)).obj
        ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T₀))) :=
  torusTransportRootDatum (genericTorusIso (K := K) T₀ A L e)
    (CoordinateRootDatum.fieldRealization L P)

/-- A fibrewise root datum of the integral split torus is, after transport, the root datum of
the base change to `L` of the generic fibre of `iT₀`. -/
theorem isRootDatumOf_genericRootDatum (iT₀ : T₀.toGrp ⟶ M.group)
    {J : Type u} {P : RootDatum J (I → ℤ) (I → ℤ)}
    (hP : IsFibrewiseRootDatumOf I (M.baseChange A L).group
      (e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R A)).map iT₀) P) :
    IsRootDatumOf ((GroupScheme.baseChange (Spec.algebraMap K L)).map (M.genericTorusMap T₀ iT₀))
      (genericRootDatum T₀ A L e P) := by
  have h0 := (M.baseChange A L).isRootDatumOf_genericSplitTorusHom
    (e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R A)).map iT₀) hP
  refine h0.torusTransport (genericTorusIso (K := K) T₀ A L e) (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id]
  exact genericSplitTorusHom_baseChange M T₀ A L e iT₀

omit [IsAffineHom G.X.hom] in
theorem genericRootDatum_isReduced (iT₀ : T₀.toGrp ⟶ M.group)
    {J : Type u} {P : RootDatum J (I → ℤ) (I → ℤ)}
    (hP : IsFibrewiseRootDatumOf I (M.baseChange A L).group
      (e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R A)).map iT₀) P) :
    (genericRootDatum (K := K) T₀ A L e P).IsReduced := by
  have : P.IsReduced := hP.isReduced
  have : (CoordinateRootDatum.fieldRealization L P).IsReduced :=
    LocalSplitCell.fieldRealization_isReduced hP.isReduced
  exact torusTransportRootDatum_isReduced _ _

end RootDatum

section Lie

variable {A L : Type u} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom] (N : IntegralModel A L H)
  {I : Type u} [Fintype I]

/-- The generic Lie map sends an integral exponent weight vector of a coordinate split torus to
a weight vector of its generic fibre, for the corresponding exponent character. -/
theorem lieMap_mem_weightSpace_genericSplitTorusHom [Smooth N.group.X.hom]
    (i : splitTorus (Spec (CommRingCat.of A)) I ⟶ N.group) (m : I → ℤ)
    {X : N.LieModule} (hX : X ∈ splitTorus.exponentWeightSpace I N.group i m) :
    GenericLie.equiv A H (N.lieMap X) ∈ weightSpace (N.genericSplitTorusHom i)
      (splitTorus.exponentCharacter (Spec (CommRingCat.of L)) I m) := by
  have h1 := splitTorus.exponentWeightSpace_baseChange_mem (K := L) N.group I i m hX
  rw [splitTorus.exponentWeightSpace_eq_weightSpace_exponentCharacter,
    Lie.smoothSchemeScalarExtension_tmul, one_smul] at h1
  have hsq : splitTorus.baseChangeHom (K := L) N.group I i ≫ N.genericIso.hom =
      CommGroupScheme.groupHom
        (Iso.refl (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I)).hom ≫
        N.genericSplitTorusHom i := by
    rw [genericSplitTorusHom_eq]
    exact (Category.id_comp _).symm
  have h2 := lieKernelHomLinear_mem_weightSpace_of_transport
    (Iso.refl (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I)) N.genericIso.hom hsq _ h1
  have hchar : ⇑(characterLattice.congr
      (Iso.refl (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I))) = id := by
    funext a
    exact Category.id_comp a
  rw [hchar] at h2
  exact h2

/-- A vector of an integral root line generates its intersection with the Lie lattice: if a
generic multiple `c • X` of the image of a generator lies in the Lie lattice, then `c` is
integral. -/
theorem mem_range_of_smul_lieMap_mem_lieLattice (hN : N.IsSmooth)
    (i : splitTorus (Spec (CommRingCat.of A)) I ⟶ N.group) (m : I → ℤ)
    (X₀ : CommRingCat.of A ≃ₗ[CommRingCat.of A] splitTorus.exponentWeightSpace I N.group i m)
    (c : L) (hc : c • N.lieMap (X₀ 1 : N.LieModule) ∈ N.lieLattice) :
    c ∈ Set.range (algebraMap A L) := by
  classical
  let φ : N.LieModule →ₗ[A] A :=
    X₀.symm.toLinearMap ∘ₗ splitTorus.exponentProjection I N.group i m
  have hφ1 : φ (X₀ 1 : N.LieModule) = 1 := by
    change X₀.symm (splitTorus.exponentProjection I N.group i m (X₀ 1 : N.LieModule)) = 1
    rw [splitTorus.exponentProjection_subtype, LinearEquiv.symm_apply_apply]
  let Φ : GenericLie A H →ₗ[L] L :=
    (LinearMap.liftBaseChange L ((Algebra.linearMap A L) ∘ₗ φ)) ∘ₗ
      (lieBaseChangeEquiv hN).symm.toLinearMap
  have hΦ : ∀ Y : N.LieModule, Φ (N.lieMap Y) = algebraMap A L (φ Y) := by
    intro Y
    have hY : N.lieMap Y = lieBaseChangeEquiv hN (1 ⊗ₜ Y) := by
      rw [lieBaseChangeEquiv_tmul, one_smul]
    simp only [Φ, LinearMap.coe_comp, Function.comp_apply, hY, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul,
      Algebra.linearMap_apply]
  obtain ⟨Y, hY⟩ := hc
  refine ⟨φ Y, ?_⟩
  have h := congrArg Φ hY
  rw [hΦ, map_smul, hΦ, hφ1, map_one, smul_eq_mul, mul_one] at h
  exact h

end Lie

end Langlands.GroupScheme.IntegralModel
