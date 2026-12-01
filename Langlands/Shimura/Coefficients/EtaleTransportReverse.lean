import Langlands.Shimura.Coefficients.EtaleAssociatedTransport
import Langlands.Shimura.Coefficients.EtaleCoverComparisonProof
import Langlands.Shimura.Coefficients.CrossCoverReduction

/-! # Reverse coefficient maps for transport of associated sheaves -/

noncomputable section

universe u

namespace Langlands.Shimura.Coefficients.EtaleTransportDatum

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.Geometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]
variable {X Z : Scheme.{u}} {f : Z ⟶ X} [Etale f] {G H : Type u} [Group G] [Group H]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}

/-- The comparison of the restriction of the source associated sheaf with the associated sheaf
on the common cover. -/
def sourceComparison (t : EtaleTransportDatum (R := R) f Y Y' M M') :
    (EtalePullback.restriction f (ModuleCat.{u} R)).obj ((etaleAssociatedFunctor X Y).obj M) ⟶
      (etaleAssociatedFunctor Z t.cover).obj ((Action.res (ModuleCat.{u} R) t.toSourceGroup).obj M) :=
  (etaleConstantAssociatedPullback f R Y).hom.app M ≫
    etaleCrossCoverMap Z t.toSourceGroup t.toSourceHom
      (𝟙 ((Action.res (ModuleCat.{u} R) t.toSourceGroup).obj M))

/-- The comparison of the target associated sheaf with the associated sheaf on the common
cover. -/
abbrev targetComparison (t : EtaleTransportDatum (R := R) f Y Y' M M') :
    (etaleAssociatedFunctor Z Y').obj M' ⟶
      (etaleAssociatedFunctor Z t.cover).obj ((Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M') :=
  etaleCrossCoverMap Z t.toTargetGroup t.toTargetHom
    (𝟙 ((Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M'))

theorem isIso_sourceComparison (t : EtaleTransportDatum (R := R) f Y Y' M M')
    (hY : IsFiniteGeometricTorsor X Y) : IsIso t.sourceComparison := by
  have := etaleAssociatedCoverComparison Z G t.group ((etaleTorsorPullbackFunctor f G).obj Y)
    t.cover (IsFiniteGeometricTorsor.pullback f Y hY) t.isFiniteGeometricTorsor t.toSourceGroup
    t.toSourceHom R M
  unfold sourceComparison
  infer_instance

/-- A cross-cover map factors through the comparison with the identity coefficient map. -/
theorem etaleCrossCoverMap_eq_comp {W : Scheme.{u}} {K : Type u} [Group K]
    {P : Action W.Etale G} {Q : Action W.Etale K} (φ : K →* G)
    (a : Q ⟶ (Action.res W.Etale φ).obj P) {N : Action (ModuleCat.{u} R) G}
    {N' : Action (ModuleCat.{u} R) K} (c : (Action.res (ModuleCat.{u} R) φ).obj N ⟶ N') :
    etaleCrossCoverMap W φ a c =
      etaleCrossCoverMap W φ a (𝟙 _) ≫ (etaleAssociatedFunctor W Q).map c := by
  rw [← etaleCrossCoverMap_sameCover, etaleCrossCoverMap_comp]
  congr 1

/-- The transport map through the comparisons with the common cover. -/
theorem sheafMap_eq (t : EtaleTransportDatum (R := R) f Y Y' M M')
    (hY' : IsFiniteGeometricTorsor Z Y') :
    haveI := t.isIso_targetComparison hY'
    t.sheafMap hY' = t.sourceComparison ≫
      (etaleAssociatedFunctor Z t.cover).map t.coefficientHom ≫ inv t.targetComparison := by
  rw [sheafMap, sourceComparison, etaleCrossCoverMap_eq_comp t.toSourceGroup t.toSourceHom
    t.coefficientHom, Category.assoc, Category.assoc]

/-- The reverse transport map of a reverse equivariant coefficient map `c'`: compare the target
associated sheaf with the common cover, apply `c'`, and invert the comparison of the restricted
source associated sheaf with the common cover. -/
def reverseMap (t : EtaleTransportDatum (R := R) f Y Y' M M')
    (hY : IsFiniteGeometricTorsor X Y)
    (c' : (Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M' ⟶
      (Action.res (ModuleCat.{u} R) t.toSourceGroup).obj M) :
    (etaleAssociatedFunctor Z Y').obj M' ⟶
      (EtalePullback.restriction f (ModuleCat.{u} R)).obj ((etaleAssociatedFunctor X Y).obj M) :=
  haveI := t.isIso_sourceComparison hY
  t.targetComparison ≫ (etaleAssociatedFunctor Z t.cover).map c' ≫ inv t.sourceComparison

/-- If the coefficient map followed by `c'` is `n`, the transport map followed by the reverse
map is `n`. -/
theorem sheafMap_reverseMap (t : EtaleTransportDatum (R := R) f Y Y' M M')
    (hY : IsFiniteGeometricTorsor X Y) (hY' : IsFiniteGeometricTorsor Z Y')
    (c' : (Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M' ⟶
      (Action.res (ModuleCat.{u} R) t.toSourceGroup).obj M)
    (n : ℕ) (h : t.coefficient ≫ c'.hom = n • 𝟙 M.V) :
    t.sheafMap hY' ≫ t.reverseMap hY c' = n • 𝟙 _ := by
  have := t.isIso_sourceComparison hY
  have := t.isIso_targetComparison hY'
  have hc : t.coefficientHom ≫ c' = n • 𝟙 _ := by
    apply Action.Hom.ext
    rw [Action.comp_hom, Action.nsmul_hom, Action.id_hom]
    exact h
  rw [sheafMap_eq, reverseMap]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← (etaleAssociatedFunctor Z t.cover).map_comp_assoc, hc, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, IsIso.hom_inv_id]

/-- If `c'` followed by the coefficient map is `n`, the reverse map followed by the transport
map is `n`. -/
theorem reverseMap_sheafMap (t : EtaleTransportDatum (R := R) f Y Y' M M')
    (hY : IsFiniteGeometricTorsor X Y) (hY' : IsFiniteGeometricTorsor Z Y')
    (c' : (Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M' ⟶
      (Action.res (ModuleCat.{u} R) t.toSourceGroup).obj M)
    (n : ℕ) (h : c'.hom ≫ t.coefficient = n • 𝟙 M'.V) :
    t.reverseMap hY c' ≫ t.sheafMap hY' = n • 𝟙 _ := by
  have := t.isIso_sourceComparison hY
  have := t.isIso_targetComparison hY'
  have hc : c' ≫ t.coefficientHom = n • 𝟙 _ := by
    apply Action.Hom.ext
    rw [Action.comp_hom, Action.nsmul_hom, Action.id_hom]
    exact h
  rw [sheafMap_eq, reverseMap]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← (etaleAssociatedFunctor Z t.cover).map_comp_assoc, hc, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, IsIso.hom_inv_id]

end Langlands.Shimura.Coefficients.EtaleTransportDatum
