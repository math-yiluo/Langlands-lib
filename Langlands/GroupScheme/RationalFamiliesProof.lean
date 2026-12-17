import Langlands.GroupScheme.RationalFamilies
import Langlands.GroupScheme.RelativeIdentityComponent.OpenGeometry
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeMaps

/-! # Families through the identity component -/

noncomputable section
universe u
open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme

open IdentityComponent GaloisPointComparison

variable {K : Type u} [Field K] (G : GroupScheme (Spec (CommRingCat.of K)))

private theorem affineFamily [IsAffine G.X.left] [IsIntegral G.X.left] :
    let k := CommAlgCat.of (CommRingCat.of K) K
    ∃ (A : CommAlgCat.{u} (CommRingCat.of K)) (_ : IsDomain A) (y : G.affinePoints A),
      ∀ x : G.affinePoints k, ∃ f : A ⟶ k, G.affinePointMap f y = x := by
  intro k
  let A := CommAlgCat.of (CommRingCat.of K) (AffineCoordinateRing K G.X)
  refine ⟨A, inferInstanceAs (IsDomain Γ(G.X.left, ⊤)), (affineSchemeOverIso K G.X).inv, ?_⟩
  intro x
  let f := (affineSchemePointEquiv K G.X K x).toAlgHom
  refine ⟨CommAlgCat.ofHom f, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ G.X.left.isoSpec.inv = x.left
  erw [show Spec.map (CommRingCat.ofHom f.toRingHom) = x.left ≫ G.X.left.isoSpec.hom from
    affineSchemePointEquiv_spec K K (X := G.X) x, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem sameComponent [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (A : CommAlgCat.{u} (CommRingCat.of K)) [IsDomain A]
    (f g : A ⟶ CommAlgCat.of (CommRingCat.of K) K) (y : G.affinePoints A) :
    rationalComponentProjection G ((rationalCoeffEquiv K G).symm (G.affinePointMap f y)) =
      rationalComponentProjection G ((rationalCoeffEquiv K G).symm (G.affinePointMap g y)) := by
  let T := (algSpec (CommRingCat.of K)).obj (Opposite.op A)
  have : PreconnectedSpace T.left := inferInstanceAs (PreconnectedSpace (Spec (CommRingCat.of A)))
  have hp (v : G.affinePoints (CommAlgCat.of (CommRingCat.of K) K)) :
      ((rationalCoeffEquiv K G).symm v).left = v.left := by
    rw [← rationalCoeffEquiv_left K G, MulEquiv.apply_symm_apply]
  apply (rationalComponentEmbedding G).injective
  rw [rationalComponentEmbedding_projection, rationalComponentEmbedding_projection]
  unfold pointComponent
  rw [hp, hp]
  have h (a b : T.left) : ConnectedComponents.mk a = ConnectedComponents.mk b := by
    rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  exact congrArg y.left.continuous.connectedComponentsMap
    (h (((algSpec _).map f.op).left (basePoint K)) (((algSpec _).map g.op).left (basePoint K)))

private theorem neutralFamily [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (x : rationalPoints G) (hx : rationalComponentProjection G x = 1) :
    let k := CommAlgCat.of (CommRingCat.of K) K
    ∃ (A : CommAlgCat.{u} (CommRingCat.of K)) (_ : IsDomain A) (f g : A ⟶ k) (y : G.affinePoints A),
      G.affinePointMap f y = rationalCoeffEquiv K G x ∧ G.affinePointMap g y = 1 := by
  intro k
  rw [← MonoidHom.mem_ker, ker_rationalComponentProjection, mem_rationalIdentitySubgroup] at hx
  obtain ⟨x', rfl⟩ := hx
  let J := identityComponent G
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsIntegral J.X.left :=
    P2MW.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral.S17A0.isIntegral_of_smooth_of_connectedSpace J.X.hom
  obtain ⟨A, hA, y, h⟩ := affineFamily J
  obtain ⟨f, hf⟩ := h (rationalCoeffEquiv K J x')
  obtain ⟨g, hg⟩ := h 1
  let i := identityComponentι G
  have nat (r : A ⟶ k) :
      G.affinePointMap r (J.affinePointsTarget i A y) =
        J.affinePointsTarget i k (J.affinePointMap r y) :=
    DFunLike.congr_fun (affinePointsTarget_naturality J i r) y
  refine ⟨A, hA, f, g, J.affinePointsTarget i A y, ?_, ?_⟩
  · rw [nat, hf]
    apply Over.OverMorphism.ext
    rw [affinePointsTarget_apply, Over.comp_left, rationalCoeffEquiv_left, rationalCoeffEquiv_left]
    rfl
  · rw [nat, hg, map_one]

/-- Integral affine families lie in one component, and the identity component
itself gives a family through any neutral point and the identity. -/
theorem rationalFamilies : RationalFamiliesStatement.{u} := by
  intro K _ G _ _ F e k x
  constructor
  · intro hx Λ _ φ hφ
    obtain ⟨A, hA, f, g, y, hf, hg⟩ := neutralFamily G x hx
    have h (r : A ⟶ k) :
        F.map r (e.hom.app A y) = e.hom.app k (G.affinePointMap r y) :=
      ConcreteCategory.congr_hom (e.hom.naturality r).symm y
    have he := hφ A f g (e.hom.app A y)
    rw [h, h, hf, hg] at he
    exact he.trans (map_one (φ.comp (e.hom.app k).hom))
  · intro h
    let φ := (rationalComponentProjection G).comp
      ((rationalCoeffEquiv K G).symm.toMonoidHom.comp (e.inv.app k).hom)
    have hφ (A : CommAlgCat.{u} (CommRingCat.of K)) [IsDomain A]
        (f g : A ⟶ k) (y : F.obj A) : φ (F.map f y) = φ (F.map g y) := by
      have nat (r : A ⟶ k) :
          e.inv.app k (F.map r y) = G.affinePointMap r (e.inv.app A y) :=
        ConcreteCategory.congr_hom (e.inv.naturality r) y
      change rationalComponentProjection G ((rationalCoeffEquiv K G).symm (e.inv.app k _)) =
        rationalComponentProjection G ((rationalCoeffEquiv K G).symm (e.inv.app k _))
      rw [nat, nat]
      exact sameComponent G A f g _
    have he := h φ hφ
    change rationalComponentProjection G ((rationalCoeffEquiv K G).symm
      (e.inv.app k (e.hom.app k (rationalCoeffEquiv K G x)))) = 1 at he
    have hi (y : G.affinePoints k) : e.inv.app k (e.hom.app k y) = y :=
      ConcreteCategory.congr_hom (e.hom_inv_id_app k) y
    rwa [hi, MulEquiv.symm_apply_apply] at he

end Langlands.GroupScheme
