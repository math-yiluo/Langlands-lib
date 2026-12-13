import Langlands.GroupScheme.AffineIdentityCotangentStatement
import Langlands.AlgebraicGeometry.RelativeDifferentialsAffineSectionGenerators
import Langlands.RingTheory.Smooth.AugmentationCotangentDifferentials

/-! # The natural cotangent comparison via Hopf spectra -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings

namespace Langlands.GroupScheme.AffineIdentityComparison

open Langlands.Scheme Langlands.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

section Spec

variable {R A : CommRingCat.{u}} [Algebra R A] (ε : A →ₐ[R] R)

local notation "π" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "ι" => CommRingCat.ofHom ε.toRingHom
local notation "Ω" => ModuleCat.of A (KaehlerDifferential R A)

private def fibreIso :
    (ModuleCat.extendScalars (ι).hom).obj Ω ≅
      moduleSpecΓFunctor.obj ((pullback (Spec.map ι)).obj (relativeDifferentials π)) := by
  letI := relativeDifferentialsSpecMapIsIso R A
  exact (ModuleCat.extendScalars (ι).hom).mapIso (tilde.isoTop Ω) ≪≫
    affineScalarSectionsIso ι (tilde Ω) ≪≫
    (pullback (Spec.map ι) ⋙ moduleSpecΓFunctor).mapIso
      (asIso (relativeDifferentialsSpecMap R A))

private def fibreEquiv :
    (RingHom.ker ε.toRingHom).Cotangent ≃ₗ[R]
      moduleSpecΓFunctor.obj ((pullback (Spec.map ι)).obj (relativeDifferentials π)) := by
  letI := ε.toRingHom.toAlgebra
  letI : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r => (ε.commutes r).symm
  exact (Algebra.AugmentationCotangent.cotangentEquivTensor R A).trans
    (fibreIso ε).toLinearEquiv

private theorem fibreEquiv_class (x : RingHom.ker ε.toRingHom) :
    fibreEquiv ε ((RingHom.ker ε.toRingHom).toCotangent x) =
      sectionPullbackLE (Spec.map ι) (relativeDifferentials π) (U := ⊤) (V := ⊤) le_top
        ((relativeDifferentialsDerivation π).app ⊤
          ((AlgebraicGeometry.Scheme.ΓSpecIso A).inv x.val)) := by
  let := relativeDifferentialsSpecMapIsIso R A
  change (moduleSpecΓFunctor.map ((pullback (Spec.map ι)).map (relativeDifferentialsSpecMap R A)))
    (affineScalarSectionsMap ι (tilde Ω) (((ModuleCat.extendScalars (ι).hom).map
      (tilde.isoTop Ω).hom) ((1 : R) ⊗ₜ[A,(ι).hom] KaehlerDifferential.D R A x.val))) = _
  rw [ModuleCat.ExtendScalars.map_tmul, affineScalarSectionsMap_one_tmul,
    affineSectionsPullbackMap_eq _ _ le_top]
  erw [pullback_map_app_sectionPullbackLE]
  exact congrArg (sectionPullbackLE (Spec.map ι) (relativeDifferentials π) (U := ⊤) (V := ⊤) le_top)
    (relativeDifferentialsSpecMap_adjoint_D R A x.val)

end Spec

section Group

variable {S : AlgebraicGeometry.Scheme.{u}} {G H : GroupScheme S}

/-- The pullback to the identity of the differential of a global function. -/
private def atOne (G : GroupScheme S) (x : Γ(G.X.left, ⊤)) : Γ(G.cotangentAtIdentity, ⊤) :=
  sectionPullbackLE G.identitySection (relativeDifferentials G.X.hom) (U := ⊤) (V := ⊤)
    le_top ((relativeDifferentialsDerivation G.X.hom).app ⊤ x)

private theorem atOne_map (f : G ⟶ H) (x : Γ(H.X.left, ⊤)) :
    (cotangentMap f).app ⊤ (atOne H x) = atOne G (f.hom.hom.left.appTop x) := by
  let g := f.hom.hom.left
  let M := relativeDifferentials H.X.hom
  let N := relativeDifferentials G.X.hom
  let d := (relativeDifferentialsDerivation H.X.hom).app ⊤ x
  let p := relativeDifferentialsMap g f.hom.hom.w
  change ((pullback G.identitySection).map p).app ⊤
    (((pullbackComp G.identitySection g).inv.app M).app ⊤
      (((pullbackCongr (identitySection_naturality f)).inv.app M).app ⊤
        (sectionPullbackLE H.identitySection M (U := ⊤) (V := ⊤) le_top d))) = _
  rw [pullbackCongr_inv_sectionPullbackLE _ _ le_top,
    pullbackComp_inv_sectionPullbackLE _ _ _ (U := ⊤) le_top le_top,
    pullback_map_app_sectionPullbackLE, app_sectionPullbackLE_eq_adjoint]
  dsimp only [p, d]
  rw [relativeDifferentialsMap_adjoint_app]
  change sectionPullbackLE G.identitySection N (U := ⊤) (V := ⊤) le_top
    (N.presheaf.map (𝟙 (op ⊤)) _) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

end Group

section Hopf

/-- Keep the commutative ring instance from the bundled base, as for affine coordinates. -/
private abbrev HopfCat (R : CommRingCat.{u}) := CommHopfAlgCat.{u} R

variable {k : Type u} [Field k]
local notation "K" => CommRingCat.of k
local notation "SpecH" => hopfSpec K

private abbrev spectrum (A : HopfCat K) : GroupScheme (Spec K) :=
  (SpecH).obj (op A)

private def spectrumMap {A B : HopfCat K} (φ : B ⟶ A) :
    spectrum A ⟶ spectrum B := (SpecH).map φ.op

private def hopfEquiv (A : HopfCat K) :
    (RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom).Cotangent ≃ₗ[k]
      (sectionsFunctor k).obj (cotangentAtIdentity (spectrum A)) :=
  fibreEquiv (R := K) (A := CommRingCat.of A) (Bialgebra.counitAlgHom k A)

private def onSpec (A : HopfCat K) (x : A) :
    Γ((spectrum A).X.left, ⊤) :=
  (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).inv x

private theorem onSpec_map {A B : HopfCat K} (φ : B ⟶ A) (x : B) :
    onSpec A (φ.hom.toAlgHom x) = (spectrumMap φ).hom.hom.left.appTop (onSpec B x) := by
  let ψ : CommRingCat.of B ⟶ CommRingCat.of A := CommRingCat.ofHom φ.hom.toAlgHom.toRingHom
  exact congrArg (fun q : CommRingCat.of B ⟶ Γ(Spec (CommRingCat.of A), ⊤) => q x)
    (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality ψ)

private def sectionD (G : GroupScheme (Spec K)) (x : Γ(G.X.left, ⊤)) :
    (sectionsFunctor k).obj G.cotangentAtIdentity := atOne G x

private theorem sectionD_map {G H : GroupScheme (Spec K)} (f : G ⟶ H) (x : Γ(H.X.left, ⊤)) :
    (sectionsFunctor k).map (cotangentMap f) (sectionD H x) =
      sectionD G (f.hom.hom.left.appTop x) := atOne_map f x

private theorem hopfEquiv_class (A : HopfCat K)
    (x : RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) :
    hopfEquiv A ((RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom).toCotangent x) =
      sectionD (spectrum A) (onSpec A x.val) :=
  fibreEquiv_class (R := K) (A := CommRingCat.of A) (Bialgebra.counitAlgHom k A) x

private theorem hopf_naturality {A B : HopfCat K} (φ : B ⟶ A)
    (x : RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)
    (y : RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) (hy : y.val = φ.hom.toAlgHom x.val) :
    hopfEquiv A ((RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom).toCotangent y) =
      (sectionsFunctor k).map (cotangentMap (spectrumMap φ))
        (hopfEquiv B ((RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom).toCotangent x)) := by
  exact (hopfEquiv_class A y).trans
    ((congrArg (sectionD (spectrum A)) ((congrArg (onSpec A) hy).trans (onSpec_map φ x.val))).trans
      ((sectionD_map (spectrumMap φ) (onSpec B x.val)).symm.trans
        (congrArg ((sectionsFunctor k).map (cotangentMap (spectrumMap φ)))
          (hopfEquiv_class B x).symm)))

end Hopf

section Transport

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

private def sectionsIso {G H : GroupScheme S} (e : G ≅ H) :
    (sectionsFunctor k).obj G.cotangentAtIdentity ≅
      (sectionsFunctor k).obj H.cotangentAtIdentity where
  hom := (sectionsFunctor k).map (cotangentMap e.inv)
  inv := (sectionsFunctor k).map (cotangentMap e.hom)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← cotangentMap_comp, e.hom_inv_id,
      cotangentMap_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, ← cotangentMap_comp, e.inv_hom_id,
      cotangentMap_id, CategoryTheory.Functor.map_id]

private theorem sectionsIso_map {G H G' H' : GroupScheme S}
    (e : G' ≅ G) (d : H' ≅ H) (f : G ⟶ H) (f' : G' ⟶ H')
    (w : f' = e.hom ≫ f ≫ d.inv)
    (x : (sectionsFunctor k).obj H'.cotangentAtIdentity) :
    (sectionsIso e).toLinearEquiv ((sectionsFunctor k).map (cotangentMap f') x) =
      (sectionsFunctor k).map (cotangentMap f) ((sectionsIso d).toLinearEquiv x) := by
  change (sectionsFunctor k).map (cotangentMap e.inv) _ =
    (sectionsFunctor k).map (cotangentMap f) ((sectionsFunctor k).map (cotangentMap d.inv) x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← cotangentMap_comp, ← cotangentMap_comp, w, Iso.inv_hom_id_assoc]

open AffineCoordinates AffineHopfMorphism

private def coordinateIso (G : GroupScheme S) [IsAffine G.X.left] :
    spectrum (hopfAlgebra G) ≅ G := hopfSpecIso G

private def viaSpec {G : GroupScheme S} {A : HopfCat (CommRingCat.of k)}
    (e : spectrum A ≅ G) :
    (RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom).Cotangent ≃ₗ[k]
      (sectionsFunctor k).obj G.cotangentAtIdentity :=
  (hopfEquiv A).trans (sectionsIso e).toLinearEquiv

/-- Compare on the Hopf spectrum and then pull back along the inverse coordinate isomorphism. -/
private def comparison (G : CommGroupScheme S) [IsAffine G.toGrp.X.left] :
    (augmentation G).Cotangent ≃ₗ[k] omega G :=
  viaSpec (coordinateIso G.toGrp)

private theorem map_class {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (I : Ideal A) (J : Ideal B) (a : A →ₐ[k] B)
    (h : I ≤ J.comap a) (x : I) :
    ∃ y : J, y.val = a x.val ∧ Ideal.mapCotangent I J a h (I.toCotangent x) = J.toCotangent y :=
  ⟨⟨a x.val, h x.property⟩, rfl, Ideal.mapCotangent_toCotangent I J a h x⟩

local notation "K" => CommRingCat.of k
local notation "I(" A ")" => RingHom.ker (AlgHom.toRingHom (Bialgebra.counitAlgHom k A))

private theorem hopf_map {A B : HopfCat K}
    (φ : B ⟶ A) (h : I(B) ≤ (I(A)).comap φ.hom.toAlgHom) (x : I(B)) :
    hopfEquiv A (Ideal.mapCotangent (R := k) (I(B)) (I(A)) φ.hom.toAlgHom h ((I(B)).toCotangent x)) =
      (sectionsFunctor k).map (cotangentMap (spectrumMap φ))
        (hopfEquiv B ((I(B)).toCotangent x)) := by
  obtain ⟨y, hy, hx⟩ := map_class (I(B)) (I(A)) φ.hom.toAlgHom h x
  exact (congrArg (hopfEquiv A) hx).trans (hopf_naturality φ x y hy)

private theorem trans_map {G H G' H' : GroupScheme S}
    (e : G' ≅ G) (d : H' ≅ H) (f : G ⟶ H) (f' : G' ⟶ H')
    (w : f' = e.hom ≫ f ≫ d.inv)
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (a : M ≃ₗ[k] (sectionsFunctor k).obj G'.cotangentAtIdentity)
    (b : N ≃ₗ[k] (sectionsFunctor k).obj H'.cotangentAtIdentity)
    (m : M) (n : N) (h : a m = (sectionsFunctor k).map (cotangentMap f') (b n)) :
    (a.trans (sectionsIso e).toLinearEquiv) m =
      (sectionsFunctor k).map (cotangentMap f) ((b.trans (sectionsIso d).toLinearEquiv) n) :=
  (congrArg (sectionsIso e).toLinearEquiv h).trans (sectionsIso_map e d f f' w (b n))

private theorem hopf_inclusion {A B : HopfCat K} (φ : B ⟶ A) :
    I(B) ≤ (I(A)).comap φ.hom.toAlgHom :=
  fun a ha => (CoalgHomClass.counit_comp_apply φ.hom a).trans ha

private def hopfPull {A B : HopfCat K} (φ : B ⟶ A) :
    (I(B)).Cotangent →ₗ[k] (I(A)).Cotangent :=
  Ideal.mapCotangent _ _ φ.hom.toAlgHom (hopf_inclusion φ)

private theorem transport_map {G H : GroupScheme S}
    {A B : HopfCat K}
    (e : spectrum A ≅ G) (d : spectrum B ≅ H)
    (f : G ⟶ H) (φ : B ⟶ A) (w : spectrumMap φ = e.hom ≫ f ≫ d.inv)
    (x : I(B)) :
    viaSpec e
      (hopfPull φ ((I(B)).toCotangent x)) =
      (sectionsFunctor k).map (cotangentMap f)
        (viaSpec d ((I(B)).toCotangent x)) := by
  exact trans_map e d f (spectrumMap φ) w (hopfEquiv A) (hopfEquiv B)
    (hopfPull φ ((I(B)).toCotangent x))
    ((I(B)).toCotangent x) (hopf_map φ (hopf_inclusion φ) x)

private theorem coordinates_map {G H : GroupScheme S} [IsAffine G.X.left]
    [IsAffine H.X.left] (f : G ⟶ H) :
    spectrumMap (AffineHopfMorphism.pullback f) =
      (coordinateIso G).hom ≫ f ≫ (coordinateIso H).inv :=
  pullback_map f

private theorem pull_eq (G H : CommGroupScheme S) [IsAffine G.toGrp.X.left]
    [IsAffine H.toGrp.X.left] (f : G ⟶ H) :
    pullCotangent G H f = hopfPull (AffineHopfMorphism.pullback (CommGroupScheme.groupHom f)) :=
  rfl

private theorem coordinate_transport {G H : GroupScheme S}
    [IsAffine G.X.left] [IsAffine H.X.left] (f : G ⟶ H) (x : (I(hopfAlgebra H)).Cotangent) :
    viaSpec (coordinateIso G)
      (hopfPull (AffineHopfMorphism.pullback f) x) =
      (sectionsFunctor k).map (cotangentMap f)
        (viaSpec (coordinateIso H) x) := by
  obtain ⟨x, rfl⟩ := (I(hopfAlgebra H)).toCotangent_surjective x
  exact transport_map (coordinateIso G) (coordinateIso H) f _ (coordinates_map f) x

-- Separate the two definitional identifications to keep kernel reduction local.
private theorem comparison_eq (G : CommGroupScheme S) [IsAffine G.toGrp.X.left]
    (x : (augmentation G).Cotangent) :
    comparison G x = viaSpec (coordinateIso G.toGrp) x := rfl

private theorem pull_apply (G H : CommGroupScheme S) [IsAffine G.toGrp.X.left]
    [IsAffine H.toGrp.X.left] (f : G ⟶ H) (x : (augmentation H).Cotangent) :
    pullCotangent G H f x = hopfPull (AffineHopfMorphism.pullback (CommGroupScheme.groupHom f)) x :=
  congrArg (fun p : (augmentation H).Cotangent →ₗ[k] (augmentation G).Cotangent => p x)
    (pull_eq G H f)

private theorem comparison_map (G H : CommGroupScheme S) [IsAffine G.toGrp.X.left]
    [IsAffine H.toGrp.X.left] (f : G ⟶ H) (x : (augmentation H).Cotangent) :
    comparison G (pullCotangent G H f x) =
      (sectionsFunctor k).map (cotangentMap (CommGroupScheme.groupHom f))
        (comparison H x) := by
  rw [comparison_eq, comparison_eq, pull_apply]
  exact coordinate_transport (CommGroupScheme.groupHom f) x

end Transport

/-- For every affine commutative group scheme over a field, the augmentation quotient
identifies naturally with the sections of the identity cotangent sheaf. -/
theorem affineIdentityCotangent : AffineIdentityCotangentStatement.{u} := by
  intro k _
  refine ⟨fun G _ => comparison G, ?_⟩
  intro G H _ _ f x
  exact comparison_map G H f x

end Langlands.GroupScheme.AffineIdentityComparison
