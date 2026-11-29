import Langlands.AlgebraicGeometry.RelativeFormTransport
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Langlands.AlgebraicGeometry.SmoothRelationGoodPointEtale

/-! # Transport of relative differential forms on affine charts as Kähler maps -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Scheme

open Langlands.Scheme.Modules

attribute [local instance] SMulCommClass.of_commMonoid

variable {X Y S T : AlgebraicGeometry.Scheme.{u}}

section Ext

variable {fY : Y ⟶ S} {US : S.Opens} {W : Y.Opens}
  (hUS : IsAffineOpen US) (hW : IsAffineOpen W) (hWS : W ≤ fY ⁻¹ᵁ US)

include hUS hW hWS in
/-- On an affine chart over an affine open of the base, the differentials of sections span the
sections of the relative differentials. -/
theorem span_range_relativeDifferentialsDerivation :
    Submodule.span Γ(Y, W)
      (Set.range fun a : Γ(Y, W) => (relativeDifferentialsDerivation fY).app W a) = ⊤ := by
  let := (fY.appLE US W hWS).hom.toAlgebra
  let e := (relativeDifferentialsSectionsIso fY hUS hW hWS).toLinearEquiv
  have h2 : (Set.range fun a : Γ(Y, W) => (relativeDifferentialsDerivation fY).app W a) =
      e.symm '' Set.range (KaehlerDifferential.D Γ(S, US) Γ(Y, W)) := by
    ext m
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, relativeDifferentialsSectionsIso_inv_D fY hUS hW hWS a⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (relativeDifferentialsSectionsIso_inv_D fY hUS hW hWS a).symm⟩
  rw [h2, show (⇑e.symm) = ⇑(e.symm.toLinearMap) from rfl, Submodule.span_image,
    KaehlerDifferential.span_range_derivation, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.symm.surjective]

include hUS hW hWS in
/-- Two semilinear maps out of the sections of the relative differentials on an affine chart
agree as soon as they agree on the differentials of sections. -/
theorem relativeDifferentials_semilinearMap_ext {B : Type*} [Semiring B]
    {σ : Γ(Y, W) →+* B} {N : Type*} [AddCommMonoid N] [Module B N]
    {F F' : Γ(relativeDifferentials fY, W) →ₛₗ[σ] N}
    (h : ∀ a, F ((relativeDifferentialsDerivation fY).app W a) =
      F' ((relativeDifferentialsDerivation fY).app W a)) : F = F' :=
  LinearMap.ext_on_range (span_range_relativeDifferentialsDerivation hUS hW hWS) h

end Ext

/-- Two morphisms that are equal have the same section maps between two opens. -/
lemma appLE_eq_of_eq {φ ψ : X ⟶ Y} (hφψ : φ = ψ) {U : Y.Opens} {V : X.Opens} (e : V ≤ φ ⁻¹ᵁ U)
    (e' : V ≤ ψ ⁻¹ᵁ U) : φ.appLE U V e = ψ.appLE U V e' := by
  subst hφψ
  rfl

section Square

variable (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S} (w : g ≫ fY = fX ≫ b)
  {US : S.Opens} {UT : T.Opens} {W : Y.Opens} {V : X.Opens}
  (hTS : UT ≤ b ⁻¹ᵁ US) (hWS : W ≤ fY ⁻¹ᵁ US) (hVT : V ≤ fX ⁻¹ᵁ UT) (h : V ≤ g ⁻¹ᵁ W)

include w in
/-- The square of section rings attached to a commutative square of schemes commutes. -/
lemma appLE_comp_appLE_of_comm :
    fY.appLE US W hWS ≫ g.appLE W V h = b.appLE US UT hTS ≫ fX.appLE UT V hVT := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_of_eq w _ _

variable (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT) (hW : IsAffineOpen W)
  (hV : IsAffineOpen V)

/-- On affine charts, transport of relative one-forms along a commutative square is the Kähler
map of the square of section rings. -/
theorem relativeDifferentialsSectionsIso_formTransport (m : Γ(relativeDifferentials fY, W)) :
    letI := (fY.appLE US W hWS).hom.toAlgebra
    letI := (fX.appLE UT V hVT).hom.toAlgebra
    letI := (b.appLE US UT hTS).hom.toAlgebra
    letI := (g.appLE W V h).hom.toAlgebra
    letI : Algebra Γ(S, US) Γ(X, V) := (fY.appLE US W hWS ≫ g.appLE W V h).hom.toAlgebra
    haveI : IsScalarTower Γ(S, US) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
    haveI : IsScalarTower Γ(S, US) Γ(T, UT) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm g b w hTS hWS hVT h))
    (relativeDifferentialsSectionsIso fX hUT hV hVT).hom (formTransport g b w h m) =
      KaehlerDifferential.map Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V)
        ((relativeDifferentialsSectionsIso fY hUS hW hWS).hom m) := by
  let := (fY.appLE US W hWS).hom.toAlgebra
  let := (fX.appLE UT V hVT).hom.toAlgebra
  let := (b.appLE US UT hTS).hom.toAlgebra
  let := (g.appLE W V h).hom.toAlgebra
  let : Algebra Γ(S, US) Γ(X, V) := (fY.appLE US W hWS ≫ g.appLE W V h).hom.toAlgebra
  have : IsScalarTower Γ(S, US) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, US) Γ(T, UT) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm g b w hTS hWS hVT h))
  let F : Γ(relativeDifferentials fY, W) →ₛₗ[(g.appLE W V h).hom]
      Ω[Γ(X, V)⁄Γ(T, UT)] :=
    (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.toLinearMap.comp
      (formTransport g b w h)
  let F' : Γ(relativeDifferentials fY, W) →ₛₗ[(g.appLE W V h).hom]
      Ω[Γ(X, V)⁄Γ(T, UT)] :=
    { toFun := fun m => KaehlerDifferential.map Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V)
        ((relativeDifferentialsSectionsIso fY hUS hW hWS).hom m)
      map_add' := fun m m' => by simp only [map_add]
      map_smul' := fun a m => by
        rw [map_smul, map_smul]
        exact (algebraMap_smul Γ(X, V) a _).symm }
  have hFF : F = F' := relativeDifferentials_semilinearMap_ext hUS hW hWS fun a => by
    change (relativeDifferentialsSectionsIso fX hUT hV hVT).hom
        (formTransport g b w h ((relativeDifferentialsDerivation fY).app W a)) =
      KaehlerDifferential.map Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V)
        ((relativeDifferentialsSectionsIso fY hUS hW hWS).hom
          ((relativeDifferentialsDerivation fY).app W a))
    rw [formTransport_D, relativeDifferentialsSectionsIso_D, relativeDifferentialsSectionsIso_D,
      KaehlerDifferential.map_D]
    rfl
  exact LinearMap.congr_fun hFF m

end Square

section Pushout

variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B] [Algebra A B] [Algebra R B]
  [IsScalarTower R A B] [IsScalarTower R S B]

/-- For a pushout square of rings the Kähler map is a base change along `A → B`. -/
theorem isBaseChange_map_of_isPushout [Algebra.IsPushout R S A B] :
    IsBaseChange B (KaehlerDifferential.map R S A B) := by
  refine IsBaseChange.of_equiv (KaehlerDifferential.tensorKaehlerEquiv R S A B) ?_
  intro x
  have : ((KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap.restrictScalars A).comp
      (TensorProduct.mk A B Ω[A⁄R] 1) = KaehlerDifferential.map R S A B := by
    ext a
    simp
  exact congr($this x)

end Pushout

section PushoutBasis

variable {g : X ⟶ Y} {b : T ⟶ S} {fX : X ⟶ T} {fY : Y ⟶ S} (w : g ≫ fY = fX ≫ b)
  {US : S.Opens} {UT : T.Opens} {W : Y.Opens} {V : X.Opens}
  {hTS : UT ≤ b ⁻¹ᵁ US} {hWS : W ≤ fY ⁻¹ᵁ US} {hVT : V ≤ fX ⁻¹ᵁ UT} {h : V ≤ g ⁻¹ᵁ W}
  (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT) (hW : IsAffineOpen W) (hV : IsAffineOpen V)
  (hP : IsPushout (fY.appLE US W hWS) (b.appLE US UT hTS) (g.appLE W V h) (fX.appLE UT V hVT))
  {κ : Type*}

/-- If the square of section rings of a commutative square of schemes is a pushout, transport
sends a basis of the relative one-forms on `W` to a basis of the relative one-forms on `V`. -/
def pushoutTransportBasis (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W)) :
    Module.Basis κ Γ(X, V) Γ(relativeDifferentials fX, V) :=
  letI := (fY.appLE US W hWS).hom.toAlgebra
  letI := (fX.appLE UT V hVT).hom.toAlgebra
  letI := (b.appLE US UT hTS).hom.toAlgebra
  letI := (g.appLE W V h).hom.toAlgebra
  letI : Algebra Γ(S, US) Γ(X, V) := (fY.appLE US W hWS ≫ g.appLE W V h).hom.toAlgebra
  haveI : IsScalarTower Γ(S, US) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower Γ(S, US) Γ(T, UT) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm g b w hTS hWS hVT h))
  haveI : Algebra.IsPushout Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V) :=
    (CommRingCat.isPushout_iff_isPushout.mp hP).symm
  ((isBaseChange_map_of_isPushout Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V)).basis
    (η.map (relativeDifferentialsSectionsIso fY hUS hW hWS).toLinearEquiv)).map
    (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.symm

theorem pushoutTransportBasis_apply (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W))
    (i : κ) : pushoutTransportBasis w hUS hUT hW hV hP η i = formTransport g b w h (η i) := by
  let := (fY.appLE US W hWS).hom.toAlgebra
  let := (fX.appLE UT V hVT).hom.toAlgebra
  let := (b.appLE US UT hTS).hom.toAlgebra
  let := (g.appLE W V h).hom.toAlgebra
  let : Algebra Γ(S, US) Γ(X, V) := (fY.appLE US W hWS ≫ g.appLE W V h).hom.toAlgebra
  have : IsScalarTower Γ(S, US) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, US) Γ(T, UT) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm g b w hTS hWS hVT h))
  have : Algebra.IsPushout Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V) :=
    (CommRingCat.isPushout_iff_isPushout.mp hP).symm
  apply (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.injective
  change (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv
      ((relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.symm
        ((isBaseChange_map_of_isPushout Γ(S, US) Γ(T, UT) Γ(Y, W) Γ(X, V)).basis
          (η.map (relativeDifferentialsSectionsIso fY hUS hW hWS).toLinearEquiv) i)) = _
  rw [LinearEquiv.apply_symm_apply, IsBaseChange.basis_apply, Module.Basis.map_apply]
  exact (relativeDifferentialsSectionsIso_formTransport g b w hTS hWS hVT h hUS hUT hW hV
    (η i)).symm

end PushoutBasis

section PullbackBasis

variable {g : X ⟶ Y} {b : T ⟶ S} {fX : X ⟶ T} {fY : Y ⟶ S} (H : IsPullback g fX fY b)
  {US : S.Opens} {UT : T.Opens} {W : Y.Opens} {V : X.Opens}
  (hTS : UT ≤ b ⁻¹ᵁ US) (hWS : W ≤ fY ⁻¹ᵁ US) (hVeq : V = g ⁻¹ᵁ W ⊓ fX ⁻¹ᵁ UT)
  (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT) (hW : IsAffineOpen W) {κ : Type*}

include H hTS hWS hVeq hUS hUT hW in
/-- In a pullback square, the open of the fibre product cut out by affine opens of the three
other corners lying over each other is affine. -/
lemma isAffineOpen_of_isPullback : IsAffineOpen V := by
  have : IsAffine US := hUS
  have : IsAffine UT := hUT
  have : IsAffine W := hW
  exact .of_isIso (Scheme.Hom.isPullback_resLE H hTS hWS hVeq).isoPullback.hom

include H hTS hWS hVeq hUS hUT hW in
/-- In a pullback square of schemes, the section rings of affine opens lying over each other
form a pushout square. -/
lemma isPushout_appLE_of_isPullback :
    IsPushout (fY.appLE US W hWS) (b.appLE US UT hTS) (g.appLE W V (hVeq.trans_le inf_le_left))
      (fX.appLE UT V (hVeq.trans_le inf_le_right)) :=
  (isIso_pushoutSection_iff H hTS hWS hVeq).mp
    (isIso_pushoutSection_of_isAffineOpen H hTS hWS hVeq hUS hUT hW)

/-- Transport along a pullback square of schemes sends a basis of the relative one-forms on an
affine open `W` to a basis of the relative one-forms on `g ⁻¹ᵁ W ⊓ fX ⁻¹ᵁ UT`. -/
def pullbackTransportBasis (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W)) :
    Module.Basis κ Γ(X, V) Γ(relativeDifferentials fX, V) :=
  pushoutTransportBasis H.w hUS hUT hW (isAffineOpen_of_isPullback H hTS hWS hVeq hUS hUT hW)
    (isPushout_appLE_of_isPullback H hTS hWS hVeq hUS hUT hW) η

theorem pullbackTransportBasis_apply (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W))
    (h : V ≤ g ⁻¹ᵁ W) (i : κ) :
    pullbackTransportBasis H hTS hWS hVeq hUS hUT hW η i = formTransport g b H.w h (η i) :=
  pushoutTransportBasis_apply H.w hUS hUT hW _ _ η i

end PullbackBasis

section SameBase

variable (g : X ⟶ Y) {fX : X ⟶ T} {fY : Y ⟶ T} (w : g ≫ fY = fX ≫ 𝟙 T)
  {UT : T.Opens} {W : Y.Opens} {V : X.Opens}
  (hWT : W ≤ fY ⁻¹ᵁ UT) (hVT : V ≤ fX ⁻¹ᵁ UT) (h : V ≤ g ⁻¹ᵁ W)

include w in
/-- The triangle of section rings attached to a morphism over a fixed base commutes. -/
lemma appLE_comp_appLE_of_comm_id :
    fY.appLE UT W hWT ≫ g.appLE W V h = fX.appLE UT V hVT := by
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_of_eq (w.trans (Category.comp_id fX)) _ _

variable (hUT : IsAffineOpen UT) (hW : IsAffineOpen W) (hV : IsAffineOpen V)

/-- On affine charts, transport of relative one-forms along a morphism over a fixed base is the
Kähler map of the section rings over the base. -/
theorem relativeDifferentialsSectionsIso_formTransport_id (m : Γ(relativeDifferentials fY, W)) :
    letI := (fY.appLE UT W hWT).hom.toAlgebra
    letI := (fX.appLE UT V hVT).hom.toAlgebra
    letI := (g.appLE W V h).hom.toAlgebra
    haveI : IsScalarTower Γ(T, UT) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm_id g w hWT hVT h)).symm
    (relativeDifferentialsSectionsIso fX hUT hV hVT).hom (formTransport g (𝟙 T) w h m) =
      KaehlerDifferential.map Γ(T, UT) Γ(T, UT) Γ(Y, W) Γ(X, V)
        ((relativeDifferentialsSectionsIso fY hUT hW hWT).hom m) := by
  let := (fY.appLE UT W hWT).hom.toAlgebra
  let := (fX.appLE UT V hVT).hom.toAlgebra
  let := (g.appLE W V h).hom.toAlgebra
  have : IsScalarTower Γ(T, UT) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm_id g w hWT hVT h)).symm
  let F : Γ(relativeDifferentials fY, W) →ₛₗ[(g.appLE W V h).hom]
      Ω[Γ(X, V)⁄Γ(T, UT)] :=
    (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.toLinearMap.comp
      (formTransport g (𝟙 T) w h)
  let F' : Γ(relativeDifferentials fY, W) →ₛₗ[(g.appLE W V h).hom]
      Ω[Γ(X, V)⁄Γ(T, UT)] :=
    { toFun := fun m => KaehlerDifferential.map Γ(T, UT) Γ(T, UT) Γ(Y, W) Γ(X, V)
        ((relativeDifferentialsSectionsIso fY hUT hW hWT).hom m)
      map_add' := fun m m' => by simp only [map_add]
      map_smul' := fun a m => by
        rw [map_smul, map_smul]
        exact (algebraMap_smul Γ(X, V) a _).symm }
  have hFF : F = F' := relativeDifferentials_semilinearMap_ext hUT hW hWT fun a => by
    change (relativeDifferentialsSectionsIso fX hUT hV hVT).hom
        (formTransport g (𝟙 T) w h ((relativeDifferentialsDerivation fY).app W a)) =
      KaehlerDifferential.map Γ(T, UT) Γ(T, UT) Γ(Y, W) Γ(X, V)
        ((relativeDifferentialsSectionsIso fY hUT hW hWT).hom
          ((relativeDifferentialsDerivation fY).app W a))
    rw [formTransport_D, relativeDifferentialsSectionsIso_D, relativeDifferentialsSectionsIso_D,
      KaehlerDifferential.map_D]
    rfl
  exact LinearMap.congr_fun hFF m

variable {κ : Type*}

/-- Transport along a morphism over a fixed base whose ring map of affine charts is formally
étale sends a basis of the relative one-forms to a basis. -/
def etaleTransportBasis (hE : (g.appLE W V h).hom.FormallyEtale)
    (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W)) :
    Module.Basis κ Γ(X, V) Γ(relativeDifferentials fX, V) :=
  letI := (fY.appLE UT W hWT).hom.toAlgebra
  letI := (fX.appLE UT V hVT).hom.toAlgebra
  letI := (g.appLE W V h).hom.toAlgebra
  haveI : IsScalarTower Γ(T, UT) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm_id g w hWT hVT h)).symm
  haveI : Algebra.FormallyEtale Γ(Y, W) Γ(X, V) := hE
  ((KaehlerDifferential.isBaseChange_of_formallyEtale Γ(T, UT) Γ(Y, W) Γ(X, V)).basis
    (η.map (relativeDifferentialsSectionsIso fY hUT hW hWT).toLinearEquiv)).map
    (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.symm

theorem etaleTransportBasis_apply (hE : (g.appLE W V h).hom.FormallyEtale)
    (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W)) (i : κ) :
    etaleTransportBasis g w hWT hVT h hUT hW hV hE η i = formTransport g (𝟙 T) w h (η i) := by
  let := (fY.appLE UT W hWT).hom.toAlgebra
  let := (fX.appLE UT V hVT).hom.toAlgebra
  let := (g.appLE W V h).hom.toAlgebra
  have : IsScalarTower Γ(T, UT) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm_id g w hWT hVT h)).symm
  have : Algebra.FormallyEtale Γ(Y, W) Γ(X, V) := hE
  apply (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.injective
  change (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv
      ((relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv.symm
        ((KaehlerDifferential.isBaseChange_of_formallyEtale Γ(T, UT) Γ(Y, W) Γ(X, V)).basis
          (η.map (relativeDifferentialsSectionsIso fY hUT hW hWT).toLinearEquiv) i)) = _
  rw [LinearEquiv.apply_symm_apply, IsBaseChange.basis_apply, Module.Basis.map_apply]
  exact (relativeDifferentialsSectionsIso_formTransport_id g w hWT hVT h hUT hW hV (η i)).symm

include hWT hUT hW hV in
/-- Jacobian criterion on affine charts: if the source is formally smooth over the base and
transport along `g` sends a basis of the relative one-forms on `W` to a basis on `V`, then the
ring map of `g` on these charts is formally étale. -/
theorem formallyEtale_of_formTransport_basis (hsm : (fX.appLE UT V hVT).hom.FormallySmooth)
    (η : Module.Basis κ Γ(Y, W) Γ(relativeDifferentials fY, W))
    (ψ : Module.Basis κ Γ(X, V) Γ(relativeDifferentials fX, V))
    (hψ : ∀ i, ψ i = formTransport g (𝟙 T) w h (η i)) :
    (g.appLE W V h).hom.FormallyEtale := by
  let := (fY.appLE UT W hWT).hom.toAlgebra
  let := (fX.appLE UT V hVT).hom.toAlgebra
  let := (g.appLE W V h).hom.toAlgebra
  have : IsScalarTower Γ(T, UT) Γ(Y, W) Γ(X, V) := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (appLE_comp_appLE_of_comm_id g w hWT hVT h)).symm
  have : Algebra.FormallySmooth Γ(T, UT) Γ(X, V) := hsm
  change Algebra.FormallyEtale Γ(Y, W) Γ(X, V)
  apply Langlands.AlgebraicGeometry.SmoothRelationGoodPoint.formallyEtale_of_bijective_mapBaseChange
    (A := Γ(T, UT))
  let η' := η.map (relativeDifferentialsSectionsIso fY hUT hW hWT).toLinearEquiv
  let ψ' := ψ.map (relativeDifferentialsSectionsIso fX hUT hV hVT).toLinearEquiv
  have hmap : KaehlerDifferential.mapBaseChange Γ(T, UT) Γ(Y, W) Γ(X, V) =
      ((η'.baseChange Γ(X, V)).equiv ψ' (Equiv.refl κ)).toLinearMap := by
    refine (η'.baseChange Γ(X, V)).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.baseChange_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
      Module.Basis.map_apply, Module.Basis.map_apply, hψ]
    exact (relativeDifferentialsSectionsIso_formTransport_id g w hWT hVT h hUT hW hV (η i)).symm
  rw [hmap]
  exact LinearEquiv.bijective _

end SameBase

end Langlands.Scheme
