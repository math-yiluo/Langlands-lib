import Langlands.Ngo.ToralScalarExtension
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.Reductive.TypeD4LeafCoweightOrbits

/-! # Automorphisms of the split toral quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v w z

namespace Langlands.Ngo

variable (R : Type u) [CommRing R]

section Functions

variable {X : Type v} [AddCommGroup X] {ι : Type w} {Y : Type z} [AddCommGroup Y]
    (P : RootDatum ι X Y)

/-- The left action on toral functions induced by the given action on characters. -/
def toralTransport : P.Aut →* (toralAlgebra R X →ₐ[R] toralAlgebra R X) where
  toFun d := toralMap R d.weightEquiv.toLinearMap
  map_one' := by
    apply toralAlgHom_ext
    intro x
    rw [toralMap_linear]
    rfl
  map_mul' d e := by
    apply toralAlgHom_ext
    intro x
    change toralMap R _ (toralLinear R x) = toralMap R d.weightEquiv.toLinearMap
      (toralMap R e.weightEquiv.toLinearMap (toralLinear R x))
    rw [toralMap_linear, toralMap_linear, toralMap_linear]
    rfl

@[simp] theorem toralTransport_linear (d : P.Aut) (x : X) :
    toralTransport R P d (toralLinear R x) = toralLinear R (d.weightEquiv x) :=
  toralMap_linear R d.weightEquiv.toLinearMap x

theorem toralTransport_weyl (w : P.weylGroup) :
    toralTransport R P w.val = toralAction R P w := rfl

theorem toralTransport_invariant (d : P.Aut) (f : toralInvariants R P) :
    toralTransport R P d f.val ∈ toralInvariants R P := by
  intro w
  let v : P.weylGroup := ⟨d⁻¹ * w.val * d, by
    simpa only [inv_inv] using Langlands.LinearAlgebra.conjugate_mem_weylGroup_aut
      P d⁻¹ w.val w.property⟩
  have h : w.val * d = d * v.val := by
    change w.val * d = d * (d⁻¹ * w.val * d)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  change (toralTransport R P w.val * toralTransport R P d) f.val = _
  rw [← map_mul, h, map_mul]
  change toralTransport R P d (toralAction R P v f.val) = _
  rw [f.property v]

/-- The induced left action on invariant functions. -/
def invariantTransport : P.Aut →* ((toralInvariants R P) →ₐ[R] (toralInvariants R P)) where
  toFun d := ((toralTransport R P d).comp (toralInvariants R P).val).codRestrict
    (toralInvariants R P) (toralTransport_invariant R P d)
  map_one' := by
    ext f
    change toralTransport R P 1 f.val = f.val
    rw [map_one]
    rfl
  map_mul' d e := by
    ext f
    change toralTransport R P (d * e) f.val = _
    rw [map_mul]
    rfl

@[simp] theorem invariantTransport_val (d : P.Aut) (f : toralInvariants R P) :
    (invariantTransport R P d f).val = toralTransport R P d f.val := rfl

@[simp] theorem invariantTransport_weyl (w : P.weylGroup) :
    invariantTransport R P w.val = 1 := by
  apply AlgHom.ext
  intro f
  exact Subtype.ext (f.property w)

@[simp] theorem invariantTransport_discriminant [Finite ι] (d : P.Aut) :
    invariantTransport R P d (rootDiscriminant R P) = rootDiscriminant R P := by
  let _ := Fintype.ofFinite ι
  apply Subtype.ext
  rw [invariantTransport_val, rootDiscriminant_val, map_prod]
  have h (i : ι) : d.weightEquiv (P.root i) = P.root (d.indexEquiv i) :=
    d.root_weightMap_apply P P i
  simp only [toralTransport_linear, h]
  exact Equiv.prod_comp d.indexEquiv (fun i => toralLinear R (P.root i))

variable (S : Type*) [CommRing S] [Algebra R S]

theorem toralScalarMap_transport (d : P.Aut) (f : toralAlgebra R X) :
    toralScalarMap R S X (toralTransport R P d f) =
      toralTransport S P d (toralScalarMap R S X f) := by
  let _ := Algebra.compHom (toralAlgebra S X) (algebraMap R S)
  let m : toralAlgebra R X →ₐ[R] toralAlgebra S X :=
    { toralScalarMap R S X with commutes' := toralScalarMap_algebraMap R S X }
  let a : toralAlgebra S X →ₐ[R] toralAlgebra S X :=
    { (toralTransport S P d).toRingHom with
      commutes' := fun r => (toralTransport S P d).commutes (algebraMap R S r) }
  have h : m.comp (toralTransport R P d) = a.comp m := by
    apply toralAlgHom_ext
    intro x
    change toralScalarMap R S X (toralTransport R P d (toralLinear R x)) =
      toralTransport S P d (toralScalarMap R S X (toralLinear R x))
    simp
  exact DFunLike.congr_fun h f

theorem invariantScalarMap_transport (d : P.Aut) (f : toralInvariants R P) :
    invariantScalarMap R S P (invariantTransport R P d f) =
      invariantTransport S P d (invariantScalarMap R S P f) :=
  Subtype.ext (toralScalarMap_transport R P S d f.val)

theorem dilateToralPoint_transport (d : P.Aut) (a : S) (x : toralAlgebra R X →ₐ[R] S) :
    dilateToralPoint a (x.comp (toralTransport R P d)) =
      (dilateToralPoint a x).comp (toralTransport R P d) := by
  apply toralAlgHom_ext
  intro χ
  simp

end Functions

section Scheme

/-- On the spectrum a left action pulls functions back by the inverse. -/
def algSpecTransport {D : Type*} [Group D] {A : Type u} [CommRing A] [Algebra R A]
    (ρ : D →* (A →ₐ[R] A)) :
    D →* Aut ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) := by
  let a : D →* CategoryTheory.End
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
    { toFun := fun d => .of ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (ρ d⁻¹)).op)
      map_one' := by
        apply CategoryTheory.End.ext
        dsimp only
        rw [inv_one, map_one]
        exact (algSpec (CommRingCat.of R)).map_id _
      map_mul' := by
        intro d e
        apply CategoryTheory.End.ext
        dsimp only
        rw [mul_inv_rev, map_mul]
        exact (algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom (ρ e⁻¹)).op
          (CommAlgCat.ofHom (ρ d⁻¹)).op }
  exact (Aut.unitsEndEquivAut _).toMonoidHom.comp a.toHomUnits

variable {X : Type u} [AddCommGroup X] {ι : Type w} {Y : Type z} [AddCommGroup Y]
    (P : RootDatum ι X Y)

/-- Automorphisms on the source of the Weyl cover. -/
def toralSpaceTransport : P.Aut →* Aut (toralSpace R X) :=
  algSpecTransport R (toralTransport R P)

/-- Automorphisms on the target of the Weyl cover. -/
def toralBaseTransport : P.Aut →* Aut (toralBase R P) :=
  algSpecTransport R (invariantTransport R P)

theorem toralSpaceTransport_hom (d : P.Aut) :
    (toralSpaceTransport R P d).asIso.hom =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (toralTransport R P d⁻¹)).op := rfl

theorem toralBaseTransport_hom (d : P.Aut) :
    (toralBaseTransport R P d).asIso.hom =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (invariantTransport R P d⁻¹)).op := rfl

/-- The quotient map is equivariant. -/
@[reassoc] theorem toralSpaceTransport_cover (d : P.Aut) :
    (toralSpaceTransport R P d).asIso.hom ≫ toralCover R P =
      toralCover R P ≫ (toralBaseTransport R P d).asIso.hom := by
  exact ((algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom (toralTransport R P d⁻¹)).op
    (CommAlgCat.ofHom (toralInvariants R P).val).op).symm.trans
      ((algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom (toralInvariants R P).val).op
        (CommAlgCat.ofHom (invariantTransport R P d⁻¹)).op)

@[simp] theorem toralBaseTransport_weyl (w : P.weylGroup) :
    (toralBaseTransport R P w.val).asIso.hom = 𝟙 (toralBase R P) := by
  rw [toralBaseTransport_hom, show w.val⁻¹ = (w⁻¹).val from rfl, invariantTransport_weyl]
  exact (algSpec (CommRingCat.of R)).map_id _

@[simp] theorem toralBaseTransport_regular [Finite ι] (d : P.Aut) :
    (toralBaseTransport R P d).asIso.hom.left ⁻¹ᵁ toralRegular R P = toralRegular R P := by
  change PrimeSpectrum.basicOpen (invariantTransport R P d⁻¹ (rootDiscriminant R P)) =
    PrimeSpectrum.basicOpen (rootDiscriminant R P)
  rw [invariantTransport_discriminant]

end Scheme

end Langlands.Ngo
