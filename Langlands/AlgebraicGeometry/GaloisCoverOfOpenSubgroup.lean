import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.GaloisCoverConnected

/-!
# Galois covers attached to open subgroups of the étale fundamental group

Let `Y` be a connected scheme and `t : Spec Ω ⟶ Y` a geometric point, `Ω` separably closed.
The fundamental group `π₁(Y, t)` is the automorphism group `Aut (fiber t)` of the fibre functor
on finite étale `Y`-schemes, with its profinite topology.

## Main definitions and results

* `autGaloisHom`: for a pointed Galois object `(A, a)` of the finite étale site, the
  homomorphism `π₁(Y, t) → Aut A` sending `g` to the automorphism `q` with `q⁻¹ • a = g • a`
  (`fiber_map_autGaloisHom_inv`), built from Mathlib's `AutGalois.π` and
  `autMulEquivAutGalois`.
* `galoisCoverOfGalois`: a Galois object `A` as a Galois cover of `Y` with group `Aut A`, in the
  sense of weil-conjectures' `AlgebraicGeometry.Scheme.GaloisCover`; the decomposition of
  `A ×_Y A` comes from weil-conjectures' `isIso_sigmaDesc_of_existsUnique`.
* `exists_galoisCover_of_isOpen`: an open subgroup `H` of `π₁(Y, t)` contains the kernel of a
  surjection `φ : π₁(Y, t) → P` onto the finite group of a Galois cover `c` of `Y`, with a point
  `x` of the fibre of `c` at `t` such that `g • x = x · (φ g)⁻¹`. The stabilizers of the points
  of Galois objects form a basis of neighbourhoods of `1` (Mathlib's
  `nhds_one_has_basis_stabilizers`), so `H` contains the stabilizer of a point `a` of a Galois
  object `A`; take `c = galoisCoverOfGalois`, `φ = autGaloisHom` and `x = a`.

## Implementation notes

The automorphism of the total space given by an element of `ULift (Aut A)` is a separate
definition (`autULiftHom`), so that the group-action axioms hold by `rfl`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits PreGaloisCategory

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {Y : Scheme.{u}} [ConnectedSpace Y] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Y)

/-- The homomorphism `π₁(Y, t) → Aut A` attached to a pointed Galois object `(A, a)` of the
finite étale site: `g` goes to the automorphism `q` of `A` with `q⁻¹ • a = g • a`. -/
def autGaloisHom (X : PointedGaloisObject (fiber t)) : Aut (fiber t) →* Aut X.obj where
  toFun g := AutGalois.π (fiber t) X (autMulEquivAutGalois (fiber t) g⁻¹).unop
  map_one' := by simp
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, MulOpposite.unop_mul, map_mul]

/-- `(autGaloisHom t X g)⁻¹` moves the base point of `X` as `g` does. -/
lemma fiber_map_autGaloisHom_inv (X : PointedGaloisObject (fiber t)) (g : Aut (fiber t)) :
    (fiber t).map (autGaloisHom t X g)⁻¹.asIso.hom X.pt = g • X.pt := by
  have h := autMulEquivAutGalois_π (fiber t) g⁻¹⁻¹ X.obj X.pt
  rw [← map_inv]
  change (fiber t).map (AutGalois.π (fiber t) X
    (autMulEquivAutGalois (fiber t) g⁻¹⁻¹).unop).asIso.hom X.pt = _
  rw [h, inv_inv]
  rfl

/-- The automorphism of a finite étale `Y`-scheme `A` given by an element of `ULift (Aut A)`. -/
def autULiftHom (A : Y.FiniteEtale) (q : ULift.{u + 1} (Aut A)) : A ⟶ A :=
  (MulEquiv.ulift q).asIso.hom

omit [ConnectedSpace Y] in
lemma autULiftHom_one (A : Y.FiniteEtale) : autULiftHom A 1 = 𝟙 A := rfl

omit [ConnectedSpace Y] in
lemma autULiftHom_mul (A : Y.FiniteEtale) (q r : ULift.{u + 1} (Aut A)) :
    autULiftHom A (q * r) = autULiftHom A r ≫ autULiftHom A q := rfl

lemma existsUnique_fiber_map_ulift (A : Y.FiniteEtale) [IsGalois A] (x y : (fiber t).obj A) :
    ∃! q : ULift.{u + 1} (Aut A), (fiber t).map (autULiftHom A q) x = y := by
  have hbij := (evaluation_aut_bijective_of_isGalois (fiber t) A x).comp
    (MulEquiv.ulift (α := Aut A)).bijective
  obtain ⟨q, hq⟩ := hbij.2 y
  exact ⟨q, hq, fun r hr ↦ hbij.1 (hr.trans hq.symm)⟩

/-- The Galois cover of `Y` with group `Aut A` given by a Galois object `A` of the finite étale
site: its total space is `A`, on which `Aut A` acts. -/
def galoisCoverOfGalois (X : PointedGaloisObject (fiber t)) :
    Y.GaloisCover (ULift.{u + 1} (Aut X.obj)) where
  P := X.obj.obj.left
  π := X.obj.obj.hom
  isFinite := X.obj.property
  etale := X.obj.obj.prop
  surjective := surjective_of_nonempty_fiber t X.obj ⟨X.pt⟩
  smul q := (autULiftHom X.obj q).hom.left
  smul_π q := hom_left_comp _
  one_smul := by rw [autULiftHom_one]; rfl
  mul_smul q r := by rw [autULiftHom_mul]; rfl
  isIso_sigmaDesc := isIso_sigmaDesc_of_existsUnique t X.obj (autULiftHom X.obj)
    (existsUnique_fiber_map_ulift t X.obj)

/-- **Galois covers from open subgroups of the fundamental group.** For an open subgroup `H` of
`π₁(Y, t)` there are a finite group `P`, a Galois cover `c` of `Y` with group `P`, a surjective
homomorphism `φ : π₁(Y, t) → P` with kernel contained in `H`, and a point `x` of the fibre of
`c` at `t` such that `g • x = x · (φ g)⁻¹` for every `g ∈ π₁(Y, t)`. -/
theorem exists_galoisCover_of_isOpen (H : Subgroup (Aut (fiber t)))
    (hH : IsOpen (H : Set (Aut (fiber t)))) :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (c : Y.GaloisCover (ULift.{u + 1} P))
      (φ : Aut (fiber t) →* P) (x : (fiber t).obj c.toFiniteEtale),
      Function.Surjective φ ∧ φ.ker ≤ H ∧
        ∀ g : Aut (fiber t), (g • x).left = x.left ≫ c.smul ⟨(φ g)⁻¹⟩ := by
  obtain ⟨X, -, hX⟩ := (nhds_one_has_basis_stabilizers (fiber t)).mem_iff.1
    (hH.mem_nhds H.one_mem)
  let c := galoisCoverOfGalois t X
  let x : (fiber t).obj c.toFiniteEtale := X.pt
  refine ⟨Aut X.obj, inferInstance, inferInstance, c, autGaloisHom t X, x, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut (fiber t)) X.pt
      ((fiber t).map q⁻¹.asIso.hom X.pt)
    refine ⟨g, inv_injective (evaluation_aut_injective_of_isConnected (fiber t) X.obj X.pt ?_)⟩
    change (fiber t).map (autGaloisHom t X g)⁻¹.asIso.hom X.pt = (fiber t).map q⁻¹.asIso.hom X.pt
    rw [fiber_map_autGaloisHom_inv, hg]
  · intro g hg
    refine hX ?_
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← fiber_map_autGaloisHom_inv, (MonoidHom.mem_ker).1 hg,
      inv_one]
    rfl
  · intro g
    change (g • X.pt).left = _
    rw [← fiber_map_autGaloisHom_inv, fiber_map_left]
    rfl

end AlgebraicGeometry.Scheme.FiniteEtale
