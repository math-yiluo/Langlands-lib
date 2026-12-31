import Langlands.Ngo.Nonstandard.KostantSectionDimension
import Langlands.Ngo.Hitchin.PicardPointComponents
import Langlands.Ngo.Hitchin.SectionCoordinates

/-! # Counting coordinates of a split affine Hitchin base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open scoped CategoryTheory.MonObj AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Nonstandard.KostantSection
open Hitchin

variable {k : Type u} [Field k] {σ : Type u}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A polynomial affine space over the ground field, in specified coordinates. -/
abbrev affine (k σ : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (Spec.algebraMap k (MvPolynomial σ k))

def affinePoints : (pt ⟶ affine k σ) ≃ (σ → k) := by
  have hid : Spec.algebraMap k k = 𝟙 _ := by
    change Spec.map (𝟙 (CommRingCat.of k)) = _
    exact Spec.map_id _
  let a : (pt ⟶ affine k σ) ≃
      {f : Spec (.of k) ⟶ Spec (.of (MvPolynomial σ k)) //
        f ≫ Spec.algebraMap k (MvPolynomial σ k) = Spec.algebraMap k k} :=
    { toFun := fun f => ⟨f.left, (Over.w f).trans hid.symm⟩
      invFun := fun f => Over.homMk f.val (f.property.trans hid)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (a.trans Spec.homEquivAlgHom).trans ?_
  exact { toFun := fun f i => f (MvPolynomial.X i)
          invFun := MvPolynomial.aeval
          left_inv := by intro f; ext; simp
          right_inv := by intro x; funext; simp }

variable (X : Over (Spec (.of k))) {C : Over X.left}

/-- Count the parameters of one coefficient without choosing a basis
compatible with the given coordinates on the representing scheme. -/
def linePoints [IsProper X.hom] (D : LineBundle X.left) :
    PulledSection D.obj (Over.mk (𝟙 X.left)) ≃ (Fin (Curve.h X D 0) → k) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := ‹IsProper X.hom›
  have := Curve.invertible X D
  have := Scheme.Modules.finiteDimensional_H (M := D.obj) k 0
  let a := (globalSections X.left).mapIso ((Scheme.Modules.pullbackId X.left).app D.obj)
  exact (a.toLinearEquiv.toEquiv.trans (Scheme.Modules.H.zeroLinearEquiv D.obj).toEquiv.symm).trans
    (Module.finBasis k (D.obj.H 0)).equivFun.toEquiv

theorem coordinate_count [Finite k] [Fintype σ] [IsProper X.hom]
    (e : (schemeYoneda (Spec (.of k))).obj (affine k σ) ≅ base X C)
    {J : Type u} [Fintype J] (D : J → LineBundle X.left)
    (L : LinearStructure C (fun j => (D j).obj)) :
    Fintype.card σ = ∑ j, Curve.h X (D j) 0 := by
  let a : (pt ⟶ affine k σ) ≃ Parameter X C pt :=
    Equiv.ulift.symm.trans ((e.app (op pt)).toEquiv.trans (parameterEquiv X C pt))
  let b := Iso.homCongr (parameterFiberIso X).symm (Iso.refl C)
  let c := (L.equiv (Over.mk (𝟙 X.left))).trans (Equiv.piCongrRight fun j => linePoints X (D j))
  let eq : (σ → k) ≃ ∀ j, Fin (Curve.h X (D j) 0) → k :=
    affinePoints.symm.trans (a.trans (b.trans c))
  have h := Nat.card_congr eq
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := σ), Nat.card_pi] at h
  simp only [Nat.card_fun, Nat.card_fin, Finset.prod_pow_eq_pow_sum] at h
  have hk : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact (pow_right_strictMono₀ hk).injective h

variable {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (D : LineBundle X.left)

/-- Expand each Kostant multiplicity into separate line bundle coefficients. -/
abbrev SplitPresentation (C : Over X.left) :=
  LinearStructure C (fun i : Σ j : KostantDegree p, Fin (kostantRank p j) =>
    (coefficient p X D i.1).obj)

theorem card_eq_dimension [Finite k] [Fintype σ] [IsProper X.hom]
    (e : (schemeYoneda (Spec (.of k))).obj (affine k σ) ≅ base X C)
    (L : SplitPresentation X p D C) : Fintype.card σ = dimension p X D := by
  rw [coordinate_count X e (fun i : Σ j : KostantDegree p, Fin (kostantRank p j) =>
    coefficient p X D i.1) L, Fintype.sum_sigma]
  simp [dimension]

/-- Every morphism between the two representing spaces satisfies the
codimension estimate on its image, independently of its coordinate form. -/
theorem image_bound [Finite k] [Fintype σ] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {H : GroupScheme (Spec (.of k))} [IsAffineHom H.X.hom] (q : SplitPinning H)
    (hc : GoodCharacteristic k p.base) (hc' : GoodCharacteristic k q.base)
    (hd : 0 ≤ Curve.degree X D) (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D)
    (hr : Module.finrank ℤ (characterLattice q.torus) = Module.finrank ℤ (characterLattice p.torus))
    (S : Set p.rootIndex) (proper : S ≠ Set.univ)
    (stable : ∀ i ∈ S, p.rootDatum.reflectionPerm i i ∈ S) (roots : q.rootIndex ≃ S)
    {C' : Over X.left} {τ : Type u} [Fintype τ]
    (e : (schemeYoneda (Spec (.of k))).obj (affine k σ) ≅ base X C)
    (e' : (schemeYoneda (Spec (.of k))).obj (affine k τ) ≅ base X C')
    (L : SplitPresentation X p D C) (L' : SplitPresentation X q D C')
    (f : affine k τ ⟶ affine k σ) (z : (affine k τ).left) :
    LeviImage.Parametrized (Curve.degree X D).toNat (f.left z) := by
  have gap := subsystem_gap p X D q hc hc' hd hg hr S proper stable roots
  rw [← card_eq_dimension X p D e L, ← card_eq_dimension X q D e' L'] at gap
  let a : MvPolynomial σ k →ₐ[k] MvPolynomial τ k := Spec.homEquivAlgHom ⟨f.left, Over.w f⟩
  have he : Spec.map (CommRingCat.ofHom a.toRingHom) = f.left :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨f.left, Over.w f⟩)
  rw [← he]
  exact .of_image a gap z

end Langlands.Ngo.Nonstandard.KostantSection
