import Langlands.Endoscopy.TransferFactor.ConjugatingIsoDifferential
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup
import Langlands.GroupScheme.Reductive.ToralRestrictionForm
import Langlands.LinearAlgebra.RootDatumTranspose

/-! # Admissible embeddings of tori are isometries of toral forms

Let `f : T_H → T` be an admissible embedding of maximal tori of groups `H` and `G` over `F`,
relative to pinning data `d_H`, `d_G` over an algebraically closed extension `K` and an
isomorphism `ℓ` of the cocharacter lattices of the pinned tori. Let `D_G` and `D_H` be bilinear
forms on the Lie algebras of `G_K` and `H_K` invariant under the adjoint actions of `G(K)` and
`H(K)`, such that `D_H` on toral vectors of the pinned torus of `H` is the form transferred
from the restriction of `D_G` to the pinned torus of `G` along the transpose of `ℓ`. Then the
differential of `f` carries the restriction of `D_H` to `Lie(T_H)` to the restriction of `D_G`
to `Lie(T)`. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.ToralCoordinates
  Langlands.GroupScheme.ToralRestrictionForm Langlands.LinearAlgebra.RootDatumTranspose

section Transpose

variable {K : Type u} [Field K]

/-- A morphism of split tori acting on cocharacters as `ℓ` acts on characters as the transpose
of `ℓ` relative to the root data of two split pinnings. -/
theorem comp_eq_transpose {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (pG : SplitPinning G) (pH : SplitPinning H)
    (ℓ : cocharacterLattice pH.torus ≃+ cocharacterLattice pG.torus) (φ : pH.torus ⟶ pG.torus)
    (hφ : ∀ y : cocharacterLattice pH.torus, y ≫ φ = ℓ y) (χ : characterLattice pG.torus) :
    φ ≫ χ = transpose pH.rootDatum pG.rootDatum ℓ χ := by
  symm
  apply transpose_eq
  intro y
  rw [pH.isRootDatum.1, pG.isRootDatum.1, latticePairing_apply, latticePairing_apply, ← hφ y,
    Category.assoc]

/-- The differential of an isomorphism of commutative group schemes undoes the differential of
its inverse. -/
theorem targetMapLinear_hom_inv {P Q : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom P.toGrp.X.hom] [IsAffineHom Q.toGrp.X.hom] (e : P ≅ Q)
    (x : Additive (lieKernel Q.toGrp K)) :
    Lie.targetMapLinear (CommGroupScheme.groupHom e.hom) K
      (Lie.targetMapLinear (CommGroupScheme.groupHom e.inv) K x) = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (x.toMul.val ≫ (CommGroupScheme.groupHom e.inv).hom.hom) ≫
    (CommGroupScheme.groupHom e.hom).hom.hom = x.toMul.val
  rw [Category.assoc, ← Grp.comp_hom_hom]
  have h : CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom e.hom = 𝟙 Q.toGrp := by
    change CommGroupScheme.groupHom (e.inv ≫ e.hom) = _
    rw [e.inv_hom_id]
    rfl
  rw [h, Grp.id_hom_hom, Category.comp_id]

end Transpose

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

local instance admissibleIsometry_baseChangeAffine (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] : IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

local instance admissibleIsometry_commBaseChangeAffine
    (M : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.toGrp.X.hom] :
    IsAffineHom ((CBC).obj M).toGrp.X.hom := by
  change IsAffineHom (pullback.snd M.toGrp.X.hom (algebraBaseMap F K))
  infer_instance

variable {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus ≃+ cocharacterLattice dG.toSplitPinning.torus}
  {T TH : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {iH : TH.toGrp ⟶ H}
  {f : TH ⟶ T}

/-- **Admissible embeddings are isometries.** For an admissible embedding `f : T_H → T`, let
`D_G`, `D_H` be forms on the Lie algebras of `G_K`, `H_K` invariant under `G(K)`, `H(K)`, such
that on toral vectors of the pinned torus of `H`, `D_H` is the form transferred along the
transpose of `ℓ` from the restriction of `D_G` to the pinned torus of `G`. Then
`D_G(df(x), df(y)) = D_H(x, y)` for tangent vectors `x`, `y` of `T_{H,K}`, viewed in the Lie
algebras of `G_K` and `H_K`. -/
theorem IsAdmissibleEmbedding.isometry [IsAlgClosed K] [IsAffineHom T.toGrp.X.hom]
    [IsAffineHom TH.toGrp.X.hom] (hf : IsAdmissibleEmbedding dG dH ℓ.toAddMonoidHom i iH f)
    (DG : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj G) K)))
    (hDG : ∀ (g : Lie.AffinePoints ((BC).obj G) K) (x y : Additive (lieKernel ((BC).obj G) K)),
      DG (adjoint ((BC).obj G) K g x) (adjoint ((BC).obj G) K g y) = DG x y)
    (DH : LinearMap.BilinForm K (Additive (lieKernel ((BC).obj H) K)))
    (hDH : ∀ (g : Lie.AffinePoints ((BC).obj H) K) (x y : Additive (lieKernel ((BC).obj H) K)),
      DH (adjoint ((BC).obj H) K g x) (adjoint ((BC).obj H) K g y) = DH x y)
    (hQ : ∀ ξ ζ : lieKernel dH.toSplitPinning.torus.toGrp K,
      DH (Ngo.toralVector dH.toSplitPinning ξ) (Ngo.toralVector dH.toSplitPinning ζ) =
        transferForm dH.toSplitPinning.rootDatum dG.toSplitPinning.rootDatum ℓ
          (toralForm dG.toSplitPinning DG) (coord ξ) (coord ζ))
    (x y : Additive (lieKernel ((CBC).obj TH).toGrp K)) :
    DG (Lie.targetMapLinear ((BC).map i) K
          (Lie.targetMapLinear (CommGroupScheme.groupHom ((CBC).map f)) K x))
        (Lie.targetMapLinear ((BC).map i) K
          (Lie.targetMapLinear (CommGroupScheme.groupHom ((CBC).map f)) K y)) =
      DH (Lie.targetMapLinear ((BC).map iH) K x) (Lie.targetMapLinear ((BC).map iH) K y) := by
  obtain ⟨h, e, hH, eH, hc, hcH, hy⟩ := hf
  have := dG.toSplitPinning.isSplitTorus.isAffineHom
  have := dH.toSplitPinning.isSplitTorus.isAffineHom
  let φ : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus := eH.hom ≫ (CBC).map f ≫ e.inv
  have hφ : ∀ y, y ≫ φ = ℓ y := fun y => by
    change y ≫ eH.hom ≫ (CBC).map f ≫ e.inv = _
    rw [show y ≫ eH.hom ≫ (CBC).map f ≫ e.inv = (y ≫ eH.hom ≫ (CBC).map f) ≫ e.inv by
      simp only [Category.assoc], hy y, Category.assoc, e.hom_inv_id, Category.comp_id]
    rfl
  have hφe : eH.hom ≫ (CBC).map f = φ ≫ e.hom := by
    simp only [φ, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hcoord : ∀ τ : Additive (lieKernel dH.toSplitPinning.torus.toGrp K),
      coord (Lie.targetMapLinear (CommGroupScheme.groupHom φ) K τ).toMul =
        (coord τ.toMul).comp (transpose dH.toSplitPinning.rootDatum dG.toSplitPinning.rootDatum
          ℓ).toAddEquiv.toAddMonoidHom := by
    intro τ
    ext χ
    have hχ := toralCoord_targetMapLinear φ τ χ
    rw [comp_eq_transpose dG.toSplitPinning dH.toSplitPinning ℓ φ hφ χ] at hχ
    exact hχ
  have hH' : ∀ z : Additive (lieKernel ((CBC).obj TH).toGrp K),
      Lie.targetMapLinear ((BC).map iH) K z =
        adjoint ((BC).obj H) K
          (((BC).obj H).constantPoint (Weighted.GeometricLie.sectionOver K hH) _)
          (Ngo.toralVector dH.toSplitPinning
            (Lie.targetMapLinear (CommGroupScheme.groupHom eH.inv) K z).toMul) := by
    intro z
    rw [← hcH.targetMapLinear_eq, targetMapLinear_hom_inv]
  have hτ : ∀ τ : Additive (lieKernel dH.toSplitPinning.torus.toGrp K),
      Lie.targetMapLinear (CommGroupScheme.groupHom ((CBC).map f)) K
          (Lie.targetMapLinear (CommGroupScheme.groupHom eH.hom) K τ) =
        Lie.targetMapLinear (CommGroupScheme.groupHom e.hom) K
          (Lie.targetMapLinear (CommGroupScheme.groupHom φ) K τ) := by
    intro τ
    apply Additive.toMul.injective
    apply Subtype.ext
    change (τ.toMul.val ≫ (CommGroupScheme.groupHom eH.hom).hom.hom) ≫
        (CommGroupScheme.groupHom ((CBC).map f)).hom.hom =
      (τ.toMul.val ≫ (CommGroupScheme.groupHom φ).hom.hom) ≫
        (CommGroupScheme.groupHom e.hom).hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
    change τ.toMul.val ≫ (CommGroupScheme.groupHom (eH.hom ≫ (CBC).map f)).hom.hom =
      τ.toMul.val ≫ (CommGroupScheme.groupHom (φ ≫ e.hom)).hom.hom
    rw [hφe]
  have hG' : ∀ z : Additive (lieKernel ((CBC).obj TH).toGrp K),
      Lie.targetMapLinear ((BC).map i) K
          (Lie.targetMapLinear (CommGroupScheme.groupHom ((CBC).map f)) K z) =
        adjoint ((BC).obj G) K
          (((BC).obj G).constantPoint (Weighted.GeometricLie.sectionOver K h) _)
          (Ngo.toralVector dG.toSplitPinning
            (Lie.targetMapLinear (CommGroupScheme.groupHom φ) K
              (Lie.targetMapLinear (CommGroupScheme.groupHom eH.inv) K z)).toMul) := by
    intro z
    rw [← hc.targetMapLinear_eq, ← hτ, targetMapLinear_hom_inv]
  rw [hG', hG', hDG, hH', hH', hDH, hQ, transferForm_apply, toralVector_eq, toralVector_eq,
    ← toralForm_apply, hcoord, hcoord]

end Langlands.Endoscopy.TransferFactor
