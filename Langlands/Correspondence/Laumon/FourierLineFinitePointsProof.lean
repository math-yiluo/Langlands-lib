import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.AffineSpace.LineSmooth
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import WeilConjectures.PointCount
import WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap

/-!
# The closed points of the affine line

This module proves `Langlands.Henniart.Laumon.FourierLineFinitePointsStatement`: over a finite
field `k`, the origin of `A = 𝔸¹_k` is a point of degree `1` with finite residue field, it is the
only point of `A` outside `𝔾_m = D(x)`, and every point `z` of `𝔾_m` with finite residue field
is the image of the rational point of `A_{κ(z)}` whose coordinate is the (nonzero) residue of `x`
at `z`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The affine line `A` is a smooth curve. -/
instance fourierLine_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (fourierLine k).hom :=
  show SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) from
    affineLine.smoothOfRelativeDimension_one k

/-- The rational point `a` of `A` is a section of the structure morphism. -/
theorem rationalPointHom_comp_fourierLine_hom (a : k) :
    rationalPointHom k a ≫ (fourierLine k).hom = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

/-- Over a finite field, the rational point `a` of `A` has finite residue field. -/
theorem fourierPoint_mem_finitePoints [Finite k] (a : k) :
    fourierPoint k a ∈ (fourierLine k).left.finitePoints :=
  Scheme.Hom.mem_finitePoints_of_comp_eq_id (fourierLine k).hom (rationalPointHom k a)
    (rationalPointHom_comp_fourierLine_hom k a) _

/-- The rational point `a` of `A` has degree `1` over `k`. -/
theorem degreeOver_fourierPoint (a : k) :
    (fourierLine k).hom.degreeOver (fourierPoint k a) = 1 :=
  Scheme.Hom.degreeOver_eq_one_of_comp_eq_id (fourierLine k).hom (rationalPointHom k a)
    (rationalPointHom_comp_fourierLine_hom k a) _

/-- The image of a field-valued point `g` of `A` lies in `𝔾_m` if and only if the coordinate of
`g` is nonzero. -/
theorem base_mem_gmOpen_iff {K : Type u} [Field K] (g : Spec (.of K) ⟶ affineLine k)
    (p : Spec (.of K)) :
    g.base p ∈ gmOpen k ↔ (Scheme.ΓSpecIso (.of K)).hom (g.appTop (lineCoordinate k)) ≠ 0 := by
  rw [← Scheme.Hom.mem_preimage, gmOpen, Scheme.preimage_basicOpen_top]
  have hs : g.appTop (lineCoordinate k) = (Scheme.ΓSpecIso (.of K)).inv
      ((Scheme.ΓSpecIso (.of K)).hom (g.appTop (lineCoordinate k))) := by
    simp
  constructor
  · intro hp hc
    rw [hs, hc, map_zero, Scheme.basicOpen_zero] at hp
    exact hp
  · intro hc
    rw [Scheme.basicOpen_of_isUnit _ (hs ▸ (IsUnit.mk0 _ hc).map _)]
    trivial

/-- The origin of `A` does not lie in `𝔾_m`. -/
theorem fourierPoint_zero_not_mem_gmOpen : fourierPoint k 0 ∉ gmOpen k := by
  intro h
  refine (base_mem_gmOpen_iff k (rationalPointHom k 0) (IsLocalRing.closedPoint k)).mp h ?_
  simp [rationalPointHom, lineCoordinate]

/-- A point of `A` outside `𝔾_m` corresponds to the prime `(X)` of `k[X]`. -/
theorem isoSpecPolynomial_hom_asIdeal_of_not_mem_gmOpen (w : affineLine k) (hw : w ∉ gmOpen k) :
    ((affineLine.isoSpecPolynomial k).hom w).asIdeal = Ideal.span {X} := by
  have hX : (X : k[X]) ∈ ((affineLine.isoSpecPolynomial k).hom w).asIdeal := by
    by_contra h
    refine hw ?_
    have := (affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff k
      ((affineLine.isoSpecPolynomial k).hom w)).mpr h
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id] at this
    exact this
  exact ((PrincipalIdealRing.isMaximal_of_irreducible irreducible_X).eq_of_le
    ((affineLine.isoSpecPolynomial k).hom w).isPrime.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX))).symm

/-- The origin is the only point of `A` outside `𝔾_m`. -/
theorem eq_fourierPoint_zero_of_not_mem_gmOpen (z : (fourierLine k).left) (hz : z ∉ gmOpen k) :
    z = fourierPoint k 0 := by
  have h : (affineLine.isoSpecPolynomial k).hom z =
      (affineLine.isoSpecPolynomial k).hom (fourierPoint k 0) :=
    PrimeSpectrum.ext ((isoSpecPolynomial_hom_asIdeal_of_not_mem_gmOpen k z hz).trans
      (isoSpecPolynomial_hom_asIdeal_of_not_mem_gmOpen k _
        (fourierPoint_zero_not_mem_gmOpen k)).symm)
  exact (affineLine.isoSpecPolynomial k).hom.isOpenEmbedding.injective h

/-- A point `z` of `𝔾_m` with finite residue field is the image of the rational point of
`A_{κ(z)}` whose coordinate is the residue of `x` at `z`, which is nonzero. -/
theorem exists_eq_fourierBaseChangePoint (z : (fourierLine k).left)
    (hz : z ∈ (fourierLine k).left.finitePoints) (hzg : z ∈ gmOpen k) :
    ∃ (k₁ : Type u) (_ : Field k₁) (_ : Fintype k₁) (_ : Algebra k k₁) (a₁ : k₁),
      a₁ ≠ 0 ∧ z = fourierBaseChangePoint k k₁ a₁ := by
  let κ := (fourierLine k).left.residueField z
  have : Finite κ := hz
  let : Algebra k κ := ((fourierLine k).hom.residueFieldAlgebraMap z).toAlgebra
  let s : Spec (.of κ) ⟶ affineLine k := (fourierLine k).left.fromSpecResidueField z
  have hsz : s.base (IsLocalRing.closedPoint κ) = z :=
    Scheme.fromSpecResidueField_apply (X := (fourierLine k).left) z _
  let a₁ : κ := (Scheme.ΓSpecIso (.of κ)).hom (s.appTop (lineCoordinate k))
  let b : affineLine κ ⟶ affineLine k := fourierLineBaseChange k κ
  refine ⟨κ, inferInstance, Fintype.ofFinite κ, inferInstance, a₁, ?_, ?_⟩
  · exact (base_mem_gmOpen_iff k s (IsLocalRing.closedPoint κ)).mp (hsz.symm ▸ hzg)
  · have hs : rationalPointHom κ a₁ ≫ b = s := by
      refine AffineSpace.hom_ext ?_ fun i => ?_
      · have h₁ : s ≫ (fourierLine k).hom =
            Spec.map (CommRingCat.ofHom (algebraMap k κ)) :=
          ((fourierLine k).hom.specMap_residueFieldAlgebraMap z).symm
        refine Eq.trans ?_ h₁.symm
        rw [Category.assoc, show b = AffineSpace.map PUnit.{u + 1}
            (Spec.map (CommRingCat.ofHom (algebraMap k κ))) from rfl, AffineSpace.map_over,
          ← Category.assoc, rationalPointHom, AffineSpace.homOfVector_over, Category.id_comp]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, show b = AffineSpace.map PUnit.{u + 1}
            (Spec.map (CommRingCat.ofHom (algebraMap k κ))) from rfl,
          AffineSpace.map_appTop_coord, rationalPointHom, AffineSpace.homOfVector_appTop_coord]
        simp [a₁, lineCoordinate]
    have : z = (rationalPointHom κ a₁ ≫ b).base (IsLocalRing.closedPoint κ) := by
      rw [hs, hsz]
    exact this

/-- **The closed points of the affine line** (`FourierLineFinitePointsStatement`). -/
theorem fourierLineFinitePoints : FourierLineFinitePointsStatement.{u} := by
  intro k _ _
  exact ⟨fourierPoint_mem_finitePoints k 0, degreeOver_fourierPoint k 0,
    eq_fourierPoint_zero_of_not_mem_gmOpen k,
    fun z hz hzg => exists_eq_fourierBaseChangePoint k z hz hzg⟩

end Langlands.Henniart.Laumon
