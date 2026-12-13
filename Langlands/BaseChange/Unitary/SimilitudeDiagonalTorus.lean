import Langlands.BaseChange.Unitary.SimilitudeAlgebraMorphism
import Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre
import Langlands.Shimura.Unitary.InvolutionEtaleTorus

/-! # The split component of a diagonal similitude torus -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {F C : Type} [Field F] [CharZero F] [Field C] [Algebra F C] [FiniteDimensional F C]
  {I : Type} [Fintype I] [Nonempty I] (c : AlgebraInvolution F C)

/-- The diagonal algebra carries the coefficient involution in every entry. -/
def diagonalInvolution : AlgebraInvolution F (I → C) where
  linear :=
    { toFun := fun x j => c (x j)
      map_add' := fun x y => funext fun j => c.apply_add (x j) (y j)
      map_smul' := fun r x => funext fun j => c.apply_smul r (x j) }
  map_one := funext fun _ => c.apply_one
  map_mul := fun x y => funext fun j => c.apply_mul (x j) (y j)
  involutive := fun x => funext fun j => c.apply_apply (x j)

local notation "R₀" => CommRingCat.of F
local notation "S" => Spec R₀
local notation "b" => Module.finBasis F (I → C)
local notation "b₁" => Module.finBasis F C
local notation "s" => diagonalInvolution (I := I) c
local notation "G" => groupScheme b s
local notation "G₁" => groupScheme b₁ c
local notation "a" => scalarTorus b s
local notation "a₁" => scalarTorus b₁ c

private def diagonalProjection (j : I) : G ⟶ G₁ :=
  mapAlgebra b b₁ s c (Pi.evalAlgHom F (fun _ : I => C) j) (fun _ => rfl)

omit [Nonempty I] in
private theorem scalarTorus_comp_diagonalProjection (j : I) :
    a ≫ diagonalProjection c j = a₁ :=
  scalarTorus_comp_mapAlgebra _ _ _ _ _ _

private theorem eq_of_diagonalProjections (U : Over S) {x y : U ⟶ (G).X}
    (h : ∀ j, x ≫ (diagonalProjection c j).hom.hom = y ≫ (diagonalProjection c j).hom.hom) :
    x = y := by
  classical
  let T := ((algΓ R₀).obj U).unop
  let e := Algebra.TensorProduct.piRight F F T (fun _ : I => C)
  have he (v : T ⊗[F] (I → C)) (j : I) : e v j =
      Algebra.TensorProduct.map (AlgHom.id T T) (Pi.evalAlgHom F (fun _ : I => C) j) v := by
    induction v using TensorProduct.inductionOn with
    | tmul t v => rfl
    | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw]
  have hxy (j : I) := congrArg (pointsEquiv b₁ c U) (h j)
  simp only [diagonalProjection, mapAlgebra_points] at hxy
  apply (pointsEquiv b s U).injective
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply e.injective
    funext j
    rw [he, he]
    exact congrArg (fun z : c.Points T => (z.val.1 : T ⊗[F] C)) (hxy j)
  · exact congrArg (fun z : c.Points T => z.val.2) (hxy (Classical.arbitrary I))

omit [CharZero F] in
private theorem isIso_of_inverse_of_closed {A' B' G' : GroupScheme S}
    {i : A' ⟶ G'} {j : B' ⟶ G'} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    {f : A' ⟶ B'} (hf : f ≫ j = i) {g : B' ⟶ A'} (hg : g ≫ i = j) : IsIso f := by
  have mono {X : GroupScheme S} {k : X ⟶ G'} (hk : IsClosedSubgroup k) : Mono k := by
    have : IsClosedImmersion k.hom.hom.left := hk
    have : Mono k.hom.hom := Over.mono_of_mono_left _
    constructor
    intro Y u v h
    apply Grp.hom_ext
    exact (cancel_mono k.hom.hom).mp (congrArg (fun h : Y ⟶ G' => h.hom.hom) h)
  have := mono hi
  have := mono hj
  exact ⟨⟨g, (cancel_mono i).mp (by simp only [Category.assoc, hg, hf, Category.id_comp]),
    (cancel_mono j).mp (by simp only [Category.assoc, hf, hg, Category.id_comp])⟩⟩

/-- In a product of copies of a coefficient field, with entrywise involution
and one common multiplier, the scalar torus is the split component. -/
theorem diagonalScalarTorus_isSplitComponent : IsSplitComponent a := by
  classical
  refine ⟨⟨⟨isSplitTorus_gm, scalarTorus_isClosedSubgroup b s⟩,
    scalarTorus_isCentral b s⟩, ?_⟩
  intro A' j hj f hf
  obtain ⟨J, hJ, ⟨e⟩⟩ := hj.1.1
  let := Fintype.ofFinite J
  let P := splitTorus S J
  let u := e.inv ≫ j
  have hP : IsSplitTorus P := ⟨J, hJ, ⟨Iso.refl _⟩⟩
  have hdiv (x : C) (hx : x ≠ 0) : IsUnit x := isUnit_iff_ne_zero.mpr hx
  choose q hq using fun i => exists_factor_scalarTorus b₁ c hdiv hP (u ≫ diagonalProjection c i)
  let i₀ : I := Classical.arbitrary I
  have hqEq (i : I) : q i = q i₀ := by
    let T := splitTorus.commGroupScheme S J
    let χ (j : I) : characterLattice T := Additive.ofMul (q j)
    suffices he : χ i = χ i₀ from congrArg CommGroupScheme.groupHom he
    have hs : (2 : ℤ) • χ i = (2 : ℤ) • χ i₀ := by
      apply characterLattice.ext_points
      intro U x
      rw [comp_groupHom_zsmul, comp_groupHom_zsmul, map_zpow, map_zpow]
      have hm (r : I) : Gm.pointsEquiv S U (x ≫ (q r).hom.hom) ^ (2 : ℕ) =
          (pointsEquiv b s U (x ≫ u.hom.hom)).val.2 := by
        have hx := congrArg (fun h : P ⟶ G₁ => x ≫ h.hom.hom) (hq r)
        simp only [Grp.comp_hom_hom, ← Category.assoc] at hx
        have hp := congrArg (fun y => (pointsEquiv b₁ c U y).val.2) hx
        rw [scalarTorus_points, diagonalProjection, mapAlgebra_points] at hp
        exact hp
      exact_mod_cast (hm i).trans (hm i₀).symm
    apply (splitTorus.characterLatticeEquiv F J).injective
    have hh := congrArg (splitTorus.characterLatticeEquiv F J) hs
    rw [map_zsmul, map_zsmul] at hh
    funext h
    have h' := congrFun hh h
    change (2 : ℤ) * splitTorus.characterLatticeEquiv F J (χ i) h =
      2 * splitTorus.characterLatticeEquiv F J (χ i₀) h at h'
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h'
  have hfac : q i₀ ≫ a = u := by
    apply hom_ext_points
    intro U x
    apply eq_of_diagonalProjections c U
    intro i
    simp only [Category.assoc, ← Grp.comp_hom_hom]
    rw [Category.assoc, scalarTorus_comp_diagonalProjection, ← hqEq i, hq i]
    rfl
  apply isIso_of_inverse_of_closed (scalarTorus_isClosedSubgroup b s) hj.1.2 hf
    (g := e.hom ≫ q i₀)
  rw [Category.assoc, hfac, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

omit [Nonempty I] in
/-- A nonzero skew coefficient gives the diagonal similitude scheme a torus
splitting over the algebraic closure. -/
theorem isTorus_diagonalSimilitude (hc : ∃ t, c t ≠ t) : IsTorus G := by
  have : Algebra.FormallyEtale F C := Algebra.FormallyEtale.of_isSeparable F C
  have : Algebra.FormallyEtale F (I → C) :=
    (Algebra.FormallyEtale.pi_iff (R := F) (fun _ : I => C)).2 (fun _ => inferInstance)
  have : Algebra.FinitePresentation F (I → C) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale F (I → C) := ⟨inferInstance, inferInstance⟩
  obtain ⟨z, hz⟩ := hc
  let v : Cˣ := Units.mk0 (z - c z) (sub_ne_zero.mpr hz.symm)
  let u : (I → C)ˣ := Units.map (Pi.constRingHom I C).toMonoidHom v
  have hu : s (u : I → C) = -(u : I → C) := by
    funext i
    change c.linear (z - c z) = -(z - c z)
    rw [map_sub]
    simp only [c.apply_apply, neg_sub]
  exact ⟨AlgebraicClosure F, inferInstance, inferInstance, _, inferInstance,
    ⟨etaleSimilitudeSplitTorusIso s b u hu⟩⟩

end Langlands.BaseChange.Unitary
