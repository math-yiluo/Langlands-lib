import Langlands.Geometry.Building.DepthZero.GeneralLinear.ZeroSubgroup
import Langlands.Representation.Plancherel.LocalFieldUnits

/-!
# `G(F)/G(F)^0 ≅ ℤ` for KP building data of `GL_N`

For building data `D` of `GL_N`, `N ≥ 1`, over a nonarchimedean local field `F` satisfying the
one-group axioms, the zero subgroup `G(F)^0` of `D` (KP Definition 2.6.23) is the kernel of
`g ↦ ord_F(det g)` (`ker_detOrder`), and this homomorphism is onto `ℤ`, so it induces an
isomorphism `G(F)/G(F)^0 ≃* ℤ` (`zeroSubgroupQuotientEquiv`).

* A point of `G(F)^0` has a determinant of valuation one, since
  `G(F)^0 ⊆ G(F)^1` (`ZeroSubgroupDatum.zeroSubgroup_le_rationalCommonNormKernel`,
  `valuation_det_eq_one`).
* Conversely, a point whose determinant has valuation one is a matrix of determinant one times
  `diag(det, 1, …, 1)`; after transporting `D` to data whose maximal split torus is the
  diagonal torus, both factors lie in `G(F)^0` as in `rationalCommonNormKernel_le_zeroSubgroup`
  (`mem_zeroSubgroup_of_valuation_det_eq_one`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.GeneralLinearParahoric

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- The normalized order of a unit of `F` is zero exactly when its valuation is one. -/
theorem fieldOrderUnits_eq_one_iff (a : Fˣ) :
    Plancherel.fieldOrderUnits F a = 1 ↔ ValuativeRel.valuation F (a : F) = 1 := by
  rw [← MonoidHom.mem_ker, Plancherel.fieldOrderUnits_ker]
  exact Valuation.mem_unitGroup_iff (v := ValuativeRel.valuation F) (x := a)

section Diagonal

variable (P : ParahoricBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
  (σ : P.S ≅ diagonalSplitTorus F N)
  (f : GeneralLinear.groupScheme (Fin N) (CommRingCat.of F) ≅
    GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))
  (h : P.i ≫ f.hom = CommGroupScheme.groupHom σ.hom ≫ diagTorus F N)

/-- For data whose maximal split torus is the diagonal torus and which satisfy the apartment
axioms, every point whose determinant has valuation one lies in `G(F)^0`. -/
theorem mem_zeroSubgroup_of_valuation_det_eq_one_of_diagonal
    (hA : (P.basedTransport σ f h).apartment.SatisfiesApartmentAxioms
      (P.basedTransport σ f h).centralizer)
    {g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))}
    (hg : ValuativeRel.valuation F
      (((toMatrixGL g : GL (Fin N) F) : Matrix (Fin N) (Fin N) F).det) = 1) :
    g ∈ (P.basedTransport σ f h).zeroSubgroup := by
  let H := (P.basedTransport σ f h).zeroSubgroup.map toMatrixGL.toMonoidHom
  have hHn : H.Normal :=
    (P.basedTransport σ f h).normal_zeroSubgroup.map _ toMatrixGL.surjective
  have hmemH : ∀ y, toMatrixGL y ∈ H → y ∈ (P.basedTransport σ f h).zeroSubgroup := by
    rintro y ⟨y', hy', hyy⟩
    rw [← toMatrixGL.injective hyy]
    exact hy'
  apply hmemH
  rcases Nat.lt_or_ge N 1 with hN | hN
  · -- `N = 0`: the group is trivial.
    have : Subsingleton (GL (Fin N) F) := by
      obtain rfl : N = 0 := by omega
      infer_instance
    rw [Subsingleton.elim (toMatrixGL g) 1]
    exact H.one_mem
  · let i₀ : Fin N := ⟨0, hN⟩
    obtain ⟨M, hM⟩ := eq_toGL_mul_diagGL (toMatrixGL g) i₀
    rw [hM]
    refine H.mul_mem ?_ ?_
    · rcases Nat.lt_or_ge N 2 with hN2 | hN2
      · -- `N = 1`: a matrix of determinant one is the identity.
        obtain rfl : N = 1 := by omega
        have hM1 : M = 1 := by
          ext p q
          have hp : p = q := Subsingleton.elim p q
          subst hp
          have hdet := M.2
          rw [Matrix.det_unique] at hdet
          rw [Subsingleton.elim p default]
          simpa using hdet
        rw [hM1, map_one]
        exact H.one_mem
      · let i₁ : Fin N := ⟨1, hN2⟩
        have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
        obtain ⟨t, ht0, ht⟩ := exists_transvectionGL_mem_zeroSubgroup P σ f h hA h01
        exact specialLinear_le_of_normal hHn h01 ht0
          ⟨_, ht, MulEquiv.apply_symm_apply _ _⟩ M
    · refine ⟨_, diagGL_mem_zeroSubgroup P σ f h _ ?_, MulEquiv.apply_symm_apply _ _⟩
      intro a
      by_cases ha : a = i₀
      · subst ha
        simp only [Pi.mulSingle_eq_same]
        exact hg
      · simp [Pi.mulSingle_eq_of_ne ha]

end Diagonal

/-- For building data `D` of `GL_N` satisfying the one-group axioms, every point whose
determinant has valuation one lies in the zero subgroup of `D`. -/
theorem mem_zeroSubgroup_of_valuation_det_eq_one
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms)
    {g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))}
    (hg : ValuativeRel.valuation F
      (((toMatrixGL g : GL (Fin N) F) : Matrix (Fin N) (Fin N) F).det) = 1) :
    g ∈ D.base.zeroSubgroup := by
  obtain ⟨g₀, e, he⟩ := (maximalSplitTorusConjugacy F _ D.base.isConnectedReductive).1
    D.base.S (diagonalSplitTorus F N) D.base.i (diagTorus F N) D.base.isMaximalSplitTorus
    (GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
  let σ : D.base.S ≅ diagonalSplitTorus F N :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : D.base.i ≫ ((GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g₀).hom =
      CommGroupScheme.groupHom σ.hom ≫ diagTorus F N := he
  have hD' := hD.basedTransport σ _ hσ
  have hA : (D.base.basedTransport σ _ hσ).apartment.SatisfiesApartmentAxioms
      (D.base.basedTransport σ _ hσ).centralizer :=
    hD'.affineRootSystem.apartmentAxioms
  have heq : D.base.zeroSubgroup = (D.base.basedTransport σ _ hσ).zeroSubgroup :=
    ZeroSubgroupDatum.zeroSubgroup_eq_of_datum _ _
  rw [heq]
  exact mem_zeroSubgroup_of_valuation_det_eq_one_of_diagonal D.base σ _ hσ hA hg

/-- For building data `D` of `GL_N` satisfying the one-group axioms, a point lies in the zero
subgroup of `D` exactly when its determinant has valuation one. -/
theorem mem_zeroSubgroup_iff_valuation_det_eq_one
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :
    g ∈ D.base.zeroSubgroup ↔ ValuativeRel.valuation F
      (((toMatrixGL g : GL (Fin N) F) : Matrix (Fin N) (Fin N) F).det) = 1 :=
  ⟨fun hg => valuation_det_eq_one (D.base.zeroDatum.zeroSubgroup_le_rationalCommonNormKernel hg),
    mem_zeroSubgroup_of_valuation_det_eq_one D hD⟩

variable (F N) in
/-- The homomorphism `g ↦ ord_F(det g)` from the rational points of `GL_N` to `ℤ`, written
multiplicatively. -/
def detOrder :
    rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)) →* Multiplicative ℤ :=
  (Plancherel.fieldOrderUnits F).comp
    (Matrix.GeneralLinearGroup.det.comp toMatrixGL.toMonoidHom)

theorem detOrder_apply
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :
    detOrder F N g =
      Plancherel.fieldOrderUnits F (Matrix.GeneralLinearGroup.det (toMatrixGL g)) :=
  rfl

/-- For building data `D` of `GL_N` satisfying the one-group axioms, the zero subgroup of `D`
is the kernel of `g ↦ ord_F(det g)`. -/
theorem ker_detOrder
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms) :
    (detOrder F N).ker = D.base.zeroSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, detOrder_apply, fieldOrderUnits_eq_one_iff,
    Matrix.GeneralLinearGroup.val_det_apply, mem_zeroSubgroup_iff_valuation_det_eq_one D hD]

/-- For `N ≥ 1`, `g ↦ ord_F(det g)` takes every integer value, on points `diag(a, 1, …, 1)`. -/
theorem detOrder_surjective (hN : 1 ≤ N) : Function.Surjective (detOrder F N) := by
  intro m
  obtain ⟨a, ha⟩ := Plancherel.fieldOrderUnits_surjective F m
  let i₀ : Fin N := ⟨0, hN⟩
  refine ⟨toMatrixGL.symm (diagGL (Pi.mulSingle i₀ a)), ?_⟩
  rw [detOrder_apply, MulEquiv.apply_symm_apply]
  have hdet : Matrix.GeneralLinearGroup.det (diagGL (Pi.mulSingle i₀ a)) = a := by
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, det_diagGL]
    rw [← Units.coe_prod, Fintype.prod_pi_mulSingle']
  rw [hdet, ha]

/-- **`G(F)/G(F)^0 ≅ ℤ` for `GL_N`.** For `N ≥ 1` and building data `D` of `GL_N` satisfying
the one-group axioms, `g ↦ ord_F(det g)` induces an isomorphism from `G(F)/G(F)^0` onto `ℤ`. -/
def zeroSubgroupQuotientEquiv
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms) (hN : 1 ≤ N) :
    haveI := D.base.normal_zeroSubgroup
    rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)) ⧸ D.base.zeroSubgroup ≃*
      Multiplicative ℤ :=
  haveI := D.base.normal_zeroSubgroup
  (QuotientGroup.quotientMulEquivOfEq (ker_detOrder D hD).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (detOrder_surjective hN))

theorem zeroSubgroupQuotientEquiv_mk
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms) (hN : 1 ≤ N)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :
    zeroSubgroupQuotientEquiv D hD hN (QuotientGroup.mk g) = detOrder F N g :=
  rfl

end Langlands.Geometry.Building.GeneralLinearParahoric
