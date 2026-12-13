import Langlands.BaseChange.Unitary.SimilitudeRegularPower
import Langlands.Shimura.Unitary.SchemeScalarExtension
import Langlands.GroupScheme.Cohomology.SourceTransport

/-! # Regular elliptic powers after scalar extension -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open private mem_ordinaryCentralizer_iff from Langlands.BaseChange.Unitary.SimilitudeRegularParameter

variable {F : Type} [Field F]

section Transport

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The multiplicative equivalence on points over the test algebra of an isomorphism. -/
def similitudePointTransport (e : G ≅ H) (R : CommAlgCat (CommRingCat.of F)) :
    G.affinePoints R ≃* H.affinePoints R :=
  { G.affinePointsTarget e.hom R with
    invFun := H.affinePointsTarget e.inv R
    left_inv := Cohomology.affinePointsTarget_iso_hom_inv e R
    right_inv := Cohomology.affinePointsTarget_iso_hom_inv e.symm R }

theorem IsSimilitudeRegular.of_iso (e : G ≅ H)
    {i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {g : G.affinePoints (CommAlgCat.of F F)} {ε : Bool}
    (h : IsSimilitudeRegular (i ≫ e.hom) ε (similitudePointTransport e _ g)) :
    IsSimilitudeRegular i ε g := by
  obtain ⟨T, t, ⟨hT, ht, hr⟩, he⟩ := h
  refine ⟨T, t ≫ e.inv, ⟨hT, ht.comp_iso e.symm, ?_⟩, ?_⟩
  · intro R
    let f := CommAlgCat.ofHom (Algebra.ofId F R)
    let E := similitudePointTransport e R
    have hmap : H.affinePointMap f (similitudePointTransport e _ g) = E (G.affinePointMap f g) :=
      Cohomology.affinePointsTarget_natural e.hom f g
    ext z
    refine Iff.trans (b := E z ∈ (GroupScheme.affinePointsTarget T.toGrp t R).range) ?_ ?_
    · rw [MonoidHom.mem_range, MonoidHom.mem_range]
      apply exists_congr
      intro w
      rw [affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc]
      exact E.symm_apply_eq
    rw [hr R]
    exact (mem_ordinaryCentralizer_iff (H.affinePointMap f (similitudePointTransport e _ g)) (E z)).trans (by
      rw [hmap, ← _root_.map_mul E, ← _root_.map_mul E, E.injective.eq_iff]
      exact (mem_ordinaryCentralizer_iff (G.affinePointMap f g) z).symm)
  · intro hε
    obtain ⟨a, ha, hs⟩ := he hε
    exact ⟨a, by rw [← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id], hs⟩

end Transport

variable {k A J : Type} [Field k] [Algebra k F] [Ring A] [Algebra k A] [Fintype J]
  (b : Module.Basis J k A) (σ : AlgebraInvolution k A)

private theorem tower_scalar (S : Type) [CommRing S] [Algebra k S] [Algebra F S]
    [IsScalarTower k F S] (u : Sˣ) :
    baseChangeTowerSimilitudes F S σ ((σ.baseChange S).scalarSimilitude u) =
      ((σ.baseChange F).baseChange S).scalarSimilitude u := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (baseChangeTowerEquiv k F S A).commutes (u : S)
  · rfl

theorem scalarExtensionIso_scalarTorus :
    (GroupScheme.baseChange (scalarBaseMap k F)).map (scalarTorus b σ) ≫
        (scalarExtensionIso F b σ).hom =
      (Gm.baseChangeIso (scalarBaseMap k F)).hom ≫ scalarTorus (b.baseChange F) (σ.baseChange F) := by
  apply GroupScheme.hom_ext_points
  intro T x
  apply (pointsEquiv (b.baseChange F) (σ.baseChange F) T).injective
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    scalarExtensionIso_points, scalarTorus_points, Gm.pointsEquiv_baseChangeIso_hom,
    Gm.baseChangeUnitsEquiv_apply]
  unfold baseChangedPointsEquiv
  rw [MulEquiv.trans_apply, baseChangePointsEquiv_comp, scalarTorus_points]
  let := sectionsSAlgebra k F T
  let := sectionsScalarTower k F T
  exact tower_scalar (F := F) σ (restrictedSections k F T) _

/-- A maximal-Witt model after extension gives an elliptic regular power in
points of the original group over the extension field. -/
theorem exists_regularElliptic_power_baseChange [CharZero F] {C : Type} [Field C]
    [Algebra F C] [FiniteDimensional F C] (c : AlgebraInvolution F C)
    {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (hc : ∃ t, c t ≠ t)
    (q : (F ⊗[k] A) ≃ₐ[F] Matrix (Fin n) (Fin n) C)
    (hq : ∀ x, q (σ.baseChange F x) = maxWittAdjoint c n (q x)) :
    ∃ x : (groupScheme b σ).affinePoints (CommAlgCat.of k F),
      IsSimilitudeRegular ((Gm.baseChangeIso (scalarBaseMap k F)).inv ≫
        (GroupScheme.baseChange (scalarBaseMap k F)).map (scalarTorus b σ)) true
        (affinePointsBaseChangeMulEquiv k F F (groupScheme b σ) (x ^ l)) := by
  obtain ⟨x, hx⟩ := exists_regularElliptic_power c (σ.baseChange F) (b.baseChange F) hn hl hc q hq
  let E := affinePointsBaseChangeMulEquiv k F F (groupScheme b σ)
  let P := similitudePointTransport (scalarExtensionIso F b σ) (CommAlgCat.of F F)
  let Q := affinePointsEquiv (b.baseChange F) (σ.baseChange F) (CommAlgCat.of F F)
  let y := Q.symm ((σ.baseChange F).diagonalPoints F x)
  refine ⟨E.symm (P.symm y), IsSimilitudeRegular.of_iso (scalarExtensionIso F b σ) ?_⟩
  rw [Category.assoc, scalarExtensionIso_scalarTorus, Iso.inv_hom_id_assoc]
  change IsSimilitudeRegular _ true (P (E (E.symm (P.symm y) ^ l)))
  rw [map_pow, MulEquiv.apply_symm_apply, map_pow, MulEquiv.apply_symm_apply]
  dsimp only [y]
  rw [← map_pow]
  rw [map_pow ((σ.baseChange F).diagonalPoints F)] at hx
  exact hx

end Langlands.BaseChange.Unitary
