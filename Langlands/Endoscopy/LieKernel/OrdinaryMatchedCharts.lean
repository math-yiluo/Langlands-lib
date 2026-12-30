import Langlands.Endoscopy.LieKernel.OrdinaryRationalCharts
import Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingIsometry
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # Transport of Galois actions between ordinary endoscopic charts -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrdinaryRational

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieTrace StableToralClassProof
open Langlands.LinearAlgebra.RootDatumTranspose
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  (C : OrdinaryContext K G S H)

local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum
local notation "TH" => C.pinH.toSplitPinning.torus
local notation "TS" => C.pinS.toSplitPinning.torus
local notation "tr" => transpose PH PS C.ell

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- Each Weyl correction to the pinned action on the source is realized on the target. -/
def LiftsAction : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (u : (PH).weylGroup), ∃ w : (PS).weylGroup,
    ∀ χ : characterLattice TS,
      (tr) (w.val.weightEquiv ((C.pinS.galoisAction σ).weightEquiv χ)) =
        u.val.weightEquiv ((C.pinH.galoisAction σ).weightEquiv ((tr) χ))

/-- The two geometric vectors agree via the prescribed pinned identification. -/
structure MatchedCharts (y : Space H) (z : Space S) where
  a : TH ≅ TS
  ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t
  v : lieKernel (TH).toGrp K
  Y : PinnedChart C.pinH v y
  Z : PinnedChart C.pinS (targetMap (CommGroupScheme.groupHom a.hom) K v) z

variable {C} {y : Space H} {z : Space S}
variable {a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus}
  {v : lieKernel C.pinH.toSplitPinning.torus.toGrp K}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Evaluation on the transported tangent is pullback by the transpose. -/
theorem coord_map (ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t)
    (v : lieKernel (TH).toGrp K) (χ : characterLattice TS) :
    coord (targetMap (CommGroupScheme.groupHom a.hom) K v) χ = coord v ((tr) χ) := by
  rw [← comp_eq_transpose C.pinS.toSplitPinning C.pinH.toSplitPinning C.ell a.hom ha χ]
  unfold coord
  rw [characterValue_comp]
  rfl

theorem regular_source (hr : C.CarriesRoots)
    (ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t)
    (hv : ∀ i, coord (targetMap (CommGroupScheme.groupHom a.hom) K v) ((PS).root i) ≠ 0) :
    ∀ i, coord v ((PH).root i) ≠ 0 := by
  intro i
  obtain ⟨j, -, hj⟩ := hr i
  have ht : (tr) ((PS).root j) = (PH).root i := transpose_eq PH PS C.ell hj
  rw [← ht, ← coord_map ha]
  exact hv j

namespace MatchedCharts

variable (D : MatchedCharts C y z)

/-- Transport the pinned torus isomorphism to the two centralizers over the closure. -/
def geometricIso : (CBC).obj D.Y.R.T ≅ (CBC).obj D.Z.R.T := D.Y.e.symm ≪≫ D.a ≪≫ D.Z.e

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem pullback (χ : characterLattice TS) :
    D.geometricIso.hom ≫ D.Z.e.inv ≫ χ = D.Y.e.inv ≫ (tr) χ := by
  rw [← comp_eq_transpose C.pinS.toSplitPinning C.pinH.toSplitPinning C.ell D.a.hom D.ha χ]
  simp [geometricIso]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- An admissible rational image gives matching charts and a rational geometric isomorphism. -/
theorem of_image (d : C.ImageAt y z) :
    ∃ (E : MatchedCharts C y z) (b : E.Y.R.T ≅ E.Z.R.T),
      (CBC).map b.hom = E.geometricIso.hom := by
  obtain ⟨g, e, h, f, he, hf, hℓ⟩ := d.admissible
  let v := targetMap (CommGroupScheme.groupHom f.inv) K (d.Y.geometricPoint K)
  let a := f ≪≫ (CBC).mapIso d.a ≪≫ e.symm
  let w := targetMap (CommGroupScheme.groupHom a.hom) K v
  have hv : targetMap (CommGroupScheme.groupHom f.hom) K v = d.Y.geometricPoint K := by
    dsimp only [v]
    rw [← targetMap_comp_apply]
    change targetMap (CommGroupScheme.groupHom (f.inv ≫ f.hom)) K _ = _
    rw [Iso.inv_hom_id]
    exact Subtype.ext (Category.comp_id _)
  have hw : targetMap (CommGroupScheme.groupHom e.hom) K w = d.Z.geometricPoint K := by
    dsimp only [w]
    rw [← targetMap_comp_apply]
    change targetMap (CommGroupScheme.groupHom (a.hom ≫ e.hom)) K _ = _
    have ha : a.hom ≫ e.hom = f.hom ≫ (CBC).map d.a.hom := by simp [a]
    rw [ha]
    change targetMap (CommGroupScheme.groupHom f.hom ≫
      CommGroupScheme.groupHom ((CBC).map d.a.hom)) K _ = _
    rw [targetMap_comp_apply, hv, d.Y.geometricPoint_map d.Z d.a.hom d.point]
  have ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t := by
    intro t
    apply (cancel_mono e.hom).mp
    simpa [a] using hℓ t
  refine ⟨⟨a, ha, v, ⟨d.Y, h, f, hf, hv⟩, ⟨d.Z, g, e, he, hw⟩⟩, d.a, ?_⟩
  change (CBC).map d.a.hom = (f.symm ≪≫ a ≪≫ e).hom
  simp [a]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include D in
theorem mem_rows [IsAlgClosed K] [IsSepClosure F K] (hS : IsConnectedReductive S) :
    y ∈ C.Rows := by
  exact ⟨D.Y.g⁻¹, D.v, D.a, D.ha,
    (geometricPoint_iff D.Y.R D.Y.conj D.v).mp D.Y.point, D.Z.regular hS⟩

/-- A single rational isomorphism supplies the initial pair of Weyl corrections.
Root compatibility allows arbitrary adjustment of the source correction. -/
theorem lifts [IsAlgClosed K] (hr : C.CarriesRoots) (b : D.Y.R.T ≅ D.Z.R.T)
    (hb : (CBC).map b.hom = D.geometricIso.hom) : LiftsAction C := by
  intro σ u
  obtain ⟨u₀, hu⟩ := D.Y.weyl σ
  obtain ⟨w₀, hw⟩ := D.Z.weyl σ
  have h₀ (χ : characterLattice TS) :
      (tr) (w₀.val.weightEquiv ((C.pinS.galoisAction σ).weightEquiv χ)) =
        u₀.val.weightEquiv ((C.pinH.galoisAction σ).weightEquiv ((tr) χ)) := by
    have h := characterLattice.galoisRepresentation_precompose F K b.hom σ (D.Z.e.inv ≫ χ)
    rw [hb, D.pullback, hu, hw, D.pullback] at h
    exact (cancel_epi D.Y.e.inv).mp h.symm
  obtain ⟨r, hr'⟩ := exists_weyl_transpose hr (u * u₀⁻¹)
  refine ⟨r * w₀, fun χ => ?_⟩
  change (tr) (r.val.weightEquiv (w₀.val.weightEquiv
    ((C.pinS.galoisAction σ).weightEquiv χ))) = _
  rw [← hr', h₀]
  change (u * u₀⁻¹) • (u₀ • ((C.pinH.galoisAction σ).weightEquiv ((tr) χ))) =
    u • ((C.pinH.galoisAction σ).weightEquiv ((tr) χ))
  rw [mul_smul, inv_smul_smul]

end MatchedCharts

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The transported vector has a Galois-stable Weyl orbit. -/
theorem stable_target [IsAlgClosed K] (hl : LiftsAction C)
    (ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t) (Y : PinnedChart C.pinH v y) :
    ∀ σ : K ≃ₐ[F] K, ∃ w : (PS).weylGroup, ∀ χ,
      coord (targetMap (CommGroupScheme.groupHom a.hom) K v)
        (w.val.weightEquiv ((C.pinS.galoisAction σ).weightEquiv χ)) =
      σ (coord (targetMap (CommGroupScheme.groupHom a.hom) K v) χ) := by
  intro σ
  obtain ⟨u, -, hu⟩ := Y.weyl_eval σ
  obtain ⟨w, hw⟩ := hl σ u
  refine ⟨w, fun χ => ?_⟩
  rw [coord_map ha, coord_map ha, hw, hu]

end Langlands.Endoscopy.LieKernel.OrdinaryRational
