import Langlands.Stabilization.Geometric.Descent.ParameterInner
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity

/-! # Geometric torus automorphisms in the matrix Weyl group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} {M : DualModel F G L} {a : Choice F G}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "T" => centreRep (Elliptic.torusAction a)

/-- Pullback along the inverse torus automorphism is the left action
 on points of the dual torus. -/
def ActsOnTorus (a : Choice F G) {W : Type} [Group W]
    [DistribMulAction W (centreRep (Elliptic.torusAction a))] (w : W)
    (d : (TC).obj a.torus ≅ (TC).obj a.torus) : Prop :=
  ∀ z : centreRep (Elliptic.torusAction a),
    mulPoint a (w • z) = dualPullback a a d.inv (mulPoint a z)

namespace ActsOnTorus

variable {W : Type} [Group W] [DistribMulAction W (centreRep (Elliptic.torusAction a))]
  {w v : W} {d e : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus}

theorem one : ActsOnTorus a (1 : W) (Iso.refl _) := by
  intro z
  rw [one_smul, Iso.refl_inv, dualPullback_id]

theorem mul (hw : ActsOnTorus a w d) (hv : ActsOnTorus a v e) :
    ActsOnTorus a (w * v) (e ≪≫ d) := by
  intro z
  rw [mul_smul, hw, hv, dualPullback_comp]
  rfl

theorem inv (hw : ActsOnTorus a w d) : ActsOnTorus a w⁻¹ d.symm := by
  intro z
  have h := hw (w⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [h, Iso.symm_inv, dualPullback_comp, Iso.hom_inv_id, dualPullback_id]

/-- Complex characters separate cocharacters and these determine a map
 from a split torus. -/
theorem unique (hd : ActsOnTorus a w d) (he : ActsOnTorus a w e) : d = e := by
  apply Iso.ext
  apply (DualRealization.isSplitTorus_algebraicClosure _ a.isMaximal.1).hom_ext_of_cocharacters_over_field
  intro ν
  apply DualRealization.eq_of_forall_char
  intro z
  have h := (hd.inv (addPoint a z)).symm.trans (he.inv (addPoint a z))
  exact DFunLike.congr_fun h (Multiplicative.ofAdd ν)

theorem compare {g : ComplexGL L.n} (h : Represents (a := a) M w g) :
    ActsOnTorus a w d ↔ ∀ z, g * M.embed a z * g⁻¹ = M.embed a (dualPullback a a d.inv z) := by
  constructor
  · intro hw z
    exact (h.2 (addPoint a z)).trans (congrArg (M.embed a) (hw (addPoint a z)))
  · intro he z
    exact (M.isDual a).1 ((h.2 z).symm.trans (he (mulPoint a z)))

theorem exists_aut (M : DualModel F G L) (w : matrixWeyl M a) :
    ∃ d, ActsOnTorus a w d := by
  obtain ⟨g, hg⟩ := (matrixWeyl_full M a).lift w
  obtain ⟨d, _, hd⟩ := hg.geometric
  exact ⟨d.symm, (compare hg).mpr hd⟩

theorem normalizes {w : matrixWeyl M a} (hw : ActsOnTorus a w d) :
    ∃ n, a.IsConjugationComparison K a n d := by
  obtain ⟨g, hg⟩ := (matrixWeyl_full M a).lift w⁻¹
  have hc := (compare (d := d.symm) hg).mp hw.inv
  exact (M.compare a a d).mpr ⟨g, hg.1, hc⟩

/-- Every automorphism induced by an ambient normalizer has a matrix
 Weyl representative, with the inverse in the pullback convention. -/
theorem exists_weyl (M : DualModel F G L) (hd : ∃ n, a.IsConjugationComparison K a n d) :
    ∃ w : matrixWeyl M a, ActsOnTorus a w d := by
  obtain ⟨g, hg, he⟩ := (M.compare a a d).mp hd
  have hn : g ∈ Subgroup.normalizer (M.embed a).range := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (he z).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨dualPullback a a d.inv z, ?_⟩
      apply mul_left_cancel (a := g)
      apply mul_right_cancel (b := g⁻¹)
      rw [he, dualPullback_comp, Iso.hom_inv_id, dualPullback_id, hz]
  obtain ⟨w, hw⟩ := (matrixWeyl_full M a).cover g hg hn
  exact ⟨w⁻¹, ((compare (d := d.symm) hw).mpr he).inv⟩

theorem weyl_unique {w v : matrixWeyl M a} (hw : ActsOnTorus a w d) (hv : ActsOnTorus a v d) :
    w = v := by
  apply matrixWeyl_ext
  intro z
  exact congrArg (addPoint a) ((hw z).trans (hv z).symm)

/-- Membership in the inner Weyl subgroup is induction of the same torus
 automorphism by the matched geometric endoscopic group. -/
theorem inner_iff [NumberField F] {A : GaloisEllipticTriple F L}
    (m : TorusMatch M a A) (hw : ActsOnTorus a w d) :
    w ∈ innerWeyl M a A.toGaloisEllipticDatum W ↔ m.Induced d := by
  rw [← Subgroup.inv_mem_iff, m.induced_iff_matrix]
  constructor
  · rintro ⟨g, hg, he⟩
    have hc := (compare (d := d.symm) he).mp hw.inv
    exact ⟨g, hg, hc⟩
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, A.D.le hg, fun z => ?_⟩
    exact (he (mulPoint a z)).trans (congrArg (M.embed a) (hw.inv z).symm)

end ActsOnTorus

end Langlands.Stabilization.Geometric.Descent.Parameter
