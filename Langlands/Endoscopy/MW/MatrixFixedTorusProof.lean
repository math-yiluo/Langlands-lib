import Langlands.Endoscopy.MW.MatrixFixedTorus
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.Stabilization.Elliptic.DualModel.Connected

/-! # The cocharacter lattice of the intersection with the endoscopic dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.DualModelConstruction

namespace Langlands.Endoscopy.MW
open Parameter Data
universe u
set_option backward.isDefEq.respectTransparency false

namespace MatrixFixedTorus
variable {n : ℕ} {T U : CommGroupScheme (Spec (CommRingCat.of ℂ))}

private theorem std (A : MatrixRepresentation T.toGrp (Fin n)) (t : rationalPoints T.toGrp) :
    (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix
      (t ≫ A.hom.hom) = A.rationalMatrix t := by
  let R := MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)
  have he : R.restrict A = A := Category.comp_id A
  exact (R.rationalMatrix_restrict A t).symm.trans (by rw [he])

private theorem factor (hU : IsSplitTorus U.toGrp)
    (A : MatrixRepresentation T.toGrp (Fin n)) (B : MatrixRepresentation U.toGrp (Fin n))
    (hA : IsClosedSubgroup A) (h : B.rationalMatrix.range ≤ A.rationalMatrix.range) :
    ∃ j : U ⟶ T, CommGroupScheme.groupHom j ≫ A = B := by
  have : Smooth U.toGrp.X.hom := hU.smooth
  have : IsReduced U.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ U.toGrp.X.hom
  suffices ∃ f : U.toGrp ⟶ T.toGrp, f ≫ A = B by
    obtain ⟨f, hf⟩ := this
    exact ⟨Additive.ofMul f, hf⟩
  refine SubgroupFunctor.exists_factor_of_algClosed_points (i := B) (j := A) hA ?_
  intro z hz
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨y, hy⟩ := h (show B.rationalMatrix x ∈ B.rationalMatrix.range from ⟨x, rfl⟩)
  refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
  let R := MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)
  have : Mono R.hom.hom := inferInstanceAs (Mono (𝟙 _))
  apply R.rationalMatrix_injective
  exact (std A y).trans (hy.trans (std B x).symm)

private theorem mono (j : U ⟶ T) (hj : IsClosedSubgroup (CommGroupScheme.groupHom j)) : Mono j := by
  have := hj.mono_overHom
  constructor
  intro V x y h
  change CommGroupScheme.groupHom x = CommGroupScheme.groupHom y
  apply Grp.hom_ext
  apply (cancel_mono (CommGroupScheme.groupHom j).hom.hom).mp
  exact congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom) h

private theorem factors (A : MatrixRepresentation T.toGrp (Fin n))
    (B : MatrixRepresentation U.toGrp (Fin n)) (hA : IsClosedSubgroup A)
    (hB : IsClosedSubgroup B) (j : U ⟶ T) (hj : CommGroupScheme.groupHom j ≫ A = B)
    (ν : cocharacterLattice T)
    (h : (A.restrict (CommGroupScheme.groupHom ν)).rationalMatrix.range ≤ B.rationalMatrix.range) :
    ∃ ν₀ : cocharacterLattice U, ν₀ ≫ j = ν := by
  obtain ⟨ν₀, he⟩ := factor isSplitTorus_gm B (A.restrict (CommGroupScheme.groupHom ν)) hB h
  rw [← hj, ← Category.assoc] at he
  have := hA.mono_overHom
  refine ⟨ν₀, ?_⟩
  change CommGroupScheme.groupHom (ν₀ ≫ j) = CommGroupScheme.groupHom ν
  apply Grp.hom_ext
  apply (cancel_mono A.hom.hom).mp
  exact congrArg (fun f => f.hom.hom) he

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  (A : MatrixRepresentation T.toGrp (Fin L.n)) (r : T ≅ T)
  (hr : ∀ t, D.s * A.rationalMatrix t * D.s⁻¹ =
    A.rationalMatrix (rationalPoints.map (CommGroupScheme.groupHom r.hom) t))
include hr

private theorem fixed (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)
    (hA : IsClosedSubgroup A) (j : U ⟶ T)
    (hj : (A.restrict (CommGroupScheme.groupHom j)).rationalMatrix.range ≤ D.dual) :
    j ≫ r.hom = j := by
  have := hA.mono_overHom
  have := hT.isAffineHom
  have := isAffine_of_isAffineHom T.toGrp.X.hom
  change CommGroupScheme.groupHom (j ≫ r.hom) = CommGroupScheme.groupHom j
  apply Grp.hom_ext
  apply hU.hom_ext_kpoints
  intro x
  let t := x ≫ (CommGroupScheme.groupHom j).hom.hom
  have ht : A.rationalMatrix t ∈ D.dual := hj ⟨x, A.rationalMatrix_restrict _ x⟩
  have hmem : (D.dual : Set (ComplexGL L.n)) = _ := D.dual_eq
  change A.rationalMatrix t ∈ (D.dual : Set (ComplexGL L.n)) at ht
  rw [hmem] at ht
  have hc := (connectedComponentIn_subset _ 1 ht).2
  change D.s * A.rationalMatrix t = A.rationalMatrix t * D.s at hc
  change x ≫ (CommGroupScheme.groupHom j ≫ CommGroupScheme.groupHom r.hom).hom.hom = _
  rw [Grp.comp_hom_hom, ← Category.assoc]
  apply A.rationalMatrix_injective
  exact (hr t).symm.trans (by rw [hc, mul_inv_cancel_right])

private theorem mem_dual (h : A.rationalMatrix.range ≤ L.dual)
    (ν : cocharacterLattice T) (hν : ν ≫ r.hom = ν) :
    (A.restrict (CommGroupScheme.groupHom ν)).rationalMatrix.range ≤ D.dual := by
  let R := A.restrict (CommGroupScheme.groupHom ν)
  have hgm : IsSplitTorus (Gm (Spec (CommRingCat.of ℂ))).toGrp := isSplitTorus_gm
  have := hgm.connectedSpace
  have := hgm.isAffineHom
  have := hgm.smooth
  have := isAffine_of_isAffineHom (Gm (Spec (CommRingCat.of ℂ))).toGrp.X.hom
  have hc := isConnected_range_rationalMatrix R
  have hsub : Set.range R.rationalMatrix ⊆ {g | g ∈ L.dual ∧ D.s * g = g * D.s} := by
    rintro _ ⟨x, rfl⟩
    unfold R
    rw [MatrixRepresentation.rationalMatrix_restrict]
    refine ⟨h ⟨_, rfl⟩, ?_⟩
    apply mul_inv_eq_iff_eq_mul.mp
    rw [hr, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom]
    have hv : CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom r.hom =
        CommGroupScheme.groupHom ν := congrArg CommGroupScheme.groupHom hν
    rw [hv]
  change Set.range R.rationalMatrix ⊆ (D.dual : Set (ComplexGL L.n))
  rw [show (D.dual : Set (ComplexGL L.n)) = _ from D.dual_eq]
  exact hc.isPreconnected.subset_connectedComponentIn ⟨1, map_one _⟩ hsub

end MatrixFixedTorus
open MatrixFixedTorus

/-- The connected matrix centralizer captures every fixed one-parameter subgroup. -/
theorem matrixFixedTorus : MatrixFixedTorusStatement.{u} := by
  intro W _ _ L a D T U hT hU A B r hA hB h he hr
  obtain ⟨j, hj⟩ := factor hU A B hA (he.le.trans inf_le_left)
  have hcl := IsClosedSubgroup.of_comp hA (show IsClosedSubgroup (CommGroupScheme.groupHom j ≫ A)
    by rw [hj]; exact hB)
  have hj' : A.restrict (CommGroupScheme.groupHom j) = B := hj
  have hfix := fixed D A r hr hT hU hA j (by rw [hj', he]; exact inf_le_right)
  refine ⟨j, hcl, MatrixFixedTorus.mono j hcl, hj, hfix, fun ν => ⟨?_, ?_⟩⟩
  · rintro ⟨ν₀, rfl⟩
    rw [Category.assoc, hfix]
  · intro hν
    apply factors A B hA hB j hj ν
    rw [he]
    refine le_inf ?_ (mem_dual D A r hr h ν hν)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (A.rationalMatrix_restrict _ x).symm⟩

end Langlands.Endoscopy.MW
