import Langlands.Endoscopy.MW.MatrixRoots
import Langlands.Endoscopy.MW.DualNorm
import Langlands.Endoscopy.MW.LatticeNormProof
import Langlands.Endoscopy.MW.MatrixTripletProof
import Langlands.Endoscopy.MW.MatrixAlignmentProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # Coroot transport by lifting the map on derived groups -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj
open private Langlands.Endoscopy.MW.MatrixAlignment.range_inner from
  Langlands.Endoscopy.MW.MatrixAlignmentProof

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter SimultaneousTransfer RootCentre
attribute [local instance] geometricAffine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace MatrixRoots

open AlgebraicFundamentalGroup

variable {k : Type} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}

private theorem torus_lift (a : Choice k H) (b : Choice k G) (f : H ⟶ G)
    (j : a.torus ⟶ b.torus) (hj : a.inclusion ≫ f = CommGroupScheme.groupHom j ≫ b.inclusion) :
    ∃ t : a.scTorus ⟶ b.scTorus, t ≫ b.scToTorus = a.scToTorus ≫ j := by
  have h : (a.scInclusion ≫ a.coverMap b f) ≫ (b.covering ≫ b.derivedInclusion) =
      (CommGroupScheme.groupHom a.scToTorus ≫ CommGroupScheme.groupHom j) ≫ b.inclusion := by
    rw [Category.assoc, a.coverMap_comp_ambient, ← Category.assoc, a.scInclusion_comp,
      Category.assoc, hj, Category.assoc]
  exact ⟨Additive.ofMul (pullback.lift _ _ h), congrArg Additive.ofMul (pullback.lift_snd _ _ h)⟩

private theorem maps_into_span [IsAffineHom G.X.hom] (P : SplitPinning G)
    {D C : GroupScheme (Spec (CommRingCat.of k))} (d : D ⟶ G) (π : C ⟶ D)
    (h : IsSimplyConnectedDerivedCover d π)
    (ν : cocharacterLattice (P.derivedCoverChoice d π h).scTorus) :
    ν ≫ (P.derivedCoverChoice d π h).scToTorus ∈ P.rootDatum.corootSpan ℤ := by
  have hsc := h.isSimplyConnectedCover.isSimplyConnected
  have := hsc.isSemisimple.isConnectedReductive.isAffineHom
  let q := P.derivedCoverPinning d π h
  let p := q.pinning
  let a := P.derivedCoverChoice d π h
  let f := q.torusIso.hom ≫ a.scToTorus
  have hspan := splitSimplyConnectedCorootSpan k C hsc p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  have hle : p.rootDatum.corootSpan ℤ ≤
      (P.rootDatum.corootSpan ℤ).comap (RealTorusSpace.cocharacterMapInt f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change p.rootDatum.coroot i ≫ f ∈ P.rootDatum.corootSpan ℤ
    exact Submodule.subset_span ⟨q.indexEquiv i, (q.coroot_eq i).symm⟩
  have hmem := hle (show ν ≫ q.torusIso.inv ∈ p.rootDatum.corootSpan ℤ by rw [hspan]; trivial)
  change (ν ≫ q.torusIso.inv) ≫ (q.torusIso.hom ≫ a.scToTorus) ∈ P.rootDatum.corootSpan ℤ at hmem
  rwa [Category.assoc, Iso.inv_hom_id_assoc] at hmem

private theorem coroot [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (Q : SplitPinning H) (P : SplitPinning G) (f : H ⟶ G) (j : Q.torus ⟶ P.torus)
    (hj : Q.inclusion ≫ f = CommGroupScheme.groupHom j ≫ P.inclusion) (i : Q.rootIndex) :
    Q.rootDatum.coroot i ≫ j ∈ P.rootDatum.corootSpan ℤ := by
  obtain ⟨D, C, d, π, h⟩ := simplyConnectedDerivedCoverExistence k H Q.isConnectedReductive
  obtain ⟨E, B, e, τ, h'⟩ := simplyConnectedDerivedCoverExistence k G P.isConnectedReductive
  let a := Q.derivedCoverChoice d π h
  let b := P.derivedCoverChoice e τ h'
  have := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  let q := Q.derivedCoverPinning d π h
  obtain ⟨t, ht⟩ := torus_lift a b f j hj
  obtain ⟨r, rfl⟩ := q.indexEquiv.surjective i
  have hmem := maps_into_span P e τ h' (q.pinning.rootDatum.coroot r ≫ q.torusIso.hom ≫ t)
  rw [← q.coroot_eq, Category.assoc, Category.assoc, ← ht]
  rwa [Category.assoc, Category.assoc] at hmem

private theorem std {n : ℕ} {U : GroupScheme (Spec (CommRingCat.of ℂ))}
    (R : MatrixRepresentation U (Fin n)) (x : rationalPoints U) :
    (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)).rationalMatrix
      (x ≫ R.hom.hom) = R.rationalMatrix x := by
  let A := MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)
  have he : A.restrict R = R := Category.comp_id R
  exact (A.rationalMatrix_restrict R x).symm.trans (by rw [he])

private theorem factor {n : ℕ} {U V : GroupScheme (Spec (CommRingCat.of ℂ))}
    (hU : IsConnectedReductive U) (S : MatrixRepresentation U (Fin n))
    (R : MatrixRepresentation V (Fin n)) (hR : IsClosedSubgroup R)
    (h : S.rationalMatrix.range ≤ R.rationalMatrix.range) :
    ∃ f : U ⟶ V, f ≫ R = S := by
  have := hU.smooth
  have : IsReduced U.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ U.X.hom
  refine SubgroupFunctor.exists_factor_of_algClosed_points (i := S) (j := R) hR ?_
  intro z hz
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨y, hy⟩ := h (show S.rationalMatrix x ∈ S.rationalMatrix.range from ⟨x, rfl⟩)
  refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
  let A := MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)
  have : Mono A.hom.hom := inferInstanceAs (Mono (𝟙 _))
  apply A.rationalMatrix_injective
  exact (std R y).trans (hy.trans (std S x).symm)

private theorem dual_coroot (P : BasedDatum.{0,0,0}) (x : P.X)
    (h : cocharEquiv ℂ P.datum.flip x ∈ (complexPin P).rootDatum.corootSpan ℤ) :
    x ∈ P.datum.rootSpan ℤ := by
  let e := cocharEquiv ℂ P.datum.flip
  have hle : (complexPin P).rootDatum.corootSpan ℤ ≤
      (P.datum.rootSpan ℤ).comap e.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change e.symm (e (P.datum.root i)) ∈ P.datum.rootSpan ℤ
    rw [LinearEquiv.symm_apply_apply]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hm := hle h
  change e.symm (e x) ∈ P.datum.rootSpan ℤ at hm
  rwa [LinearEquiv.symm_apply_apply] at hm

private theorem matrix_coroot (P Q : BasedDatum.{0,0,0}) {n : ℕ}
    (R : MatrixRepresentation (complexDual P) (Fin n))
    (S : MatrixRepresentation (complexDual Q) (Fin n))
    (hR : IsClosedSubgroup R) (h : S.rationalMatrix.range ≤ R.rationalMatrix.range)
    (j : DualNorm.torus Q ⟶ DualNorm.torus P)
    (hj : CommGroupScheme.groupHom j ≫ realizedTorus (P := P) R = realizedTorus (P := Q) S)
    (i : Q.I) : cocharEquiv ℂ Q.datum.flip (Q.datum.root i) ≫ j ∈
      (complexPin P).rootDatum.corootSpan ℤ := by
  obtain ⟨f, hf⟩ := factor (complexPin Q).isConnectedReductive S R hR h
  have he : (complexPin Q).inclusion ≫ f = CommGroupScheme.groupHom j ≫ (complexPin P).inclusion := by
    have := hR.mono_overHom
    apply Grp.hom_ext
    apply (cancel_mono R.hom.hom).mp
    have eq : ((complexPin Q).inclusion ≫ f) ≫ R =
        (CommGroupScheme.groupHom j ≫ (complexPin P).inclusion) ≫ R := by
      rw [Category.assoc, Category.assoc, hf]
      exact hj.symm
    exact congrArg (fun z => z.hom.hom) eq
  exact coroot (complexPin Q) (complexPin P) f j he i

end MatrixRoots

/-- A lifted coroot belongs to the integral coroot lattice in the ambient group. -/
theorem matrixRoots : MatrixRootsStatement := by
  refine ⟨MatrixRoots.coroot, ?_⟩
  intro F _ _ G H _ _ _ d θ W _ _ ρ C a D d' S M hS
  let P := pinningDatum d
  let Q := pinningDatum d'
  let R := C.R.restrict ((DualGroup d).innerIso M.x).hom
  have hR : IsClosedSubgroup R := IsClosedSubgroup.iso_comp _ C.closed
  have h : S.rationalMatrix.range ≤ R.rationalMatrix.range := by
    rw [hS, show R.rationalMatrix.range = _ from
      Langlands.Endoscopy.MW.MatrixAlignment.range_inner C.R M.x, ← C.dual_eq]
    exact fun g hx => D.le (show (g, (1 : W)) ∈ D.group from hx)
  intro N χ hχ
  change χ ∈ roots d'.toSplitPinning.inclusion at hχ
  rw [← d'.toSplitPinning.isRootDatum.2.1] at hχ
  obtain ⟨i, rfl⟩ := hχ
  have hp := ((latticeNorm.1 M.aligned.N).1 M.aligned.N.chart.ξ).mp rfl
  change characterLattice.comapHom (CommGroupScheme.groupHom M.aligned.N.chart.ξ)
    (Q.datum.root i) ∈ Submodule.span ℤ (roots d.toSplitPinning.inclusion)
  rw [← d.toSplitPinning.isRootDatum.2.1]
  have hm : M.aligned.N.f (Q.datum.root i) ∈ P.datum.rootSpan ℤ := by
    apply MatrixRoots.dual_coroot P
    rw [M.aligned.push]
    exact MatrixRoots.matrix_coroot P Q R S hR h M.aligned.j M.aligned.represents i
  rw [← hp] at hm
  exact hm

end Langlands.Endoscopy.MW
