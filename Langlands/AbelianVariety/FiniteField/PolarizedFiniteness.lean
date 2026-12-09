import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicBundlePolarizationDeterminationProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicDirectImageReductionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFieldEmbeddingProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.TorsionConfigurationDeterminationReduction
import Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteFieldPoints
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.AlgebraicGeometry.RelativeProjectiveSpace.Geometry
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Finiteness of polarized abelian varieties over finite fields

Bounded equations for the canonical cubic embedding and the images of the
level sections give a finite set of codes for polarized isomorphism classes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.LinearSystem
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.ProjectiveSpace
open Langlands.AlgebraicGeometry.RelativeProjectiveSpace
open Langlands.SchemeModule

universe u

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open GroupScheme.Tate

attribute [local instance] HasDerivedCategory.standard

private theorem finite_points_of_compact {k : Type u} [Field k] [Finite k]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [CompactSpace X.left] :
    Finite (RingPoint k X k) := by
  let C := X.left.affineCover.finiteSubcover
  let U (i : C.I₀) := Over.mk (C.f i ≫ X.hom)
  let (i : C.I₀) : Finite (RingPoint k (U i) k) := by
    let : IsAffine (U i).left := inferInstanceAs (IsAffine (C.X i))
    let : LocallyOfFiniteType (U i).hom := inferInstanceAs (LocallyOfFiniteType (C.f i ≫ X.hom))
    exact Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteFieldPoints.finite_ringPoint k
  let f : (Σ i, RingPoint k (U i) k) → RingPoint k X k :=
    fun ⟨i, x⟩ => x ≫ Over.homMk (C.f i) rfl
  apply Finite.of_surjective f
  intro x
  let s := IsLocalRing.closedPoint k
  let i := C.idx (x.left s)
  have hr : Set.range x.left ⊆ Set.range (C.f i) := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t s]
    exact C.covers (x.left s)
  let y := IsOpenImmersion.lift (C.f i) x.left hr
  have hy : y ≫ C.f i = x.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨i, Over.homMk y (by
    change y ≫ (C.f i ≫ X.hom) = (ringTest k k).hom
    rw [← Category.assoc, hy, Over.w x])⟩, ?_⟩
  exact Over.OverMorphism.ext hy

private theorem finite_boundedProjectiveIdeals (k : Type u) [Field k] [Finite k] (m D : ℕ) :
    Finite {I : (ProjectiveSpace k m).IdealSheafData // HasBoundedHomogeneousEquations I D} := by
  let : Finite (MvPolynomial.restrictTotalDegree (Fin (m + 1)) k D) :=
    Cardinal.lt_aleph0_iff_finite.mp (cardinal_lt_aleph0_of_finiteDimensional k _)
  let P (d : Fin (D + 1)) := {F : MvPolynomial (Fin (m + 1)) k // F.IsHomogeneous d.val}
  let (d : Fin (D + 1)) : Finite (P d) :=
    Finite.of_injective
      (fun F => (⟨F.val, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (F.property.totalDegree_le.trans (Nat.le_of_lt_succ d.isLt))⟩ :
          MvPolynomial.restrictTotalDegree (Fin (m + 1)) k D))
      (fun F G h => Subtype.ext (congrArg
        (fun H : MvPolynomial.restrictTotalDegree (Fin (m + 1)) k D => H.val) h))
  let code (I : {I : (ProjectiveSpace k m).IdealSheafData // HasBoundedHomogeneousEquations I D}) :
      Set (Σ d, P d) := {a | HomogeneousVanishes I.val a.2.property}
  apply Finite.of_injective code
  intro I J h
  apply Subtype.ext
  apply I.property.eq_of_vanishing_iff J.property
  intro d F hF hd
  exact Set.ext_iff.mp h ⟨⟨d, Nat.lt_succ_of_le hd⟩, ⟨F, hF⟩⟩

/-- Every polarized datum over a field admits a canonical cubic embedding after choosing
a basis of its global sections. -/
theorem Datum.exists_cubicEmbedding {P : Prerequisites.{u}} {k : Type u} [Field k]
    {g d n : ℕ} (a : Datum P (Spec (.of k)) g d n) (hd : 0 < d) :
    ∃ ψ : a.abelian.X.left ⟶ RelativeProjectiveSpace (Spec (.of k)) (cubicProjectiveDimension g d),
      a.IsCubicEmbedding ψ := by
  obtain ⟨hEpi, hemb⟩ := cubicFieldEmbedding P k g d n hd a
  let := hEpi
  let : a.rigidificationModule.IsQuasicoherent := (a.closure_comparison hd).1
  have hgeo : GeometricFibreCohomologyDegreeZero a.abelian.X.hom a.cubicBundle (6 ^ g * d) := by
    intro K _ _ φ X' p f' hp
    obtain ⟨hz, hr⟩ :=
      a.cubicBundle_chosenGeometricFibre cubicFibreCohomology hd K (Spec.map φ)
    let e i := (nonempty_relativeCohomology_iso_chosenPullback hp a.cubicBundle.obj i).some
    exact ⟨fun i hi => (hz i hi).of_iso (e i), (e 0).toLinearEquiv.finrank_eq.trans hr⟩
  let V := (relativeGlobalSections a.abelian.X.hom).obj a.cubicBundle.obj
  let m := cubicProjectiveDimension g d
  obtain ⟨hfin, _, hrank, _⟩ :=
    sections_of_geometricFibreCohomologyDegreeZero a.abelian.X.hom a.cubicBundle hgeo
  let : FiniteDimensional k V := hfin
  have hV : Module.finrank k V = m + 1 := by
    have h := hrank (IsLocalRing.closedPoint k)
    simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      m, cubicProjectiveDimension_add_one g d hd] using h
  let b := Module.finBasisOfFinrankEq k V hV
  let hb := a.basis_generates b
  exact ⟨relativeLinearSystemMap a.abelian.X.hom hb,
    ⟨relativeLinearSystemMap_toBase _ _, hemb m b hb,
      ⟨relativeLinearSystemTwistIso (L := a.cubicBundle) (fun j => b j) a.abelian.X.hom hb⟩⟩⟩

/-- The equivalence relation of polarized isomorphism preserving the ordered level. -/
def polarizedIsoSetoid (P : Prerequisites.{u}) (S : Scheme.{u}) (g d n : ℕ) :
    Setoid (Datum P S g d n) :=
  Langlands.AbelianScheme.PolarizedFiniteLevel.datumSetoid P S g d n

private theorem ker_comap_iso {X Y Z : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (e : Y ≅ Z) : (i ≫ e.hom).ker.comap e.hom = i.ker := by
  have h : IsPullback i (𝟙 X) e.hom (i ≫ e.hom) :=
    IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  simpa only [Scheme.Hom.ker_comp_of_isIso] using congrArg Scheme.Hom.ker h.isoPullback_hom_fst

/-- There are finitely many polarized isomorphism classes of given dimension and
polarization degree over a finite field, with any fixed ordered full level. -/
theorem finite_polarizedIsoClasses (P : Prerequisites.{u}) (k : Type u) [Field k] [Finite k]
    (g d n : ℕ) [NeZero n] (hd : 0 < d) :
    Finite (Quotient (polarizedIsoSetoid P (Spec (.of k)) g d n)) := by
  let S := Spec (.of k)
  let m := cubicProjectiveDimension g d
  let Y := Over.mk (RelativeProjectiveSpace.toBase S m)
  let e := (polynomialIsoSpec k m).symm
  let : IsProper Y.hom := inferInstanceAs (IsProper (RelativeProjectiveSpace.toBase S m))
  let : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  let : Finite (RingPoint k Y k) := finite_points_of_compact Y
  obtain ⟨D, hD⟩ := exists_boundedEquations_cubicEmbedding.{u} g d m
  let : Finite {I : (ProjectiveSpace k m).IdealSheafData // HasBoundedHomogeneousEquations I D} :=
    finite_boundedProjectiveIdeals k m D
  let Q := Quotient (polarizedIsoSetoid P S g d n)
  have hc (q : Q) := q.out.exists_cubicEmbedding hd
  choose ψ hψ using hc
  let code (q : Q) :
      {I : (ProjectiveSpace k m).IdealSheafData // HasBoundedHomogeneousEquations I D} ×
      ((Fin (2 * g) → ZMod n) → RingPoint k Y k) :=
    (⟨(ψ q ≫ e.hom).ker, hD P n k q.out (ψ q) (hψ q)⟩,
      fun r => (ringTestSelfIso k).hom ≫ Over.homMk (q.out.torsionPoint r ≫ ψ q) (by
        change (q.out.torsionPoint r ≫ ψ q) ≫ RelativeProjectiveSpace.toBase S m = 𝟙 S
        rw [Category.assoc, (hψ q).toBase, q.out.torsionPoint_hom]))
  apply Finite.of_injective code
  intro a b hab
  have hk : (ψ a ≫ e.hom).ker = (ψ b ≫ e.hom).ker :=
    congrArg (fun c => c.1.val) hab
  have hpa := (hψ a).isClosedImmersion
  have hpb := (hψ b).isClosedImmersion
  have hker : (ψ a).ker = (ψ b).ker :=
    (ker_comap_iso (ψ a) e).symm.trans ((congrArg (fun I => I.comap e.hom) hk).trans
      (ker_comap_iso (ψ b) e))
  have hp (r : Fin (2 * g) → ZMod n) : a.out.torsionPoint r ≫ ψ a = b.out.torsionPoint r ≫ ψ b := by
    have h := congrArg (fun c => c.2 r) hab
    have h' := (cancel_epi (ringTestSelfIso k).hom).mp h
    exact congrArg Over.Hom.left h'
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  exact Quotient.sound ((hψ a).nonempty_polarizedIso_of_ker_eq
    cubicBundlePolarizationDetermination (hψ b) hker hp)

/-- Level one is the trivial torsion basis, so counts with level one apply to every
polarized abelian scheme. -/
def trivialFullLevel {S : Scheme.{u}} (A : AbelianScheme S) (g : ℕ) : FullLevel A g 1 where
  sections := fun _ => 0
  full K _ _ s := by
    let : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    let : Subsingleton (Level A.toGrp (Over.mk s) 1) := Module.subsingleton (ZMod 1) _
    exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _), fun _ => Subsingleton.elim _ _⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel
