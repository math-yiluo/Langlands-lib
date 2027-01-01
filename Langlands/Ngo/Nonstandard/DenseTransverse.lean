import Langlands.Ngo.Nonstandard.TransverseParameters
import Langlands.Ngo.Nonstandard.OpenParameter

/-! # Density and finite specializations of the transverse open -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory Order
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.GroupScheme

namespace Langlands.Ngo.Nonstandard.CameralChartData
open Hitchin Hitchin.JetFlat DeltaCodimension
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup

variable {k A : Type u} [Field k] [CommRing A] {X : Over (sp k)}
  (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left} {s : sp A ⟶ sp k}
  (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))

/-- Test the section at every point of the curve over every geometric point
of the parameter scheme mapping into the represented base. -/
def SimpleOn {Y : Scheme.{u}} (π : Y ⟶ sp A) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : sp Ω ⟶ Y) (x : sp Ω ⟶ X.left),
    x ≫ X.hom = (b ≫ π) ≫ s → H.SimpleAt (pointSection e (b ≫ π) rfl) x

theorem simpleOn_iff [Smooth X.hom] [IsProper X.hom] {Y : Scheme.{u}} (π : Y ⟶ sp A) :
    H.SimpleOn e π ↔ Set.range π.base ⊆ transverseOpen H.E (evaluation X e) := by
  constructor
  · rintro h _ ⟨y, rfl⟩
    let Ω := AlgebraicClosure (Y.residueField y)
    let b : sp Ω ⟶ Y := sm (algebraMap (Y.residueField y) Ω) ≫ Y.fromSpecResidueField y
    have hb : (b ≫ π) (IsLocalRing.closedPoint Ω) = π y := by
      rw [Scheme.Hom.comp_apply, show b (IsLocalRing.closedPoint Ω) = y from
        Scheme.fromSpecResidueField_apply y _]
    exact Set.mem_of_eq_of_mem hb.symm ((H.mem_transverse_iff e (b ≫ π)).mpr (h Ω b))
  · intro h Ω _ _ b
    exact (H.mem_transverse_iff e (b ≫ π)).mp (h ⟨_, rfl⟩)

private theorem generic_coheight {Y : Scheme.{u}} (y : genericPoints Y) :
    coheight y.val = 0 := by
  apply coheight_eq_zero.mpr
  intro z hz
  exact Scheme.le_iff_specializes.mpr (specializes_iff_closure_subset.mpr
    (y.property.2 isIrreducible_singleton.closure (Scheme.le_iff_specializes.mp hz).closure_subset))

variable [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  [GeometricallyConnected X.hom]
private local instance : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _

/-- Every irreducible component has transverse generic point. The degree bound
also gives density after any morphism lifting generalizations. -/
theorem denseTransverseThreshold :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ {A : Type u} [CommRing A] [IsLocallyNoetherian (sp A)] {s : sp A ⟶ sp k}
        (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))
        {Y : Scheme.{u}} (π : Y ⟶ sp A), GeneralizingMap π.base →
        Dense (π.base ⁻¹' (transverseOpen H.E (evaluation X e) : Set (sp A))) := by
  obtain ⟨d, hd⟩ := H.unmarkedThreshold
  refine ⟨d, ?_⟩
  intro D hD A _ _ s e Y π hπ y
  let C : irreducibleComponents (sp A) :=
    ⟨irreducibleComponent (π y), irreducibleComponent_mem_irreducibleComponents _⟩
  let η := genericPoints.ofComponent C
  have hs : η.val ⤳ π y := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  obtain ⟨z, hz, he⟩ := hπ hs
  refine closure_mono (Set.singleton_subset_iff.mpr ?_) (Specializes.mem_closure hz)
  change π z ∈ transverseOpen H.E (evaluation X e)
  rw [he]
  let Ω := AlgebraicClosure ((sp A).residueField η.val)
  let b : sp Ω ⟶ sp A := sm (algebraMap ((sp A).residueField η.val) Ω) ≫
    (sp A).fromSpecResidueField η.val
  have hb : b (IsLocalRing.closedPoint Ω) = η.val := Scheme.fromSpecResidueField_apply η.val _
  have hc : coheight (b (IsLocalRing.closedPoint Ω)) = 0 := by rw [hb]; exact generic_coheight η
  have : IsLocallyNoetherian (Over.mk s).left := inferInstanceAs (IsLocallyNoetherian (sp A))
  rw [← hb, H.mem_transverse_iff]
  exact hd D hD (Over.mk s) e Ω b hc

/-- Find an affine test open in any nonempty open of an irreducible flat
comparison scheme. The simple test holds there for all geometric sections. -/
theorem affineTransverseThreshold :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ {A : Type u} [CommRing A] [IsLocallyNoetherian (sp A)] {s : sp A ⟶ sp k}
        (e : (schemeYoneda (sp k)).obj (Over.mk s) ≅ base X (H.E.twistedBase D))
        {Y : Scheme.{u}} [IrreducibleSpace Y] (π : Y ⟶ sp A) [Flat π] (V : Y.Opens),
        (V : Set Y).Nonempty → ∃ U : Y.Opens, U ≤ V ∧ IsAffineOpen U ∧
          IrreducibleSpace U.toScheme ∧ H.SimpleOn e (U.ι ≫ π) := by
  obtain ⟨d, hd⟩ := H.denseTransverseThreshold
  refine ⟨d, ?_⟩
  intro D hD A _ _ s e Y _ π _ V hv
  have h := hd D hD e π (Flat.generalizingMap π)
  obtain ⟨y, hy, ht⟩ := dense_iff_inter_open.mp h V V.isOpen hv
  let W := V ⊓ π ⁻¹ᵁ transverseOpen H.E (evaluation X e)
  obtain ⟨U, ha, hu, sub⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ W from ⟨hy, ht⟩)
  have : PreirreducibleSpace U.toScheme := U.ι.isOpenEmbedding.preirreducibleSpace
  refine ⟨U, fun _ hx => (sub hx).1, ha, ⟨⟨⟨y, hu⟩⟩⟩, (H.simpleOn_iff _ _).mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (sub x.property).2

/-- On affine space there are transverse parameters in every sufficiently
large finite extension, even after imposing any further nonempty open. -/
theorem finiteTransverseThreshold :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ {ι : Type u} [Finite ι]
        (e : (schemeYoneda (sp k)).obj (Over.mk (Spec.algebraMap k (MvPolynomial ι k))) ≅
          base X (H.E.twistedBase D)) (V : (sp (MvPolynomial ι k)).Opens),
        (V : Set (sp (MvPolynomial ι k))).Nonempty →
        ∃ n : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Finite L], n ≤ Module.finrank k L →
          ∃ b : sp L ⟶ sp (MvPolynomial ι k), b ≫ Spec.algebraMap k (MvPolynomial ι k) =
            Spec.algebraMap k L ∧ b (IsLocalRing.closedPoint L) ∈ V ∧ H.SimpleOn e b := by
  obtain ⟨d, hd⟩ := H.denseTransverseThreshold
  refine ⟨d, ?_⟩
  intro D hD ι _ e V hv
  let Y := sp (MvPolynomial ι k)
  let s := Spec.algebraMap k (MvPolynomial ι k)
  let W := V ⊓ transverseOpen H.E (evaluation X e)
  have h := hd D hD e (𝟙 Y) (Flat.generalizingMap _)
  obtain ⟨y, hy, ht⟩ := dense_iff_inter_open.mp h V V.isOpen hv
  let P : OpenParameter k := {
    Z := Over.mk (𝟙 (sp k))
    ι := ι
    U := W
    nonempty := ⟨y, hy, ht⟩
    i := Over.homMk (W.ι ≫ s) (Category.comp_id _) }
  obtain ⟨n, hn⟩ := P.points_large
  refine ⟨n, ?_⟩
  intro L _ _ _ hL
  obtain ⟨b⟩ := hn L hL
  refine ⟨b.val ≫ W.ι, (Category.assoc _ _ _).trans b.property,
    (b.val (IsLocalRing.closedPoint L)).property.1, (H.simpleOn_iff _ _).mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (b.val x).property.2

end Langlands.Ngo.Nonstandard.CameralChartData
