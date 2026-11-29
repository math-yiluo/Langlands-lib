import Langlands.AlgebraicGeometry.NoetherianLocallyClosedClosure
import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen
import Langlands.AlgebraicGeometry.SmoothDvrFibreGenericPoints
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.CommutativeAlgebra.HenselianSections

/-! # Density of integral sections on the generic fibre of a smooth DVR scheme -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.CommutativeAlgebra.HenselianSections

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry

private theorem closedFibre_exists_section {R : Type u} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (hX : ∃ x, f x = IsLocalRing.closedPoint R) :
    ∃ σ : Spec (CommRingCat.of R) ⟶ X, σ ≫ f = 𝟙 _ := by
  let k := IsLocalRing.ResidueField R
  let b := Spec.algebraMap R k
  have hb : b (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := by
    rw [show IsLocalRing.closedPoint k = (⟨⊥, inferInstance⟩ : PrimeSpectrum k) from
      Subsingleton.elim _ _]
    apply PrimeSpectrum.ext
    exact IsLocalRing.ker_residue (R := R)
  obtain ⟨x, hx⟩ := hX
  obtain ⟨z, _, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f b)
    x (IsLocalRing.closedPoint k) (hx.trans hb.symm)
  let Y := Over.mk (pullback.snd f b)
  have : Smooth Y.hom := inferInstanceAs (Smooth (pullback.snd f b))
  have hd := hasDenseRationalPoints_of_smooth_of_isSepClosed k Y
  obtain ⟨y, hy, _⟩ := hd.exists_mem_open isOpen_univ
    (show (Set.univ : Set Y.left).Nonempty from ⟨z, trivial⟩)
  obtain ⟨r, _, _⟩ := Set.mem_iUnion.mp hy
  let s := r.left ≫ pullback.fst f b
  have hs : s ≫ f = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (r.left ≫ Y.hom) ≫ b = b
    rw [Over.w r]
    exact Category.id_comp _
  obtain ⟨σ, hσ, _⟩ := exists_section_of_smooth_of_surjective
    (IsLocalRing.residue_surjective (R := R)) f s hs
  exact ⟨σ, hσ⟩

/-- For an integral smooth scheme over a strictly Henselian DVR, a section can meet
a prescribed nonempty generic-fibre open and a prescribed open meeting the closed fibre. -/
theorem exists_section_with_generic_and_closed_mem {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {X : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (V W : X.Opens) (hVne : (V : Set X).Nonempty)
    (hW : ∃ x ∈ W, f x = IsLocalRing.closedPoint R) :
    ∃ σ : Spec (CommRingCat.of R) ⟶ X, σ ≫ f = 𝟙 _ ∧
      σ (⊥ : PrimeSpectrum R) ∈ V ∧ σ (IsLocalRing.closedPoint R) ∈ W := by
  let U := f ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R
  let C := closure ((U : Set X) ∩ (V : Set X)ᶜ)
  let T : X.Opens := W ⊓ ⟨Cᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨x, hxW, hxs⟩ := hW
  obtain ⟨z, hz, hzf, hzx⟩ := exists_fibreGenericPoint_specializes f x
  have hzs := hzf.trans hxs
  have hzC : z ∉ C := by
    intro hzC
    obtain ⟨y, hy, hyz⟩ :=
      exists_specializes_of_mem_closure_inter U.isOpen V.isOpen.isClosed_compl hzC
    have hyη : f y ≠ IsLocalRing.closedPoint R := hy.1
    have hyne : y ≠ z := fun h ↦ hyη (h ▸ hzs)
    obtain ⟨v, hv⟩ := hVne
    have heV : genericPoint X ∈ V := (genericPoint_specializes v).mem_open V.isOpen hv
    have hene : genericPoint X ≠ y := fun h ↦ hy.2 (h ▸ heV)
    let _ : PartialOrder X := specializationOrder X
    have hzy : z < y := lt_of_le_of_ne (show z ≤ y from hyz) hyne.symm
    have hye : y < genericPoint X :=
      lt_of_le_of_ne (show y ≤ genericPoint X from genericPoint_specializes y) hene.symm
    have hdim := SmoothDvrFibreGenericPoints.ringKrullDim_stalk_le_one R X f z hz
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    have hco : Order.coheight z ≤ 1 := WithBot.coe_le_coe.mp hdim
    have hyco := (Order.coheight_le_coe_iff (n := 1)).mp hco y hzy
    have hOne : 1 ≤ Order.coheight y := calc
      1 ≤ Order.coheight (genericPoint X) + 1 := by
        simpa only [zero_add] using
          add_le_add_left (show 0 ≤ Order.coheight (genericPoint X) from zero_le) 1
      _ ≤ Order.coheight y := Order.coheight_add_one_le hye
    exact (not_lt_of_ge hOne) hyco
  let q := T.ι ≫ f
  have : Smooth q := inferInstanceAs (Smooth (T.ι ≫ f))
  have hT : ∃ t : T.toScheme, q t = IsLocalRing.closedPoint R :=
    ⟨⟨z, hzx.mem_open W.isOpen hxW, hzC⟩, hzs⟩
  obtain ⟨σ₀, hσ₀⟩ := closedFibre_exists_section q hT
  let σ := σ₀ ≫ T.ι
  have hσ : σ ≫ f = 𝟙 _ := by simpa only [σ, Category.assoc, q] using hσ₀
  have hsT (s : Spec (CommRingCat.of R)) : σ s ∈ T := (σ₀ s).2
  have hp : f (σ (⊥ : PrimeSpectrum R)) = (⊥ : PrimeSpectrum R) := by
    have e := congrArg (fun k : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) ↦
      k (⊥ : PrimeSpectrum R)) hσ
    exact e
  have hη : σ (⊥ : PrimeSpectrum R) ∈ U := by
    change f (σ (⊥ : PrimeSpectrum R)) ≠ IsLocalRing.closedPoint R
    rw [hp]
    intro e
    exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal e.symm)
  refine ⟨σ, hσ, ?_, (hsT (IsLocalRing.closedPoint R)).1⟩
  by_contra hv
  exact (hsT (⊥ : PrimeSpectrum R)).2 (subset_closure ⟨hη, hv⟩)

end Langlands.AlgebraicGeometry
