import Langlands.GroupScheme.AffinePointFaithfullyFlatDescent
import Langlands.GroupScheme.Lie.AffineCoordinates
import Langlands.GroupScheme.FixedWeil.UnitExtension
import Langlands.Ngo.CameralComparison

/-! # Descent and uniqueness for a comparison on affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
universe u v z

namespace Langlands.Ngo.Cameral

section Descent

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
  {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (d : R) (j j' : affinePointFunctor G ⟶ F)

private theorem app_map {A C : CommAlgCat.{u} R} (f : A ⟶ C) (a : G.affinePoints A) :
    j.app C (G.affinePointMap f a) = F.map f (j.app A a) :=
  ConcreteCategory.congr_hom (j.naturality f) a

/-- Descent of a bijection and of agreement of two natural maps on the unit locus. -/
theorem comparison_descent
    (hF : ∀ {A C : CommAlgCat.{u} R} (f : A ⟶ C), Function.Injective f → Function.Injective (F.map f))
    (h : ∀ A : CommAlgCat.{u} R, IsUnit (algebraMap R A d) →
      ∃ (C : CommAlgCat.{u} R) (f : A ⟶ C), f.hom.toRingHom.FaithfullyFlat ∧
        Function.Bijective (j.app C) ∧ ∀ a, j'.app C a = j.app C a) :
    ∀ A : CommAlgCat.{u} R, IsUnit (algebraMap R A d) →
      Function.Bijective (j.app A) ∧ ∀ a, j'.app A a = j.app A a := by
  have hinj (A : CommAlgCat.{u} R) (hu : IsUnit (algebraMap R A d)) : Function.Injective (j.app A) := by
    obtain ⟨C, f, hf, hj, -⟩ := h A hu
    intro x y he
    apply AffinePointDescent.affinePointMap_injective G f hf
    apply hj.injective
    rw [app_map, app_map, he]
  intro A hu
  obtain ⟨C, f, hf, hj, he⟩ := h A hu
  have hi := hF f hf.injective
  refine ⟨⟨hinj A hu, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := hj.surjective (F.map f y)
    have hres {Z : CommAlgCat.{u} R} (a : C ⟶ Z) :
        j.app Z (G.affinePointMap a x) = F.map (f ≫ a) y := by
      rw [app_map, hx, F.map_comp]; rfl
    have hcomp (Z : CommAlgCat.{u} R) (a b : C ⟶ Z) (e : f ≫ a = f ≫ b) :
        G.affinePointMap a x = G.affinePointMap b x := by
      have hz : IsUnit (algebraMap R Z d) := by
        rw [← (f ≫ a).hom.commutes]
        exact hu.map _
      apply hinj Z hz
      rw [hres, hres, e]
    obtain ⟨z, hz⟩ := AffinePointDescent.exists_affinePointMap_eq G f hf x hcomp
    refine ⟨z, hi ?_⟩
    rw [← app_map, hz, hx]
  · intro a
    apply hi
    rw [← app_map, ← app_map, he]

/-- Equality on a principal open determines a transformation on all tests if
the source has flat affine coordinate algebra and the target preserves injections. -/
theorem comparison_ext [IsAffineHom G.X.hom] [Module.Flat R (Lie.coordinateAlgebra G)]
    (hd : d ∈ nonZeroDivisors R)
    (hF : ∀ {A C : CommAlgCat.{u} R} (f : A ⟶ C), Function.Injective f → Function.Injective (F.map f))
    (h : ∀ A : CommAlgCat.{u} R, IsUnit (algebraMap R A d) → ∀ a, j'.app A a = j.app A a) : j' = j := by
  let O := Lie.coordinateAlgebra G
  let s := algebraMap R O d
  let L := Localization.Away s
  let C := CommAlgCat.of R L
  let f : O ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom R O L)
  have hs : s ∈ nonZeroDivisors O := by
    refine mem_nonZeroDivisors_iff_left.mpr fun a ha => ?_
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := O) hd
      (show d • a = d • (0 : O) by rw [Algebra.smul_def, ha, smul_zero])
  have hi : Function.Injective f := IsLocalization.injective L (Submonoid.powers_le.mpr hs)
  have hu : IsUnit (algebraMap R C d) := by
    rw [← f.hom.commutes]
    exact IsLocalization.Away.algebraMap_isUnit s (S := L)
  let x : G.affinePoints O := (Lie.coordinateIso G).hom
  have he : j'.app O x = j.app O x := by
    apply hF f hi
    rw [← app_map, ← app_map, h C hu]
  apply NatTrans.ext
  funext A
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro a
  let g : O ⟶ A := CommAlgCat.ofHom (Lie.pointCoordinates G (A := A) a)
  have ha : G.affinePointMap g x = a := (Lie.pointCoordinates G (A := A)).symm_apply_apply a
  exact (congrArg (j'.app A) ha.symm).trans ((app_map j' g x).trans
    ((congrArg (F.map g) he).trans ((app_map j g x).symm.trans (congrArg (j.app A) ha))))

end Descent

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}

theorem fixed_map_injective [Module.Flat (toralInvariants k P) (toralAlgebra k X)]
    {A C : Test k P} (f : A ⟶ C) (hf : Function.Injective f) : Function.Injective ((fixed k P).map f) := by
  intro x y h
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply FixedWeil.extendUnit_injective (B := toralAlgebra k X) hf
  exact DFunLike.congr_fun (congrArg Subtype.val h) m

theorem regularIso_of_bijective [Finite I] {H : Test k P ⥤ GrpCat.{u}} {j : H ⟶ fixed k P}
    (h : ∀ A : Test k P, IsUnit (algebraMap (toralInvariants k P) A (rootDiscriminant k P)) →
      Function.Bijective (j.app A)) : IsRegularIso P j := by
  intro F _ _ hu
  let t := Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k P) F) j
  have (C : CommAlgCat.{u} (CommRingCat.of F)) : IsIso (t.app C) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h ((AffineWeil.restrictScalars (toralInvariants k P) F).obj C) (hu.map (algebraMap F C))
  exact NatIso.isIso_of_isIso_app t

end Langlands.Ngo.Cameral
