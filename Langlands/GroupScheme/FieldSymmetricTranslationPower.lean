import Langlands.GroupScheme.FieldSymmetricTranslationClass
import Langlands.GroupScheme.SymmetricTranslation
import Langlands.AlgebraicGeometry.Picard.FieldExtensionLineBundlePowers
import Langlands.AlgebraicGeometry.Modules.TensorPowerDistributivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The symmetric translation power identity over an arbitrary field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.PointTopology
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.GroupScheme

open SymmetricTranslation

local notation "pullClass" => LineBundle.pullbackHom pullbackTensorComparisonIsIso

private theorem geometricRationalPoint_unit
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) :
    geometricRationalPoint (K := K) G.X (η[G.X] : RationalPoint k G.X) =
      η[((baseChange (Spec.algebraMap k K)).obj G).X] := by
  let b := Spec.algebraMap k K
  let H := (baseChange b).obj G
  have hG : (η[G.X] : RationalPoint k G.X) = 1 := by
    change η[G.X] = (1 : (𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ G.X)
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have hH : (η[H.X] : RationalPoint K H.X) = 1 := by
    change η[H.X] = (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ H.X)
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  change geometricRationalPoint (K := K) G.X (η[G.X] : RationalPoint k G.X) = η[H.X]
  apply (baseChangeBasePointsEquiv b G).injective
  rw [hH, map_one]
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, geometricRationalPoint_fst]
  rfl

/-- The tensor-power comparison for a parameter and its inverse over any field,
restricted to a smooth quasi-compact quasi-separated scheme mapping to the group. -/
theorem exists_symmetricTranslationPower_of_field
    (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (A X : Over (Spec (CommRingCat.of k)))
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [GeometricallyIntegral A.hom]
    [Smooth X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (i : A ⟶ G.X) (e a : RationalPoint k A) (he : e ≫ i = η[G.X])
    (v : X ⟶ G.X) (L : LineBundle G.X.left) :
    let Lpos := (LineBundle.pullback (v ≫ (GrpObj.mulRight (a ≫ i)).hom).left).obj L
    let Lneg := (LineBundle.pullback (v ≫ (GrpObj.mulRight (a ≫ i)).inv).left).obj L
    let L₀ := (LineBundle.pullback v.left).obj L
    ∃ n : ℕ, 0 < n ∧ Nonempty
      (Langlands.Scheme.Modules.tensorObj (tensorPow Lpos.obj n) (tensorPow Lneg.obj n) ≅
        tensorPow L₀.obj (n + n)) := by
  let K := AlgebraicClosure k
  let b := Spec.algebraMap k K
  let H := (baseChange b).obj G
  let A' := (Over.pullback b).obj A
  let X' := (Over.pullback b).obj X
  let i' : A' ⟶ H.X := (Over.pullback b).map i
  let v' : X' ⟶ H.X := (Over.pullback b).map v
  let e' : RationalPoint K A' := geometricRationalPoint (K := K) A e
  let a' : RationalPoint K A' := geometricRationalPoint (K := K) A a
  let qG : H.X.left ⟶ G.X.left := pullback.fst G.X.hom b
  let qX : X'.left ⟶ X.left := pullback.fst X.hom b
  have : IsSeparated A'.hom := inferInstanceAs (IsSeparated (pullback.snd A.hom b))
  have : LocallyOfFiniteType A'.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd A.hom b))
  have : GeometricallyIntegral A'.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd A.hom b))
  have : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsIntegral A'.left := GeometricallyIntegral.isIntegral_of_subsingleton A'.hom
  have : Smooth X'.hom := inferInstanceAs (Smooth (pullback.snd X.hom b))
  have : QuasiCompact X'.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom b))
  have he' : e' ≫ i' = η[H.X] := by
    change geometricRationalPoint (K := K) A e ≫ (Over.pullback b).map i = _
    rw [geometricRationalPoint_natural, he]
    exact geometricRationalPoint_unit k K G
  have ha' : (a' ≫ i').left ≫ qG = b ≫ (a ≫ i).left := by
    change (geometricRationalPoint (K := K) A a ≫ (Over.pullback b).map i).left ≫
      pullback.fst G.X.hom b = _
    rw [geometricRationalPoint_natural, geometricRationalPoint_fst]
  have hv : v'.left ≫ qG = qX ≫ v.left := pullback.lift_fst ..
  let t := GrpObj.mulRight (a ≫ i)
  let t' := GrpObj.mulRight (a' ≫ i')
  have hpos : (v' ≫ t'.hom).left ≫ qG = qX ≫ (v ≫ t.hom).left := by
    change (v'.left ≫ t'.hom.left) ≫ qG = qX ≫ v.left ≫ t.hom.left
    rw [Category.assoc, mulRight_hom_fst b G (a ≫ i) (a' ≫ i') ha',
      ← Category.assoc, hv, Category.assoc]
  have hneg : (v' ≫ t'.inv).left ≫ qG = qX ≫ (v ≫ t.inv).left := by
    change (v'.left ≫ t'.inv.left) ≫ qG = qX ≫ v.left ≫ t.inv.left
    rw [Category.assoc, mulRight_inv_fst b G (a ≫ i) (a' ≫ i') ha',
      ← Category.assoc, hv, Category.assoc]
  let c := LineBundle.isoClass pullbackTensorComparisonIsIso L
  have hgeom : pullClass (v' ≫ t'.hom).left (pullClass qG c) *
      pullClass (v' ≫ t'.inv).left (pullClass qG c) = pullClass v'.left (pullClass qG c) ^ 2 :=
    symmetricTranslationClass_of_algebraicallyClosed_of_quasiCompact K H A' X' i' e' a' he' v'
      ((LineBundle.pullback qG).obj L)
  simp only [LineBundle.pullbackHom_comp, hpos, hneg, hv] at hgeom
  let Lpos := (LineBundle.pullback (v ≫ t.hom).left).obj L
  let Lneg := (LineBundle.pullback (v ≫ t.inv).left).obj L
  let L₀ := (LineBundle.pullback v.left).obj L
  let N := LineBundle.tensor pullbackTensorComparisonIsIso Lpos Lneg
  let M := LineBundle.tensor pullbackTensorComparisonIsIso L₀ L₀
  have hclass : LineBundle.isoClass pullbackTensorComparisonIsIso ((LineBundle.pullback qX).obj N) =
      LineBundle.isoClass pullbackTensorComparisonIsIso ((LineBundle.pullback qX).obj M) := by
    change pullClass qX (LineBundle.isoClass pullbackTensorComparisonIsIso N) =
      pullClass qX (LineBundle.isoClass pullbackTensorComparisonIsIso M)
    simpa only [N, M, Lpos, Lneg, L₀, LineBundle.isoClass_tensor,
      ← LineBundle.pullbackHom_isoClass, map_mul, LineBundle.pullbackHom_comp, pow_two] using hgeom
  obtain ⟨ψ⟩ := LineBundle.isoClass_eq_iff.mp hclass
  obtain ⟨n, hn, ⟨hiso⟩⟩ := exists_pos_tensorPow_iso_of_algebraicFieldExtension k K X.hom N M
    ⟨(LineBundle.forget X'.left).mapIso ψ⟩
  exact ⟨n, hn, ⟨(tensorPowTensorIso Lpos.obj Lneg.obj n).symm ≪≫ hiso ≪≫
    tensorPowTensorIso L₀.obj L₀.obj n ≪≫ tensorPowAddIso L₀.obj n n⟩⟩

end Langlands.GroupScheme
