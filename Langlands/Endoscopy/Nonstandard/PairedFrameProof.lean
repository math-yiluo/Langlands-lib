import Langlands.Endoscopy.Nonstandard.NgoRealizationSteps
import Langlands.Ngo.Nonstandard.DenominatorProof

/-! # The paired Cartan isomorphism on lifts of paired toral points: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped ValuativeRel TensorProduct _root_.CategoryTheory.MonObj

attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra

section Points

variable {k : Type} [Field k]
local notation "K" => SeparableClosure (LaurentSeries k)

/-- The composite `k → k[[t]] → k((t)) → K`. -/
@[instance_reducible]
def laurentSepAlgebra (k : Type) [Field k] : Algebra k (SeparableClosure (LaurentSeries k)) :=
  ((algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))).comp
    ((algebraMap ↥𝒪[LaurentSeries k] (LaurentSeries k)).comp
      (algebraMap k ↥𝒪[LaurentSeries k]))).toAlgebra

attribute [local instance] laurentSepAlgebra

/-- The evaluation of polynomial functions on the split Cartan at a toral point. -/
def toralPointAlgHom {D : BasedDatum.{0,0,0}} (X : ToralPoint D K) : toralAlgebra k D.X →ₐ[k] K :=
  SymmetricAlgebra.lift (LinearMap.liftBaseChange k X)

theorem toralPointAlgHom_linear {D : BasedDatum.{0,0,0}} (X : ToralPoint D K) (x : D.X) :
    toralPointAlgHom X (toralLinear k x) = X x := by
  simp [toralPointAlgHom, toralLinear]

theorem toralPointMorphism_fst {D : BasedDatum.{0,0,0}} (X : ToralPoint D K) :
    (toralPointMorphism X).left ≫ Limits.pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (toralPointAlgHom X).toRingHom) :=
  Limits.pullback.lift_fst _ _ _

theorem toralPointMorphism_snd {D : BasedDatum.{0,0,0}} (X : ToralPoint D K) :
    (toralPointMorphism X).left ≫ Limits.pullback.snd _ _ =
      (geometricTest (laurentPoint k) K).hom :=
  Limits.pullback.lift_snd _ _ _

end Points

attribute [local instance] laurentSepAlgebra

/-- The evaluation at a toral point composed with a split comparison realizing `ψ` is the
evaluation at the paired toral point, when the lattice indices are prime to the characteristic. -/
theorem toralPointAlgHom_comp {A B : BasedDatum.{0,0,0}} (ψ : Isogeny A B) {k : Type} [Field k]
    (hk : GoodPrime ψ (ringChar k))
    (t : toralAlgebra k B.X ≃ₐ[k] toralAlgebra k A.X) (ht : IdentifiesLinear ψ t)
    (X : ToralPoint A (SeparableClosure (LaurentSeries k)))
    (Y : ToralPoint B (SeparableClosure (LaurentSeries k))) (hXY : PairedPoint ψ X Y) :
    (toralPointAlgHom X).comp t.toAlgHom = toralPointAlgHom Y := by
  obtain ⟨n, f, -, hn, hf, -⟩ := denominator ψ (ringChar k) hk
  have hnk : (n : SeparableClosure (LaurentSeries k)) ≠ 0 := by
    have h₀ : (n : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k (ringChar k)]
      exact hn
    rw [← map_natCast (algebraMap k (SeparableClosure (LaurentSeries k)))]
    exact (map_ne_zero_iff _ (algebraMap k _).injective).mpr h₀
  apply SymmetricAlgebra.algHom_ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  have hx : ψ.pull (ratMap B.X (n • x)) = ratMap A.X (f x) := by
    rw [map_nsmul, map_nsmul, hf]
  have hlin : t (toralLinear k (n • x)) = toralLinear k (f x) := ht _ _ hx
  have hY := hXY _ _ hx
  have key : toralPointAlgHom X (t (toralLinear k x)) = Y x := by
    have h₁ : (n : SeparableClosure (LaurentSeries k)) * toralPointAlgHom X (t (toralLinear k x)) =
        (n : SeparableClosure (LaurentSeries k)) * Y x := by
      have e₁ : toralLinear k (n • x) = (n : toralAlgebra k B.X) * toralLinear k x := by
        simp [toralLinear, nsmul_eq_mul]
      rw [e₁, map_mul, map_natCast] at hlin
      have h₂ := congrArg (toralPointAlgHom X) hlin
      rw [map_mul, map_natCast, toralPointAlgHom_linear] at h₂
      rw [h₂, ← hY, map_nsmul, nsmul_eq_mul]
    exact mul_left_cancel₀ hnk h₁
  have hr : (r ⊗ₜ[ℤ] x : k ⊗[ℤ] B.X) = r • (1 ⊗ₜ[ℤ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [LinearMap.coe_comp, Function.comp_apply, hr, map_smul]
  change r • toralPointAlgHom X (t (toralLinear k x)) = r • toralPointAlgHom Y (toralLinear k x)
  rw [key, toralPointAlgHom_linear]

theorem pairedFrame : PairedFrameStatement := by
  intro A B ψ k _ _ Γ _ P a b M N g h hk hgh q X Y hXY
  obtain ⟨t, c, ht, -, hsp, -⟩ := hgh
  rw [hsp q (toralPointMorphism X)]
  congr 1
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · rw [Over.comp_left, Category.assoc]
    simp only [Over.pullback_map_left, Limits.pullback.lift_fst]
    rw [← Category.assoc, toralPointMorphism_fst, toralPointMorphism_fst]
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (t : toralAlgebra k B.X →+* toralAlgebra k A.X)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom φ)))
      (toralPointAlgHom_comp ψ hk.1 t ht X Y hXY)
  · rw [Over.comp_left, Category.assoc]
    simp only [Over.pullback_map_left, Limits.pullback.lift_snd]
    rw [toralPointMorphism_snd, toralPointMorphism_snd]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
