import Langlands.Endoscopy.EllipticSL2.CentralTranslation
import Langlands.Endoscopy.EllipticSL2.RealStability
import Langlands.Endoscopy.EllipticSL2.PadicRegular

/-! # Central projections on real and nonarchimedean group tests -/

noncomputable section

open scoped MatrixGroups ContDiff QuadraticAlgebra
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

section Projection

variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  (J : Module.End ℂ E) (ε : ℂ)

/-- Projection onto the `ε` eigenspace when `J` and `ε` square to the identity. -/
def centralAverage : Module.End ℂ E :=
  (2 : ℂ)⁻¹ • (LinearMap.id + ε • J)

theorem centralAverage_apply (x : E) : centralAverage J ε x = (2 : ℂ)⁻¹ • (x + ε • J x) := rfl

theorem centralAverage_sign (hJ : Function.Involutive J) (hε : ε ^ 2 = 1) (x : E) :
    J (centralAverage J ε x) = ε • centralAverage J ε x := by
  rw [centralAverage_apply, map_smul, map_add, map_smul, hJ x, smul_comm ε (2 : ℂ)⁻¹,
    smul_add ε x (ε • J x), smul_smul ε ε, ← sq, hε, one_smul, add_comm]

theorem map_centralAverage (hε : ε ^ 2 = 1) (T : E →ₗ[ℂ] V) (x : E)
    (h : T (J x) = ε • T x) : T (centralAverage J ε x) = T x := by
  rw [centralAverage_apply, map_smul, map_add, map_smul, h, smul_smul, ← sq, hε, one_smul,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem centralAverage_fixed (hε : ε ^ 2 = 1) (x : E) (h : J x = ε • x) :
    centralAverage J ε x = x := map_centralAverage J ε hε LinearMap.id x h

theorem centralAverage_commute (D : Module.End ℂ E) (h : ∀ x, J (D x) = D (J x)) (x : E) :
    centralAverage J ε (D x) = D (centralAverage J ε x) := by
  rw [centralAverage_apply, centralAverage_apply, map_smul, map_add, map_smul, h]

theorem centralAverage_differences {A : Type*} (D : A → Module.End ℂ E)
    (h : ∀ a x, J (D a x) = D a (J x)) {x : E} (hx : x ∈ differences D) :
    centralAverage J ε x ∈ differences D := by
  suffices differences D ≤ (differences D).comap (centralAverage J ε) from this hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,f,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, centralAverage_commute J ε _ (h a)]
  exact mem_differences D a _

end Projection

section Transfer

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)] {ε : ℂ}

theorem hasTransferSign_iff_of_central {S : Submodule ℂ (Torus d → ℂ)} {g k : S}
    (h : ∀ z, g.val (torusMinusOne d * z) = normWeight d (-1) * k.val z) :
    HasTransferSign ε g.val ↔ k = ε • g := by
  have hn : normWeight d (-1) ≠ 0 := by
    intro he
    have ha := normWeight_sq (d := d) (neg_ne_zero.mpr one_ne_zero)
    simp [he] at ha
  constructor
  · intro hs
    apply Subtype.ext
    funext z
    exact mul_left_cancel₀ hn ((h z).symm.trans ((hs z).trans (mul_assoc _ _ _)))
  · rintro rfl z
    rw [h z, mul_assoc]
    rfl

end Transfer

section Topology

variable {F : Type} [NontriviallyNormedField F]

private theorem continuous_negSL : Continuous (fun x : SL(2, F) => -x) := by
  rw [show (fun x : SL(2, F) => -x) = (fun x => (-1 : SL(2, F)) * x) from
    funext (fun x => (neg_one_mul x).symm)]
  exact continuous_const.mul continuous_id

/-- Multiplication by the scalar matrix `-I`. -/
def centralHomeomorph (F : Type) [NontriviallyNormedField F] : SL(2, F) ≃ₜ SL(2, F) where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_negSL
  continuous_invFun := continuous_negSL

/-- Pullback by the central translation on Schwartz–Bruhat tests. -/
def negTest : Module.End ℂ (SchwartzBruhat (SL(2, F))) where
  toFun f := ⟨f ∘ centralHomeomorph F, f.locallyConstant.comp_continuous (centralHomeomorph F).continuous,
    f.hasCompactSupport.comp_homeomorph (centralHomeomorph F)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem negTest_apply (f : SchwartzBruhat (SL(2, F))) (x : SL(2, F)) : negTest f x = f (-x) := rfl

theorem negTest_involutive : Function.Involutive (negTest (F := F)) := by
  intro f
  apply Subtype.ext
  funext x
  exact congrArg (⇑f) (neg_neg x)

theorem negTest_dilateTest (a : Fˣ) (f : SchwartzBruhat (SL(2, F))) :
    negTest (dilateTest a f) = dilateTest a (negTest f) := by
  apply Subtype.ext
  funext x
  exact congrArg (⇑f) (dilate_neg a x)

theorem hasCentralSign_iff_negTest {ε : ℂ} {f : SchwartzBruhat (SL(2, F))} :
    HasCentralSign ε f ↔ negTest f = ε • f := by
  exact ⟨fun h => Subtype.ext (funext h),fun h x => congrArg (fun y : SchwartzBruhat (SL(2, F)) => y x) h⟩

end Topology

section Real

open RealSheets

/-- Pullback by the central translation on smooth compactly supported real tests. -/
def realNegTest : Module.End ℂ groupTests where
  toFun f := ⟨f.val ∘ centralHomeomorph ℝ,
    f.property.1.comp_homeomorph (centralHomeomorph ℝ), by
      obtain ⟨G,hG,h⟩ := f.property.2
      refine ⟨G ∘ Neg.neg, hG.comp contDiff_neg, ?_⟩
      rw [← h]
      funext x
      change G (-matrixCoords x) = G (matrixCoords (-x))
      apply congrArg G
      ext <;> simp [matrixCoords] <;> ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realNegTest_involutive : Function.Involutive realNegTest := by
  intro f
  apply Subtype.ext
  funext x
  exact congrArg f.val (neg_neg x)

theorem realNegTest_reflection (f : groupTests) :
    realNegTest (realReflection f) = realReflection (realNegTest f) := by
  apply Subtype.ext
  funext x
  exact congrArg f.val (dilate_neg (-1) x)

theorem hasCentralSign_iff_realNegTest {ε : ℂ} {f : groupTests} :
    HasCentralSign ε f.val ↔ realNegTest f = ε • f := by
  exact ⟨fun h => Subtype.ext (funext h),fun h x => congrArg (fun y : groupTests => y.val x) h⟩

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (t : ℝˣ)

theorem realTransfer_central (f : groupTests) (z : Torus d) :
    (realTransfer a μ dt t f).val (torusMinusOne d * z) =
      normWeight d (-1) * (realTransfer a μ dt t (realNegTest f)).val z := by
  have ht (g : groupTests) := test_continuous (coords_continuous d) (realTransfer a μ dt t g)
  refine congrFun (eq_of_eqOn_regular ((ht f).comp (continuous_const.mul continuous_id))
    (continuous_const.mul (ht (realNegTest f))) ?_) z
  intro w hw
  have hw' : (torusMinusOne d * w).val.val.im ≠ 0 := by
    rw [torusMinusOne_mul_val, QuadraticAlgebra.im_neg, neg_ne_zero]
    exact hw
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, realTransfer, testTransfer_regular μ dt _ _ f hw',
    testTransfer_regular μ dt _ _ (realNegTest f) hw]
  exact regularTransfer_central μ dt f.val _ _ _ _ (localStatement.2.1 d).1 w

end Real

section Nonarchimedean

attribute [local instance] LocalGalois.localNormedField

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (d : F) [Fact (¬ IsSquare d)]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)

theorem nonarchimedeanTransfer_central (f : SchwartzBruhat (SL(2, F))) (z : Torus d) :
    nonarchimedeanTransfer d μ dt L t f (torusMinusOne d * z) =
      normWeight d (-1) * nonarchimedeanTransfer d μ dt L t (negTest f) z := by
  have ht (g : SchwartzBruhat (SL(2, F))) := (nonarchimedeanTransfer d μ dt L t g).continuous
  refine congrFun (eq_of_eqOn_regular ((ht f).comp (continuous_const.mul continuous_id))
    (continuous_const.mul (ht (negTest f))) ?_) z
  intro w hw
  have hw' : (torusMinusOne d * w).val.val.im ≠ 0 := by
    rw [torusMinusOne_mul_val, QuadraticAlgebra.im_neg, neg_ne_zero]
    exact hw
  obtain ⟨u,hu⟩ := exists_nonNorm (localStatement.1 F d).1
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, nonarchimedeanTransfer_apply μ dt L t hu f hw',
    nonarchimedeanTransfer_apply μ dt L t hu (negTest f) hw]
  exact regularTransfer_central μ dt f _ _ _ _ (localStatement.1 F d).1 w

end Nonarchimedean

end Langlands.Endoscopy.EllipticSL2
