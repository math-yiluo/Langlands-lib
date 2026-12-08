import Langlands.BaseChange.IwahoriSliceTrace
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction
import Langlands.Group.GL.UpperBruhatFiltrationGeometryProof
import Langlands.Representation.AffineGeneric.Decomposition
import Langlands.Representation.Conductor.UnramifiedPrincipalSeries
import Langlands.Representation.Induction.FixedVectorModel

/-!
# Weyl coordinates on Iwahori-fixed principal series

Evaluation at the inverse permutation matrices identifies the actual
Iwahori-fixed functions with scalar functions on the finite Weyl group.
The inverse coordinates are the compact sections of the Borel–Iwahori
double cosets. This is the function model used in Waldspurger V.4.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.Induction
open Langlands.BushnellKutzko.SplitTypeJacquet

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "ιShape" => BlockShape.singletons (m + 1)
local notation "I₀" => J0 F (blkOf ιShape)

/-- Every element is in a Borel–Iwahori double coset represented by a permutation matrix. -/
theorem exists_borel_permutation_iwahori (g : G) :
    ∃ (w : W) (b : B) (i : I₀), g = b.val * permutation (m + 1) F w⁻¹ * i.val := by
  obtain ⟨x, w, β, b, hx, hxinv, hβ, hb, h⟩ :=
    AffineGeneric.exists_iwahori_decomposition g⁻¹
  have horder {a : G} (ha : AffineGeneric.IsIwahoriOrder (a : Matrix _ _ F)) :
      InOrd (blkOf ιShape) (a : Matrix _ _ F) :=
    (IwahoriSliceTrace.inOrd_singletons_iff _).mpr
      ⟨fun i j => (ha i j).1, fun i j hji => (ha i j).2 hji⟩
  let k : I₀ := ⟨x, horder hx, horder hxinv⟩
  let b₁ : B := ⟨b, (mem_upperTriangularSubgroup_iff b).mpr hb⟩
  let b₂ : B := ⟨β, (mem_upperTriangularSubgroup_iff β).mpr hβ⟩
  refine ⟨w, b₁ * b₂⁻¹, k⁻¹, ?_⟩
  change g = b * β⁻¹ * permutation (m + 1) F w⁻¹ * x⁻¹
  rw [← permutation_inv]
  calc
    g = (g⁻¹)⁻¹ := (inv_inv g).symm
    _ = _ := by rw [h]; group

private theorem reduction_permutation (w : W) :
    red F m ⟨permutation (m + 1) F w, AffineGeneric.permutation_mem_integralSubgroup w⟩ =
      permutation (m + 1) 𝓀[F] w :=
  AffineGeneric.reduction_permutation w

/-- The permutation matrices represent distinct Borel–Iwahori double cosets. -/
theorem permutation_doubleCoset_injective :
    Function.Injective (fun w : W => DoubleCoset.mk B I₀ (permutation (m + 1) F w)) := by
  intro v w h
  obtain ⟨b, hb, i, hi, he⟩ := DoubleCoset.eq.mp h
  let p (t : W) : Kint F m :=
    ⟨permutation (m + 1) F t, AffineGeneric.permutation_mem_integralSubgroup t⟩
  let k : Kint F m := ⟨i, J0_le_Kint (blkOf ιShape) hi⟩
  have hbK : b ∈ Kint F m := by
    have hb' : b = (p w).val * k.val⁻¹ * (p v).val⁻¹ := by
      change b = permutation (m + 1) F w * i⁻¹ * (permutation (m + 1) F v)⁻¹
      rw [he]
      group
    rw [hb']
    exact mul_mem (mul_mem (p w).property (inv_mem k.property)) (inv_mem (p v).property)
  let a : Kint F m := ⟨b, hbK⟩
  have ha : red F m a ∈ upperTriangularSubgroup (m + 1) 𝓀[F] := by
    rw [mem_upperTriangularSubgroup_iff] at hb ⊢
    intro r s hrs
    apply (red_apply_eq_zero_iff a r s).mpr
    change valuation F (b r s) < 1
    simp [hb r s hrs]
  have hk : red F m k ∈ upperTriangularSubgroup (m + 1) 𝓀[F] :=
    (BlockShape.singletons_mem_parabolic_iff _ _).mp ((red_mem_parabolic_iff k).mpr hi)
  have hred : red F m (p w) = red F m a * red F m (p v) * red F m k := by
    rw [← map_mul, ← map_mul]
    exact congrArg (red F m) (Subtype.ext he)
  rw [reduction_permutation, reduction_permutation] at hred
  exact upperBruhatCell_index_eq ⟨_, ha, _, hk, hred⟩
    ⟨1, one_mem _, 1, one_mem _, by simp⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "I" => rotationParahoric hπ ιShape

/-- Evaluation at inverse Weyl representatives in the Iwahori-fixed space. -/
def evaluate (χ : B →* ℂˣ) :
    fixedVectors (smoothInduced B (characterRepresentation χ)) (I).toSubgroup →ₗ[ℂ] (W → ℂ) where
  toFun f w := eval B (characterRepresentation χ) f.val (permutation (m + 1) F w⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_bijective (χ : B →* ℂˣ) (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) :
    Function.Bijective (evaluate hπ χ) := by
  classical
  let σ := characterRepresentation χ
  let p (w : W) := permutation (m + 1) F w⁻¹
  constructor
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨w, q, i, rfl⟩ := exists_borel_permutation_iwahori g
    change eval B σ a.val (q.val * p w * i.val) = eval B σ b.val (q.val * p w * i.val)
    rw [eval_mul_of_mem_fixedVectors B σ (I).toSubgroup a.property i,
      eval_mul_of_mem_fixedVectors B σ (I).toSubgroup b.property i,
      eval_covariant, eval_covariant]
    exact congrArg (σ q) (congrFun hab w)
  · intro f
    have hfix (w : W) (x : ℂ) : x ∈ fixedVectors σ (conjOpenSubgroup B I (p w)).toSubgroup := by
      intro k
      have hk : (p w)⁻¹ * k.val.val * p w ∈ I₀ := mem_conjOpenSubgroup.mp k.property
      have hw : p w ∈ Kint F m := AffineGeneric.permutation_mem_integralSubgroup w⁻¹
      have hK : k.val.val ∈ Kint F m := by
        have he : k.val.val = p w * ((p w)⁻¹ * k.val.val * p w) * (p w)⁻¹ := by group
        rw [he]
        exact mul_mem (mul_mem hw (J0_le_Kint (blkOf ιShape) hk)) (inv_mem hw)
      change (χ k.val : ℂ) * x = x
      rw [hχ k.val hK, Units.val_one, one_mul]
    let e (w : W) := fixedDoubleCosetSection B σ I (isCompact_rotationParahoric hπ ιShape)
      (p w) ⟨f w, hfix w (f w)⟩
    refine ⟨∑ w, e w, ?_⟩
    funext w
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
    · exact fixedDoubleCosetSection_eval_self B σ I (isCompact_rotationParahoric hπ ιShape)
        (p w) ⟨f w, hfix w (f w)⟩
    · intro t _ htw
      apply fixedDoubleCosetSection_eval_of_ne B σ I (isCompact_rotationParahoric hπ ιShape)
        (p t) ⟨f t, hfix t (f t)⟩
      intro he
      exact htw (inv_injective (permutation_doubleCoset_injective he.symm))
    · intro hw
      exact (hw (Finset.mem_univ _)).elim

/-- The fixed-vector coordinates, with arbitrary values on the Weyl group. -/
def evaluateEquiv (χ : B →* ℂˣ) (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) :
    fixedVectors (smoothInduced B (characterRepresentation χ)) (I).toSubgroup ≃ₗ[ℂ] (W → ℂ) :=
  LinearEquiv.ofBijective (evaluate hπ χ) (evaluate_bijective hπ χ hχ)

open Langlands.Conductor.UnramifiedPrincipalSeries in
/-- Evaluation for the normalized unramified principal series. -/
def normalizedEvaluateEquiv {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ) :
    fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup ≃ₗ[ℂ] (W → ℂ) :=
  evaluateEquiv hπ (normalizedCharacter hϖ m hq z)
    (fun b hb => normalizedCharacter_eq_one_of_integral hϖ m hq z b hb)

end Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIwahoriCoordinates

/-- Inverse Weyl evaluation is bijective on the Iwahori-fixed principal series. -/
def CyclicPrincipalSeriesIwahoriCoordinatesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    (χ : upperTriangularSubgroup (m + 1) F →* ℂˣ),
    (∀ b : upperTriangularSubgroup (m + 1) F, b.val ∈ Kint F m → χ b = 1) →
      Function.Bijective (evaluate hπ χ)

theorem cyclicPrincipalSeriesIwahoriCoordinates : CyclicPrincipalSeriesIwahoriCoordinatesStatement :=
  fun _ _ _ _ _ _ _ hπ χ hχ => evaluate_bijective hπ χ hχ

end Langlands.BaseChange
