import Langlands.Global.AdelicRelativeSpectralCorootChart
import Langlands.Global.AdelicRelativeSplitIntegral
import Langlands.Global.AdelicMellinWeightedHeightInversion
import Langlands.Global.AdelicCharacteristicShellCoordinates
import Langlands.Global.AdelicLeviPairingExpansion

/-! # The Fourier–Laplace transform on the relative split group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate ComplexInnerProductSpace NNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus ParabolicIwasawaMeasure Langlands.Analysis

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {n : ℕ}

local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "B" => relativePositiveSubgroup (l ≫ p) (fam.a J)
local notation "C" => fam.relativeSimpleRoots J
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "relP" => fam.relativeParabolicSplitPoint J

/-- The spectral chart reads off coordinates by pairing with the ordered relative coroots. -/
def IsCorootCoordinateMap (r : Fin n ≃ C)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) : Prop :=
  ∀ u j, realParameterPairing F P (e u) (fam.relativeCoroot J (r j)) = u j

/-- Coroot coordinates on the relative split group are dual to the
relative spectral coordinates. The split integral of a height profile
against a conjugated parameter character is its Fourier–Laplace
transform at the negative conjugate coordinates, with the scalar of the
chosen split Haar measure. -/
theorem exists_relativeSplitHeightTransform_coroot (r : Fin n ≃ C) :
    ∃ (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (x : B ≃ₜ V),
      (∀ u, e u ∈ relativeParameterSpace (F := F) p) ∧
      (∀ b u, realParameterPairing F P (e u) (characterLog F P (relP b)) =
        inner ℝ (WithLp.toLp 2 u : V) (x b)) ∧
      fam.IsCorootCoordinateMap J r e ∧
      ∀ da : Measure B, da.IsHaarMeasure → ∃ c > (0 : ℝ≥0),
        ∀ (f : V → ℂ) (lam : ComplexCharacterParameter F P),
          (∫ b, f (x b) * conj (parameterPower F P lam (relP b)) ∂da) =
            (c : ℂ) * compactHeightLaplace f
              (fun j => -conj (complexParameterPairing F P lam (fam.relativeCoroot J (r j)))) := by
  obtain ⟨e₀, he₀⟩ := relativeSpectralCorootChart fam J
  obtain ⟨b₀, hb₀, hHaar⟩ := fam.relativeCorootHaar J
  let E : (Fin n → ℝ) ≃ₗ[ℝ] (C → ℝ) := LinearEquiv.piCongrLeft ℝ (fun _ : C => ℝ) r
  let e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P :=
    (relativeParameterSpace (F := F) p).subtype.comp (e₀.toLinearMap.comp E.toLinearMap)
  let D : B ≃ₜ (C → ℝ) :=
    { toEquiv := b₀.toEquiv.trans Multiplicative.toAdd
      continuous_toFun := b₀.continuous
      continuous_invFun := b₀.symm.continuous }
  let L : (C → ℝ) ≃ₜ (Fin n → ℝ) := E.symm.toContinuousLinearEquiv.toHomeomorph
  let lp := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm
  let x := (D.trans L).trans lp
  have hcoord (b : B) (j : Fin n) : x b j = D b (r j) := rfl
  have hlog (b : B) : characterLog F P (relP b) = ∑ α, D b α • fam.relativeCoroot J α :=
    (hb₀ b).2
  have hcov (b : B) (u : Fin n → ℝ) :
      realParameterPairing F P (e u) (characterLog F P (relP b)) =
        inner ℝ (WithLp.toLp 2 u : V) (x b) := by
    rw [hlog, map_sum]
    calc
      _ = ∑ α : C, D b α * E u α := by
        apply Finset.sum_congr rfl
        intro α _
        rw [map_smul, smul_eq_mul]
        exact congrArg (D b α * ·) (he₀ (E u) α)
      _ = ∑ j : Fin n, D b (r j) * u j := by
        rw [← Equiv.sum_comp r (fun α => D b α * E u α)]
        simp [E, LinearEquiv.piCongrLeft]
      _ = _ := by
        simp [PiLp.inner_apply, RCLike.inner_apply, hcoord, mul_comm]
  refine ⟨e, x, fun u => (e₀ (E u)).property, hcov, ?_, fun da hda => ?_⟩
  · intro u j
    exact (he₀ (E u) (r j)).trans (by simp [E, LinearEquiv.piCongrLeft])
  obtain ⟨c, hc, hD⟩ := hHaar da hda
  have hL : MeasurePreserving L volume volume := by
    let m := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) r.symm
    have heq : (L : (C → ℝ) → Fin n → ℝ) = m := by
      funext f j
      change f (r j) = Equiv.piCongrLeft (fun _ : Fin n => ℝ) r.symm f j
      rw [Equiv.piCongrLeft_apply_eq_cast]
      simp
    rw [heq]
    exact volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) r.symm
  have hlp : MeasurePreserving lp volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hLp : MeasurePreserving (lp ∘ L) (c • volume) (c • volume) := by
    have h := hlp.comp hL
    exact ⟨h.measurable, by rw [Measure.map_smul c h.measurable.aemeasurable, h.map_eq]⟩
  have hx : MeasurePreserving x da (c • volume) := hLp.comp hD
  refine ⟨c, hc, fun f lam => ?_⟩
  let w (j : Fin n) := complexParameterPairing F P lam (fam.relativeCoroot J (r j))
  let q (y : V) := Complex.exp (-(∑ j, -conj (w j) * (y j : ℂ))) * f y
  have hp (b : B) : complexParameterPairing F P lam (characterLog F P (relP b)) =
      ∑ j, w j * (x b j : ℂ) := by
    rw [hlog, map_sum, ← Equiv.sum_comp r]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hcoord, Complex.real_smul, mul_comm]
  have hq (b : B) : q (x b) = f (x b) * conj (parameterPower F P lam (relP b)) := by
    unfold q parameterPower
    rw [hp, ← Complex.exp_conj, mul_comm (f (x b))]
    congr 2
    simp only [map_sum, map_mul, Complex.conj_ofReal, neg_mul, Finset.sum_neg_distrib, neg_neg]
  calc
    _ = ∫ b, q (x b) ∂da := integral_congr_ae (Filter.Eventually.of_forall fun b => (hq b).symm)
    _ = ∫ y, q y ∂(c • volume) := hx.integral_comp x.toMeasurableEquiv.measurableEmbedding q
    _ = _ := by
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      rfl

/-- The split transform with the chart specified only by duality. -/
theorem exists_relativeSplitHeightTransform (r : Fin n ≃ C) :
    ∃ (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (x : B ≃ₜ V),
      (∀ u, e u ∈ relativeParameterSpace (F := F) p) ∧
      (∀ b u, realParameterPairing F P (e u) (characterLog F P (relP b)) =
        inner ℝ (WithLp.toLp 2 u : V) (x b)) ∧
      ∀ da : Measure B, da.IsHaarMeasure → ∃ c > (0 : ℝ≥0),
        ∀ (f : V → ℂ) (lam : ComplexCharacterParameter F P),
          (∫ b, f (x b) * conj (parameterPower F P lam (relP b)) ∂da) =
            (c : ℂ) * compactHeightLaplace f
              (fun j => -conj (complexParameterPairing F P lam (fam.relativeCoroot J (r j)))) := by
  obtain ⟨e, x, hrel, hdual, _, h⟩ := fam.exists_relativeSplitHeightTransform_coroot J r
  exact ⟨e, x, hrel, hdual, h⟩

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- At a norm-one Levi point and a compact point, the height coordinates of
an Iwasawa slice are the dual coordinates of its relative split point. -/
theorem mellinHeightCoordinates_relativeSplitSlice {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact p K) (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (x : B → V) (hx : ∀ b u, realParameterPairing F P (e u) (characterLog F P (relP b)) =
      inner ℝ (WithLp.toLp 2 u : V) (x b))
    (m : normOneSubgroup F M) (b : B) (k : K) :
    hK.mellinHeightCoordinates e (map F M G (l ≫ p) m.val *
      (fam.relativeSplitPoint J b * k.val)) = x b := by
  have hsplit : map F P G p (relP b) = fam.relativeSplitPoint J b := by
    unfold relativeParabolicSplitPoint relativeSplitPoint
    rw [map_comp_apply_of_hom]
  have hheight : hK.height (map F M G (l ≫ p) m.val *
      (fam.relativeSplitPoint J b * k.val)) = characterLog F P (relP b) := by
    rw [map_comp_apply_of_hom, hK.height_map_mul,
      InducedInnerProductIntegrable.characterLog_map_of_mem_normOne l m.property, zero_add,
      hK.height_eq k.property (by rw [hsplit])]
  ext j
  change realParameterPairing F P (e (Pi.single j 1)) _ = x b j
  rw [hheight, hx, PiLp.toLp_single, EuclideanSpace.inner_single_left]
  simp

end Langlands.Global.StandardParabolicFamily
