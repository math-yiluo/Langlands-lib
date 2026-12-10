import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningMajorant
import Langlands.Global.AdelicGLBorelBandCover

/-! The spherical intertwining integral on the adelic linear group. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open _root_.MeasureTheory NumberField
open scoped Classical NNReal

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

local notation "G" => AdelicGL K r
local notation "U" => UnipotentLiftFamily.identity K r
local notation "W" => kpEisensteinSphericalWeight (K := K) (r := r)

private abbrev ideleNorm (t : Ideles K) : ℝ := ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ)

private theorem sphericalWeight_diagonal_mul (l : Fin r → ℝ) (t : Fin r → Ideles K) (g : G) :
    W l ((GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) * g) =
      ((∏ i, ideleNorm (t i) ^ (l i + borelRho r i) : ℝ) : ℂ) * W l g := by
  have h := congrArg Complex.ofReal
    (iwasawaWeight_mul_left K r (fun i => l i + borelRho r i) (borelDiagonal K r t) g)
  have hnorm (i : Fin r) :
      upperTriangularNorm K r i (borelDiagonal K r t) = IdeleAbsoluteValue.full K (t i) := by
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K r (borelDiagonal K r t) i) = _
    rw [upperTriangularDiagonal_borelDiagonal]
  change W l ((borelDiagonal K r t).val * g) = _
  simpa only [kpEisensteinSphericalWeight, hnorm, ideleNorm, Complex.ofReal_mul] using h

private theorem sphericalWeight_unipotent_mul (l : Fin r → ℝ)
    (x : upperUnipotent r (Adeles K)) (g : G) :
    W l (x.val * g) = W l g := by
  let b : upperTriangularSubgroup r (Adeles K) := ⟨x.val, x.2.1⟩
  have hnorm (i : Fin r) : upperTriangularNorm K r i b = 1 := by
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b i) = 1
    rw [show upperTriangularDiagonal K r b i = 1 from Units.ext (x.2.2 i), map_one]
  change ((iwasawaWeight K r _ (b.val * g) : ℝ) : ℂ) = _
  rw [iwasawaWeight_mul_left]
  simp only [hnorm, Units.val_one, NNReal.coe_one, Real.one_rpow, Finset.prod_const_one, one_mul,
    kpEisensteinSphericalWeight]

/-- The spherical intertwining integral has the spherical weight with Weyl-permuted exponent,
multiplied by its value at the identity. -/
def KPAdelicSphericalIntertwiningStatement : Prop :=
  ∀ (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
    ∀ (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) (g : G),
      borelIntertwiningIntegral U μ w (W l) g =
        borelIntertwiningIntegral U μ w (W l) 1 * W (fun i => l (w⁻¹ i)) g

set_option maxHeartbeats 1000000 in
theorem borelIntertwiningIntegral_kpEisensteinSphericalWeight :
    KPAdelicSphericalIntertwiningStatement (K := K) (r := r) := by
  intro μ hμ w l g
  have := hμ.1
  let p := MonoidHom.id G
  let L := (upperUnipotent r (Adeles K)).subtype
  have hcent : p.ker ≤ Subgroup.center G := by
    change (MonoidHom.id G).ker ≤ _
    rw [MonoidHom.ker_id]
    exact bot_le
  have hpow : ∀ z ∈ p.ker, z ^ 1 = 1 := by simp [p, MonoidHom.ker_id]
  have hL : IsCompatibleBorelLift U L := fun _ _ => rfl
  let I := borelIntertwiningIntegral U μ w (W l)
  let l' (i : Fin r) := l (w⁻¹ i)
  obtain ⟨β, κ, hg, hβ, hκ⟩ := exists_isStandardIwasawaFactorization K r g
  let b : upperTriangularSubgroup r (Adeles K) := ⟨β, hβ⟩
  let t := upperTriangularDiagonal K r b
  let d := borelDiagonal K r t
  let d' := borelDiagonal K r t⁻¹
  have hd' : d'.val = d.val⁻¹ := map_inv (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)) t
  let x : upperUnipotent r (Adeles K) := ⟨(b * d').val, (b * d').property, fun i => by
    change ((upperTriangularDiagonal K r (b * d') i : Ideles K) : Adeles K) = 1
    rw [upperTriangularDiagonal_mul, show d' = borelDiagonal K r t⁻¹ from rfl,
      upperTriangularDiagonal_borelDiagonal]
    change ((t i * (t i)⁻¹ : Ideles K) : Adeles K) = 1
    simp⟩
  have hx : x.val * d.val = β := by
    change b.val * d'.val * d.val = b.val
    rw [hd', mul_assoc, inv_mul_cancel, mul_one]
  have hright (z : G) : I (z * κ) = I z := by
    have hW : (fun y : G => W l (y * κ)) = W l := by
      funext y
      simp only [kpEisensteinSphericalWeight, iwasawaWeight,
        iwasawaNorm_mul_right (g := y) (k := ⟨κ, hκ⟩)]
    change borelIntertwiningIntegral U μ w (W l) (z * κ) =
      borelIntertwiningIntegral U μ w (W l) z
    rw [← borelIntertwiningIntegral_comp_right U μ w (W l) z κ, hW]
  have hunip (z : G) : I (x.val * z) = I z :=
    borelIntertwiningIntegral_lift_mul U Nat.one_pos hcent hpow L hL μ w (W l)
      (sphericalWeight_unipotent_mul l) x z
  let a (i : Fin r) := ideleNorm (t i)
  have ha (i : Fin r) : 0 < a i := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero)
  have hcoeff :
      (∏ i, a (w i) ^ (l i + borelRho r i)) *
        (∏ ij : UnitriangularPatternEntry (weylMinusPattern w⁻¹), a ij.val.val.1 / a ij.val.val.2) =
        ∏ i, a i ^ (l' i + borelRho r i) := by
    simp_rw [Real.rpow_add (ha _), Finset.prod_mul_distrib]
    rw [mul_assoc, prod_rpow_borelRho_comp_perm_mul w a ha]
    congr 1
    exact Fintype.prod_equiv w _ _ fun i => by simp [l']
  have hconj (z : G) :
      W l (((AdelicGL.rational K r) (GroupScheme.GeneralLinear.permGL K w))⁻¹ * d.val *
          (AdelicGL.rational K r) (GroupScheme.GeneralLinear.permGL K w) * z) =
        ((∏ i, a (w i) ^ (l i + borelRho r i) : ℝ) : ℂ) * W l z := by
    have hperm : AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w) =
        GroupScheme.GeneralLinear.permGL (Adeles K) w := by
      simp only [permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation]
    rw [hperm]
    change W l (((GroupScheme.GeneralLinear.permGL (Adeles K) w)⁻¹ *
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t *
      GroupScheme.GeneralLinear.permGL (Adeles K) w) * z) = _
    rw [permGL_inv_mul_diagonalMatrixUnits_mul]
    exact sphericalWeight_diagonal_mul l (t ∘ w) z
  have hdiag : I d.val =
      ((∏ i, a i ^ (l' i + borelRho r i) : ℝ) : ℂ) * I 1 := by
    have h := borelIntertwiningIntegral_diagonal_mul U Nat.one_pos hcent hpow L hL μ w
      (W l) t d.val (rfl : p d.val = _) _ hconj 1
    rw [mul_one] at h
    change I d.val = _ at h
    rw [← Complex.ofReal_mul, hcoeff] at h
    exact h
  change I g = I 1 * W l' g
  rw [hg, hright]
  nth_rw 1 [← hx]
  rw [hunip, hdiag]
  change _ = I 1 * ((iwasawaWeight K r _ (b.val * κ) : ℝ) : ℂ)
  rw [iwasawaWeight_borel_mul_compact (k := ⟨κ, hκ⟩)]
  have hnorm (i : Fin r) : ((upperTriangularNorm K r i b : ℝ≥0) : ℝ) = a i := rfl
  simp_rw [hnorm]
  exact mul_comm _ _

end Langlands.KazhdanPatterson
