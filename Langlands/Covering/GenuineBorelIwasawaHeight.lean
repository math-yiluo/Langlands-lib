import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Global.AdelicGLIwasawaWeights
import Langlands.Group.GL.SingletonBlocks

/-! # Continuity and rational invariance of the covered Borel height -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open NumberField Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight
open scoped NNReal

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The value of the complex Borel height character on the Iwasawa diagonal norms. -/
def borelIwasawaHeightCharacter (ν : Fin r → ℂ) (g : AdelicGL K r) : ℂ :=
  Complex.exp (∑ i, (Real.log (((iwasawaNorm K r i g : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) * ν i)

theorem IsBorelIwasawaDiagonal.iwasawaNorm_eq {g : AdelicGL K r} {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal g t) (i : Fin r) :
    iwasawaNorm K r i g = IdeleAbsoluteValue.full K (t i) := by
  obtain ⟨β, κ, ⟨rfl, hβ, hκ⟩, h⟩ := ht
  have he := iwasawaNorm_borel_mul_compact K r i ⟨β, hβ⟩ ⟨κ, hκ⟩
  change iwasawaNorm K r i (β * κ) =
    IdeleAbsoluteValue.full K (upperTriangularDiagonal K r ⟨β, hβ⟩ i) at he
  rw [he, show upperTriangularDiagonal K r ⟨β, hβ⟩ i = t i from Units.ext (h i)]

/-- The height computed from the norm coordinates agrees with every Iwasawa diagonal. -/
theorem borelIwasawaHeightCharacter_eq_borelHeightCharacter
    (ν : Fin r → ℂ) {g : AdelicGL K r} {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal g t) :
    borelIwasawaHeightCharacter ν g = borelHeightCharacter ν t := by
  rw [borelIwasawaHeightCharacter, borelHeightCharacter_eq_exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ht.iwasawaNorm_eq, Complex.ofReal_log (IdeleAbsoluteValue.full_pos K (t i)).le]

theorem continuous_borelIwasawaHeightCharacter :
    Continuous (fun z : (Fin r → ℂ) × AdelicGL K r => borelIwasawaHeightCharacter z.1 z.2) := by
  apply Complex.continuous_exp.comp
  apply continuous_finsetSum
  intro i _
  have hnorm : Continuous (fun g : AdelicGL K r =>
      (((iwasawaNorm K r i g : ℝ≥0ˣ) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_iwasawaNorm K r i))
  have hlog := hnorm.log fun g => NNReal.coe_ne_zero.mpr (iwasawaNorm K r i g).ne_zero
  exact ((Complex.continuous_ofReal.comp hlog).comp continuous_snd).mul
    ((continuous_apply i).comp continuous_fst)

/-- The product formula makes the complex height left invariant under the rational Borel. -/
theorem borelIwasawaHeightCharacter_rational_mul (ν : Fin r → ℂ) (g : AdelicGL K r)
    {γ : RationalGL K r} (hγ : γ ∈ (BlockShape.singletons r).parabolic K) :
    borelIwasawaHeightCharacter ν (AdelicGL.rational K r γ * g) =
      borelIwasawaHeightCharacter ν g := by
  have hup := (BlockShape.singletons_mem_parabolic_iff K γ).mp hγ
  have hb : AdelicGL.rational K r γ ∈ upperTriangularSubgroup r (Adeles K) := by
    intro i j hij
    rw [AdelicGL.rational_apply, hup hij, map_zero]
  let b : upperTriangularSubgroup r (Adeles K) := ⟨AdelicGL.rational K r γ, hb⟩
  have hd (i : Fin r) :
      upperTriangularDiagonal K r b i = diagonalUnits K (diagonalUnit γ hup i) := by
    apply Units.ext
    exact AdelicGL.rational_apply K r γ i i
  have hnorm (i : Fin r) : iwasawaNorm K r i (AdelicGL.rational K r γ * g) =
      iwasawaNorm K r i g := by
    change iwasawaNorm K r i ((b : AdelicGL K r) * g) = _
    rw [iwasawaNorm_mul_left]
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b i) *
      iwasawaNorm K r i g = _
    rw [hd, IdeleAbsoluteValue.full_diagonalUnits, one_mul]
  simp only [borelIwasawaHeightCharacter, hnorm]

variable {E : Type v} [Group E]

theorem flatBorelFamily_eq_borelIwasawaHeightCharacter
    (p : E →* AdelicGL K r) (f : E → ℂ) (ν : Fin r → ℂ) (g : E) :
    flatBorelFamily p f ν g = borelIwasawaHeightCharacter ν (p g) * f g := by
  unfold flatBorelFamily
  rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν
    (exists_isBorelIwasawaDiagonal (p g)).choose_spec]

/-- Through a continuous section, the flat deformation is continuous jointly in the parameter
and evaluation point. -/
theorem continuous_flatBorelFamily [TopologicalSpace E]
    {p : E →* AdelicGL K r} (hp : Continuous p) {f : E → ℂ} (hf : Continuous f) :
    Continuous (fun z : (Fin r → ℂ) × E => flatBorelFamily p f z.1 z.2) := by
  simp_rw [flatBorelFamily_eq_borelIwasawaHeightCharacter]
  exact (continuous_borelIwasawaHeightCharacter.comp
    (continuous_fst.prodMk (hp.comp continuous_snd))).mul (hf.comp continuous_snd)

/-- Flat deformation preserves invariance under the lifted rational Borel. -/
theorem flatBorelFamily_rational_borel_mul
    {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
    (hs : ∀ γ, p (s γ) = AdelicGL.rational K r γ)
    {f : E → ℂ} (hf : ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ g, f (s γ * g) = f g)
    (ν : Fin r → ℂ) {γ : RationalGL K r} (hγ : γ ∈ (BlockShape.singletons r).parabolic K)
    (g : E) : flatBorelFamily p f ν (s γ * g) = flatBorelFamily p f ν g := by
  simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, hs,
    borelIwasawaHeightCharacter_rational_mul ν (p g) hγ, hf γ hγ g]

end Langlands.Covering.GenuineAutomorphic
