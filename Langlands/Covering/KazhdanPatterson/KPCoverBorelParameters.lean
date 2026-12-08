import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Global.GeneralLinearStandardFamilyBlockCharacters

/-! # The Borel parameter and Eisenstein sum for the Kazhdan–Patterson cover

The singleton-block standard parabolic identifies the diagonal twist of a Borel section with
the character-parameter twist in the general covering construction.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme NumberField
open Langlands.Global.AdelicBlockEisensteinGeometry
open Langlands.Global.AdelicBlockDeterminantCharacter
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.Covering.GenuineAutomorphic
open scoped CategoryTheory.MonObj TensorProduct NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "B" => BlockShape.singletons r
local notation "G" => kpLinearScheme K r

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- The index of the upper triangular Borel in the standard family of `GL_r`. -/
abbrev kpBorelIndex : StandardIndex K G (family K r).i (family K r).ν :=
  blockIndex K r B

local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "borelHom" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "compactIwasawa" => isIwasawaCompact_p_blockIndex K r B

/-- The character parameter with exponents `ν i` at the individual diagonal characters. -/
def kpBorelParameter : (Fin r → ℂ) →ₗ[ℂ] ComplexCharacterParameter K P where
  toFun ν := ∑ i, ν i ⊗ₜ[ℤ] blockCharacter K B i
  map_add' ν ν' := by
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c ν := by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, TensorProduct.smul_tmul']

private theorem blockDeterminantNorm_of_diagonal
    (b : AdelicBlockParabolic.Full K B) {t : Fin r → Ideles K}
    (ht : ∀ i, (b.val : Matrix (Fin r) (Fin r) (Adeles K)) i i = (t i : Adeles K))
    (i : Fin r) :
    blockDeterminantNorm K B i (BlockShape.leviProjection B (Adeles K) b) =
      IdeleAbsoluteValue.full K (t i) := by
  change IdeleAbsoluteValue.full K
      (Matrix.GeneralLinearGroup.det (BlockShape.leviProjection B (Adeles K) b i)) = _
  congr 1
  apply Units.ext
  change Matrix.det ((BlockShape.leviProjection B (Adeles K) b i).val) = (t i : Adeles K)
  rw [Matrix.det_fin_one, BlockShape.leviProjection_apply,
    show BlockShape.index B i (0 : Fin (BlockShape.size B i)) = i from
      BlockShape.singletons_index i 0]
  exact ht i

/-- The character-parameter height at the standard Borel is the product of the Iwasawa diagonal
norms raised to the given complex exponents. -/
theorem heightPower_kpBorelParameter (ν : Fin r → ℂ) (g : AdelicGroupPoints K G)
    {t : Fin r → Ideles K} (ht : IsBorelIwasawaDiagonal
      (GeneralLinearGroupPoints.adelicEquiv K r g) t) :
    IsIwasawaCompact.heightPower compactIwasawa (kpBorelParameter K r ν) g =
      borelHeightCharacter ν t := by
  obtain ⟨β, κ, ⟨hfac, hβ, hκ⟩, hdiag⟩ := ht
  let b : AdelicBlockParabolic.Full K B :=
    ⟨β, (BlockShape.singletons_mem_parabolic_iff (Adeles K) β).mpr hβ⟩
  have h (i : Fin r) :=
    height_blockCharacter compactIwasawa g b hκ hfac.symm i
  change Complex.exp (complexParameterPairing K P
    (∑ i, ν i ⊗ₜ[ℤ] blockCharacter K B i) (IsIwasawaCompact.height compactIwasawa g)) = _
  rw [borelHeightCharacter_eq_exp_sum]
  congr 1
  simp only [map_sum, LinearMap.sum_apply, complexParameterPairing_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i, blockDeterminantNorm_of_diagonal K r b hdiag i,
    Complex.ofReal_log (IdeleAbsoluteValue.full_pos K (t i)).le, mul_comm]

variable {K r} {E : Type v} [Group E]

/-- The twist entering the covering Eisenstein construction is the flat Borel family for the
matrix projection. -/
theorem parameterTwist_kpBorelParameter
    (π : E →* AdelicGroupPoints K G) (f : E → ℂ) (ν : Fin r → ℂ) :
    Covering.CentralCover.parameterTwist compactIwasawa π f (kpBorelParameter K r ν) =
      flatBorelFamily ((GeneralLinearGroupPoints.adelicEquiv K r).toMonoidHom.comp π) f ν := by
  funext e
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (GeneralLinearGroupPoints.adelicEquiv K r (π e))
  rw [Covering.CentralCover.parameterTwist, heightPower_kpBorelParameter K r ν (π e) ht,
    (isFlatBorelFamily_flatBorelFamily _ f) ν e t ht, mul_comm]

/-- The covering Eisenstein sum at the Borel agrees with the matrix Borel sum of the twisted
section. The rational lift must project to the diagonal embedding of rational matrices, and
the original section must be invariant under the lifted rational Borel. -/
theorem eisensteinSeries_kpBorelParameter
    (π : E →* AdelicGroupPoints K G) (σ : RationalGL K r →* E)
    (hσ : ∀ a, GeneralLinearGroupPoints.adelicEquiv K r (π (σ a)) = AdelicGL.rational K r a)
    (f : E → ℂ) (hf : ∀ a ∈ BlockShape.parabolic B K, ∀ e, f (σ a * e) = f e)
    (ν : Fin r → ℂ) (e : E) :
    Covering.CentralCover.eisensteinSeries compactIwasawa π
        (σ.comp (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r).toMonoidHom) f
        (kpBorelParameter K r ν) e =
      genuineEisensteinSeries σ B
        (flatBorelFamily ((GeneralLinearGroupPoints.adelicEquiv K r).toMonoidHom.comp π) f ν) e := by
  let p := (GeneralLinearGroupPoints.adelicEquiv K r).toMonoidHom.comp π
  let F := flatBorelFamily p f ν
  have hF (a : RationalGL K r) (ha : a ∈ BlockShape.parabolic B K) (x : E) :
      F (σ a * x) = F x := by
    change flatBorelFamily p f ν (σ a * x) = flatBorelFamily p f ν x
    have hpa : p (σ a) = AdelicGL.rational K r a := hσ a
    simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, hpa,
      borelIwasawaHeightCharacter_rational_mul ν (p x) ha, hf a ha]
  let eqv := parabolicCosetsEquiv (F := K) (n := r) B
  change (∑' c : ParabolicRationalCosets K borelHom,
    Covering.CentralCover.parameterTwist compactIwasawa π f (kpBorelParameter K r ν)
      (σ (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r (Quotient.out c)) * e)) =
    ∑' c : RationalParabolicCosets K B, F (σ (Quotient.out c) * e)
  rw [← eqv.tsum_eq]
  apply tsum_congr
  intro c
  have heq : eqv c = Quotient.mk _ (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r
      (Quotient.out c)) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [parameterTwist_kpBorelParameter, heq, genuineEisensteinSeries_term_eq hF]

end Langlands.KazhdanPatterson
