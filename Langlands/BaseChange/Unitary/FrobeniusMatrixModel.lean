import Langlands.BaseChange.Unitary.FrobeniusGroupModel
import Langlands.BaseChange.Unitary.FrobeniusMatrixFactors
import Langlands.LinearAlgebra.MatrixConjugacyDescent

/-!
# Frobenius models of quadratic and exchanged matrix factors
-/

set_option autoImplicit false

open Matrix Topology ValuativeRel
open Langlands.UnitaryDiscriminant
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

noncomputable section

variable {n : ℕ}

private theorem generalLinear_conjugacy_descends {B L : Type*} [Field B] [Infinite B] [Field L]
    (f : B →+* L) {a b : GL (Fin n) B} (c : GL (Fin n) L)
    (hc : MulAut.conj c (GeneralLinearGroup.map f a) = GeneralLinearGroup.map f b) :
    ∃ h : GL (Fin n) B, MulAut.conj h a = b := by
  have hcomm : GeneralLinearGroup.map f b * c = c * GeneralLinearGroup.map f a :=
    (mul_inv_eq_iff_eq_mul.mp hc).symm
  obtain ⟨h, hh⟩ := Langlands.LinearAlgebra.exists_units_intertwiner_of_map
    f c (congrArg Units.val hcomm)
  exact ⟨h, mul_inv_eq_iff_eq_mul.mpr (Units.ext hh).symm⟩

private theorem generalLinear_commute_of_commute_regular {B L : Type*}
    [Field B] [Field L] (f : B →+* L) {a : GL (Fin n) B}
    (ha : a.val.charpoly.Separable) {x y : GL (Fin n) L}
    (hx : Commute x (GeneralLinearGroup.map f a)) (hy : Commute y (GeneralLinearGroup.map f a)) :
    Commute x y := by
  have ha' : (a.val.map f).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    exact ha.map
  have hy' : Commute y.val (a.val.map f) := congrArg Units.val hy.eq
  obtain ⟨b, hb⟩ := exists_eq_sum_pow_of_commute (a.val.map f) ha' x.val
    (congrArg Units.val hx.eq)
  apply Units.ext
  change Commute x.val y.val
  rw [hb]
  exact Commute.sum_left _ _ _ fun i _ => (hy'.symm.pow_left (i : ℕ)).smul_left (b i)

namespace FrobeniusFieldEmbedding

section Hermitian

variable {F B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B] [TopologicalSpace B] [CharZero B]
  {c : B ≃+* B} (e : FrobeniusFieldEmbedding F B 2 c)

/-- The completed Frobenius model at a quadratic factor. -/
def hermitianModel (J : GL (Fin n) (𝒪[B]))
    (hJ : (generalLinearCoeffAut c (GeneralLinearGroup.map (𝒪[B]).subtype J)).val.transpose =
      (GeneralLinearGroup.map (𝒪[B]).subtype J).val) : FrobeniusGroupModel (GL (Fin n) B) := by
  letI := e.isDomain
  letI := e.isDVR
  letI := frobeniusCompletionTopology F
  let JI := GeneralLinearGroup.map e.integerMap J
  have hJI : (generalLinearArithmeticFrobenius F n JI).val.transpose = JI.val := by
    apply Matrix.ext
    intro i j
    exact e.arithmeticFrobenius_integerMap
      (congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hJ)
  have hLang := (langSurjective_hermitianTwist F n JI hJI).2
  exact
    { Ambient := CompletedGL F n
      Integral := GL (Fin n) (Integers F)
      ambientTopologicalGroup := completedGL_isTopologicalGroup F
      ambientT2 := completedGL_t2Space F
      σ := completedHermitianTwist F JI
      σI := hermitianTwist F n JI
      integralMap := completedGLIntegralMap F n
      embed := GeneralLinearGroup.map e.fieldMap
      twist := MulAut.conj (GeneralLinearGroup.map (𝒪[B]).subtype J) * inverseTransposeAut *
        generalLinearCoeffAut c
      level := integralMatrices B n
      regular := fun g => g.val.charpoly.Separable
      continuous_σ := continuous_completedHermitianTwist F JI
      isEmbedding_embed := e.isEmbedding_completedGLMap
      σ_integralMap := completedHermitianTwist_integralMap F JI
      σ_embed := e.completedHermitianTwist_fieldMap J
      lang := by simpa only [pow_one] using hLang 1 (by decide)
      lang_sq := hLang 2 (by decide)
      fixed_iff := fun g => by
        rw [completedHermitianTwist_sq F JI hJI]
        exact e.completedGLFixed g
      mem_level_iff := e.completedGLIntegral_iff
      conjugacy_descends := generalLinear_conjugacy_descends e.fieldMap
      commute_of_commute_regular := generalLinear_commute_of_commute_regular e.fieldMap }

end Hermitian

section Exchange

variable {B : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B]
  [IsNonarchimedeanLocalField B] [CharZero B] (e : FrobeniusFieldEmbedding B B 1 (RingEquiv.refl B))

/-- The completed Frobenius model at an exchanged pair. -/
def exchangeModel (J : GL (Fin n) (𝒪[B])) :
    FrobeniusGroupModel (GL (Fin n) B × GL (Fin n) B) := by
  letI := e.isDomain
  letI := e.isDVR
  letI := frobeniusCompletionTopology B
  let : IsTopologicalGroup (CompletedGL B n) := completedGL_isTopologicalGroup B
  let : T2Space (CompletedGL B n) := completedGL_t2Space B
  let JI := GeneralLinearGroup.map e.integerMap J
  have hJI : generalLinearArithmeticFrobenius B n JI = JI := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact e.arithmeticFrobenius_integerMap rfl
  obtain ⟨hLang, hLang₂⟩ := langSurjective_integralExchangeTwist B JI hJI
  let f := GeneralLinearGroup.map (n := Fin n) e.fieldMap
  let i := completedGLIntegralMap B n
  exact
    { Ambient := CompletedGL B n × CompletedGL B n
      Integral := GL (Fin n) (Integers B) × GL (Fin n) (Integers B)
      σ := completedExchangeTwist B JI
      σI := integralExchangeTwist B JI
      integralMap := i.prodMap i
      embed := f.prodMap f
      twist := langExchangeAut 1
        (MulAut.conj (GeneralLinearGroup.map (𝒪[B]).subtype J) * inverseTransposeAut)
      level := (integralMatrices B n).prod (integralMatrices B n)
      regular := fun g => g.1.val.charpoly.Separable ∧ g.2.val.charpoly.Separable
      continuous_σ := continuous_completedExchangeTwist B JI
      isEmbedding_embed := e.isEmbedding_completedGLMap.prodMap e.isEmbedding_completedGLMap
      σ_integralMap := completedExchangeTwist_integralMap B JI
      σ_embed := e.completedExchangeTwist_fieldMap J
      lang := hLang
      lang_sq := hLang₂
      fixed_iff := fun g => by
        rw [completedExchangeTwist_sq B JI hJI, MonoidHom.range_prodMap, Subgroup.mem_prod,
          Prod.ext_iff]
        exact and_congr (e.completedGLFixed g.1) (e.completedGLFixed g.2)
      mem_level_iff := fun g => by
        rw [MonoidHom.range_prodMap, Subgroup.mem_prod, Subgroup.mem_prod]
        exact and_congr (e.completedGLIntegral_iff g.1) (e.completedGLIntegral_iff g.2)
      conjugacy_descends := by
        intro a b c hc
        obtain ⟨x, hx⟩ := generalLinear_conjugacy_descends e.fieldMap c.1 (congrArg Prod.fst hc)
        obtain ⟨y, hy⟩ := generalLinear_conjugacy_descends e.fieldMap c.2 (congrArg Prod.snd hc)
        exact ⟨(x, y), Prod.ext hx hy⟩
      commute_of_commute_regular := by
        intro a ha x y hx hy
        exact Prod.ext
          (generalLinear_commute_of_commute_regular e.fieldMap ha.1
            (congrArg Prod.fst hx.eq) (congrArg Prod.fst hy.eq)).eq
          (generalLinear_commute_of_commute_regular e.fieldMap ha.2
            (congrArg Prod.snd hx.eq) (congrArg Prod.snd hy.eq)).eq }

end Exchange

end FrobeniusFieldEmbedding

end

end Langlands.BaseChange.Unitary
