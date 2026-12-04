import Langlands.BaseChange.CyclicFieldNormProduct
import Langlands.BaseChange.TwistedCharacter
import Langlands.Representation.Conductor.RankOneCharacterLevel

/-!
# Norm pullback for rank-one Shintani lifts

The character of a rank-one Shintani lift is the norm pullback of the
base character. The rank-one norm association used here is
`IsCyclicAlgebra.isNormAssociated_rankOne` from
`Langlands.BaseChange.CyclicFieldNormProduct`.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands RankinSelberg
open scoped BigOperators

universe u v uV uW

section Characters

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
variable [T2Space (GeneralLinear 1 F)] [LocallyCompactSpace (GeneralLinear 1 F)]
  [TotallyDisconnectedSpace (GeneralLinear 1 F)]
variable [T2Space (GeneralLinear 1 E)] [LocallyCompactSpace (GeneralLinear 1 E)]
  [TotallyDisconnectedSpace (GeneralLinear 1 E)]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem rankOne_act_scalar {ρ : Representation ℂ (GeneralLinear 1 F) V}
    {χ : Fˣ →* ℂˣ} (e : ρ.Equiv (rankOneCharacter χ)) (g : GeneralLinear 1 F) :
    ρ g = (χ (determinant g) : ℂ) • LinearMap.id := by
  ext x
  apply e.toLinearEquiv.injective
  change e (ρ g x) = e ((χ (determinant g) : ℂ) • x)
  rw [Conductor.rankOneCharacterEquiv_apply e, map_smul, smul_eq_mul]

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem isRegularSemisimple_rankOne (g : GeneralLinear 1 F) :
    IsRegularSemisimple g := by
  rw [← scalar_determinant_rankOne g]
  change ((Matrix.diagonal fun _ : Fin 1 => (determinant g : F)).charpoly).Separable
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_one]
  exact Polynomial.separable_X_sub_C

/-- A rank-one Shintani lift has character obtained by pullback along the field norm. -/
theorem IsShintaniLift.rankOne_normPullback {σ : E ≃ₐ[F] E} {l : ℕ} (hcyc : IsCyclicAlgebra σ l)
    {π : Representation ℂ (GeneralLinear 1 F) V} {hπ : IsAdmissible π}
    {P : Representation ℂ (GeneralLinear 1 E) W} {hP : IsAdmissible P}
    {A : SigmaIntertwiner σ 1 P} {c : ℂ} (hlift : IsShintaniLift σ l π hπ P hP A c)
    {χ : Fˣ →* ℂˣ} {η : Eˣ →* ℂˣ}
    (eπ : π.Equiv (rankOneCharacter χ)) (eP : P.Equiv (rankOneCharacter η)) :
    η = χ.comp (Units.map (Algebra.norm F : E →* F)) := by
  let : FiniteDimensional ℂ V :=
    FiniteDimensional.of_injective eπ.toLinearEquiv.toLinearMap eπ.toLinearEquiv.injective
  let : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective eP.toLinearEquiv.toLinearMap eP.toLinearEquiv.injective
  have hdim : Module.finrank ℂ V = 1 :=
    eπ.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
  have hpoint (δ : GeneralLinear 1 E) (γ : GeneralLinear 1 F)
      (hassoc : IsNormAssociated σ l δ γ) :
      (η (determinant δ) : ℂ) * LinearMap.trace ℂ W A.toLinearMap =
        c * (χ (determinant γ) : ℂ) := by
    obtain ⟨a, ha, hb⟩ := hlift.2 δ γ hassoc (isRegularSemisimple_rankOne γ)
    have hF := hasCharacterValue_trace π hπ γ
    rw [rankOne_act_scalar eπ γ, map_smul, LinearMap.trace_id, hdim, Nat.cast_one,
      smul_eq_mul, mul_one] at hF
    have hE := hasTwistedCharacterValue_trace P hP A.toLinearMap δ
    rw [rankOne_act_scalar eP δ, LinearMap.smul_comp, LinearMap.id_comp, map_smul,
      smul_eq_mul] at hE
    rw [ha.unique hF] at hb
    exact hE.unique hb
  have hunit : IsNormAssociated σ l (1 : GeneralLinear 1 E) (1 : GeneralLinear 1 F) := by
    simpa only [map_one] using hcyc.isNormAssociated_rankOne (1 : Eˣ)
  have hc : LinearMap.trace ℂ W A.toLinearMap = c := by simpa using hpoint 1 1 hunit
  ext x
  apply mul_right_cancel₀ hlift.1
  have hx := hpoint (scalar x) (scalar (Units.map (Algebra.norm F) x))
    (hcyc.isNormAssociated_rankOne x)
  simpa [hc, Matrix.GeneralLinearGroup.det_scalar, mul_comm] using hx

end Characters

end Langlands.BaseChange
