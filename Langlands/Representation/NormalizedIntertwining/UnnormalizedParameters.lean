import Langlands.Representation.NormalizedIntertwining.UnnormalizedLeviScheme
import Langlands.Representation.NormalizedIntertwining.Basic

/-!
# The parameters `s ∈ ℂ^m` as unramified characters of the block Levi

A continuous homomorphism `h : G → G'` carrying the common norm kernel of `G` into that of
`G'` pulls unramified characters of `G'` back to unramified characters of `G`, regular
functions on the characters of `G` back to regular functions on the characters of `G'`
(the evaluation at `g` goes to the evaluation at `h g`), and polynomial operator families
along with them. For the block determinants `m ↦ (det m_i)_i` of the block diagonal
matrices, this pulls the parameters of the target statement, the unramified characters
of `(F^×)^m`, into the unramified characters of the block Levi for the norms of its
rational characters. See the paired Markdown.
-/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily

/-! ### Pullback along a homomorphism -/

section Pullback

universe uG uI uG' uI' uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G] {I : Type uI} (ν : I → (G →* ℝ≥0ˣ))
  {G' : Type uG'} [Group G'] [TopologicalSpace G'] {I' : Type uI'} (ν' : I' → (G' →* ℝ≥0ˣ))
  (h : G →ₜ* G') (hh : ∀ g ∈ commonNormKernel ν, h g ∈ commonNormKernel ν')

/-- The pullback `χ ↦ χ ∘ h` of unramified characters. -/
def characterPullback : unramifiedCharacters ν' →* unramifiedCharacters ν where
  toFun χ := ⟨χ.val.comp h, fun g hg => χ.property (hh g hg)⟩
  map_one' := Subtype.ext (ContinuousMonoidHom.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMonoidHom.ext fun _ => rfl)

@[simp]
theorem characterPullback_apply (χ : unramifiedCharacters ν') (g : G) :
    (characterPullback ν ν' h hh χ).val g = χ.val (h g) :=
  rfl

/-- Precomposition with `characterPullback`, on all functions. -/
def functionPullback : (unramifiedCharacters ν → ℂ) →ₐ[ℂ] (unramifiedCharacters ν' → ℂ) where
  toFun b χ := b (characterPullback ν ν' h hh χ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem functionPullback_mem (b : unramifiedRegularFunctions ν) :
    functionPullback ν ν' h hh b.val ∈ unramifiedRegularFunctions ν' := by
  change b.val ∈ (unramifiedRegularFunctions ν').comap (functionPullback ν ν' h hh)
  refine Algebra.adjoin_le (S := (unramifiedRegularFunctions ν').comap
    (functionPullback ν ν' h hh)) ?_ b.property
  rintro _ ⟨g, rfl⟩
  exact (unramifiedEvaluationRegular ν' (h g)).property

/-- The pullback of regular functions: the evaluation at `g` goes to the evaluation at
`h g`. -/
def regularPullback : unramifiedRegularFunctions ν →ₐ[ℂ] unramifiedRegularFunctions ν' :=
  ((functionPullback ν ν' h hh).comp (unramifiedRegularFunctions ν).val).codRestrict _
    (functionPullback_mem ν ν' h hh)

@[simp]
theorem regularPullback_apply (b : unramifiedRegularFunctions ν)
    (χ : unramifiedCharacters ν') :
    (regularPullback ν ν' h hh b).val χ = b.val (characterPullback ν ν' h hh χ) :=
  rfl

theorem regularPullback_evaluation (g : G) :
    regularPullback ν ν' h hh (unramifiedEvaluationRegular ν g) =
      unramifiedEvaluationRegular ν' (h g) :=
  rfl

variable {ν ν' h hh}
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- Polynomial families pull back to polynomial families. -/
theorem IsPolynomialOn.pullback {U : Set (unramifiedCharacters ν)}
    {U' : Set (unramifiedCharacters ν')}
    (hU : ∀ χ ∈ U', characterPullback ν ν' h hh χ ∈ U) {f : U → V}
    (hf : IsPolynomialOn U f) :
    IsPolynomialOn U'
      (fun χ => f ⟨characterPullback ν ν' h hh χ.val, hU χ.val χ.property⟩) := by
  obtain ⟨n, b, v, hb⟩ := hf
  exact ⟨n, fun i => regularPullback ν ν' h hh (b i), v, fun χ => hb _⟩

/-- Polynomial operator families pull back to polynomial operator families. -/
theorem IsPolynomialOperatorOn.pullback {U : Set (unramifiedCharacters ν)}
    {U' : Set (unramifiedCharacters ν')}
    (hU : ∀ χ ∈ U', characterPullback ν ν' h hh χ ∈ U) {A : U → V →ₗ[ℂ] W}
    (hA : IsPolynomialOperatorOn U A) :
    IsPolynomialOperatorOn U'
      (fun χ => A ⟨characterPullback ν ν' h hh χ.val, hU χ.val χ.property⟩) :=
  fun v => IsPolynomialOn.pullback hU (hA v)

end Pullback

/-! ### The block determinants -/

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance parametersFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance parametersFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData

variable {N : ℕ} (B : BlockShape N)

/-- The block determinants `m ↦ (det m_i)_i`, a continuous homomorphism. -/
def blockDeterminantsContinuous :
    B.leviSubgroup F.Carrier →ₜ* (Fin B.length → F.Carrierˣ) where
  toMonoidHom := blockDeterminants F B
  continuous_toFun := continuous_pi fun i =>
    (determinantContinuous (n := B.size i) (R := F.Carrier)).continuous.comp
      ((continuous_apply i).comp (B.leviEquivContinuous F.Carrier).symm.continuous)

theorem blockDeterminants_mem_commonNormKernel (m : B.leviSubgroup F.Carrier)
    (hm : m ∈ commonNormKernel (leviNorms F B)) :
    blockDeterminantsContinuous F B m ∈
      commonNormKernel (parameterNorms F.canonicalTopologicalData (Fin B.length)) := by
  rw [mem_commonNormKernel]
  exact (mem_commonNormKernel_leviNorms F B m).mp hm

/-- The parameter map `Φ`: an unramified character `χ` of `(F^×)^m` goes to the unramified
character `m ↦ χ(det m_1, …, det m_r)` of the block Levi. -/
def parameterMap :
    ParameterCharacter F.canonicalTopologicalData (Fin B.length) →*
      unramifiedCharacters (leviNorms F B) :=
  characterPullback (leviNorms F B) (parameterNorms F.canonicalTopologicalData (Fin B.length))
    (blockDeterminantsContinuous F B) (blockDeterminants_mem_commonNormKernel F B)

@[simp]
theorem parameterMap_apply (χ : ParameterCharacter F.canonicalTopologicalData (Fin B.length))
    (m : B.leviSubgroup F.Carrier) :
    (parameterMap F B χ).val m = χ.val (blockDeterminants F B m) :=
  rfl

/-- Regular functions on the unramified characters of the block Levi, as regular functions
of the parameter. -/
def parameterRegular :
    unramifiedRegularFunctions (leviNorms F B) →ₐ[ℂ]
      RegularFunction F.canonicalTopologicalData (Fin B.length) :=
  regularPullback (leviNorms F B) (parameterNorms F.canonicalTopologicalData (Fin B.length))
    (blockDeterminantsContinuous F B) (blockDeterminants_mem_commonNormKernel F B)

@[simp]
theorem parameterRegular_apply (b : unramifiedRegularFunctions (leviNorms F B))
    (χ : ParameterCharacter F.canonicalTopologicalData (Fin B.length)) :
    (parameterRegular F B b).val χ = b.val (parameterMap F B χ) :=
  rfl

/-- The value of `Φ(χ_s)` at a block diagonal matrix `m` is `∏_i |det m_i|^{s_i}`. -/
theorem parameterMap_parameterPoint_apply (s : Fin B.length → ℂ)
    (m : B.leviSubgroup F.Carrier) :
    (parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val m =
      ∏ i, F.canonicalTopologicalData.unramifiedCharacter
        (LocalFactor.spectralParameter F.canonicalTopologicalData.residueCardinality
          F.canonicalTopologicalData.residueCardinality_real_pos (s i))
        (blockDeterminants F B m i) :=
  rfl

end Langlands.NormalizedIntertwining.Unnormalized
