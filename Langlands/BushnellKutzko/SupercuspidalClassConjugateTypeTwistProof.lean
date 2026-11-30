import Langlands.BushnellKutzko.SupercuspidalClassConjugateTypeTwistStatement
import Langlands.BushnellKutzko.MaximalSimpleTypeUnramifiedOrbitProof
import Langlands.LocalField.SmoothCharacterNormProof

/-!
# Supercuspidal classes containing conjugate maximal simple types are unramified twists

Proof of `SupercuspidalClassConjugateTypeTwistStatement`, from the last assertion of
BK93 (6.2.3) (`maximalSimpleTypeUnramifiedOrbit`).
-/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uG uF uK uV uT uT' uπ

section Conjugation

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A representation containing a `G`-conjugate `(gJg⁻¹, λ^{g⁻¹})` of the pair `(J, λ)`
contains `(J, λ)`: compose a nonzero `gJg⁻¹`-map from `λ^{g⁻¹}` with the action of `g⁻¹`. -/
theorem containsType_of_areConjugatePairs {J J' : Subgroup G}
    {ρ : SmoothRep.{0, uG, uT} ℂ J} {ρ' : SmoothRep.{0, uG, uT'} ℂ J'}
    (hconj : AreConjugatePairs ρ.representation ρ'.representation)
    {π : SmoothRep.{0, uG, uπ} ℂ G} (hπ : ContainsType π ρ') : ContainsType π ρ := by
  obtain ⟨g, hJ, ⟨e⟩⟩ := hconj
  obtain ⟨f, hf⟩ := hπ
  let c : J → J' := fun j => MulEquiv.subgroupCongr hJ (conjSubgroupEquiv g J j)
  have he (j : J) (v : ρ) : e (ρ.representation j v) = ρ'.representation (c j) (e v) := by
    have h1 : e (((conjRepresentation g ρ.representation).comp
        (MulEquiv.subgroupCongr hJ).symm.toMonoidHom) (c j) v) = ρ'.representation (c j) (e v) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (c j)) v
    have h2 : ((conjRepresentation g ρ.representation).comp
        (MulEquiv.subgroupCongr hJ).symm.toMonoidHom) (c j) = ρ.representation j := by
      simp [c]
    rw [h2] at h1
    exact h1
  have hinv (x : π) : π.representation g (π.representation g⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  let L : ρ →ₗ[ℂ] π := π.representation g⁻¹ ∘ₗ f.toLinearMap ∘ₗ e.toLinearMap
  refine ⟨L.intertwiningMap_of_isIntertwiningMap _ _ fun j v => ?_, fun h0 => hf ?_⟩
  · change π.representation g⁻¹ (f (e (ρ.representation j v))) =
      π.representation (j : G) (π.representation g⁻¹ (f (e v)))
    have hf' : f (ρ'.representation (c j) (e v)) =
        π.representation (g * j * g⁻¹) (f (e v)) :=
      LinearMap.congr_fun (f.isIntertwining' (c j)) (e v)
    rw [he, hf']
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  · refine Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_)
    have h1 := DFunLike.congr_fun h0 (e.symm w)
    change π.representation g⁻¹ (f (e (e.symm w))) = 0 at h1
    rw [Representation.Equiv.apply_symm_apply] at h1
    have h2 := congrArg (π.representation g) h1
    rw [hinv, map_zero] at h2
    exact h2

end Conjugation

section TypeData

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- A pair of `glMaximalSimpleTypesAt` or of `glMaximalLevelZeroSimpleTypes` is exhibited by
simple type data of period one. -/
theorem exists_glSimpleTypeData_period_eq_one {x : GLRepresentationPair.{uF, uT} N F}
    (hx : (∃ t m : ℕ, 1 ≤ t ∧ 1 ≤ m ∧ x ∈ glMaximalSimpleTypesAt.{uF, uT} N F t m) ∨
      x ∈ glMaximalLevelZeroSimpleTypes.{uF, uT} N F) :
    ∃ (ψF : AddChar F ℂ) (d : GLSimpleTypeData ψF x.2), d.period = 1 := by
  rcases hx with ⟨t, m, -, -, ψF, S, q, -, -, h⟩ | ⟨L, h⟩
  · exact ⟨ψF, .positiveDepth S q 1 h, rfl⟩
  · exact ⟨1, .levelZero L 1 h, rfl⟩

end TypeData

section Instances

/-! The canonical instances of the p-adic field, under names specific to this module. -/

local instance supercuspidalClassConjugateTypeTwistProofTopology {p : ℕ} [Fact p.Prime]
    (K : PadicField p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology

local instance supercuspidalClassConjugateTypeTwistProofValuativeRel {p : ℕ} [Fact p.Prime]
    (K : PadicField p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel

local instance supercuspidalClassConjugateTypeTwistProofLocalField {p : ℕ} [Fact p.Prime]
    (K : PadicField p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField

/-- An unramified quasicharacter of `K^×` is trivial on the units of normalized absolute
value one. -/
theorem isUnramifiedCharacter_of_isUnramifiedQuasicharacter {p : ℕ} [Fact p.Prime]
    (K : PadicField.{uK} p) {χ : K.Carrierˣ →* ℂˣ} (hχ : IsUnramifiedQuasicharacter χ) :
    K.canonicalTopologicalData.IsUnramifiedCharacter χ := by
  intro a ha
  have h1 : K.canonicalTopologicalData.normalizedAbs (a : K.Carrier) = 1 := by
    have h := congrArg (fun x : NNRealˣ => ((x : NNReal) : ℝ)) (MonoidHom.mem_ker.mp ha)
    simpa using h
  have hv : valuation K.Carrier (a : K.Carrier) = 1 :=
    (K.canonicalTopologicalData.normalizedAbs_eq_one_iff_valuation_eq_one _).1 h1
  have hv' : valuation K.Carrier ((a⁻¹ : K.Carrierˣ) : K.Carrier) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
  let u : 𝒪[K.Carrier]ˣ := ⟨⟨a, (Valuation.mem_integer_iff _ _).2 hv.le⟩,
    ⟨(a⁻¹ : K.Carrierˣ), (Valuation.mem_integer_iff _ _).2 hv'.le⟩,
    Subtype.ext a.val_inv, Subtype.ext a.inv_val⟩
  have hu : Units.map 𝒪[K.Carrier].subtype.toMonoidHom u = a := Units.ext rfl
  rw [MonoidHom.mem_ker, ← hu]
  exact hχ u

/-- **A3.** Supercuspidal classes containing `GL_{k+1}(K)`-conjugate maximal simple types are
unramified twists of each other (BK93 (6.2.3), last assertion). -/
theorem supercuspidalClassConjugateTypeTwist :
    SupercuspidalClassConjugateTypeTwistStatement.{uK, uV, uT} := by
  intro p _ K k x x' hx hconj π π' hπ hπ'
  obtain ⟨ψF, d, hd⟩ := exists_glSimpleTypeData_period_eq_one hx
  obtain ⟨A, rfl, hA⟩ := hπ
  obtain ⟨A', rfl, hA'⟩ := hπ'
  have hA'x : ContainsType A'.obj x.2 := containsType_of_areConjugatePairs hconj hA'
  obtain ⟨χ, hχ, ⟨e⟩⟩ := (maximalSimpleTypeUnramifiedOrbit.{uK, uT, uV, uV} K.Carrier (k + 1)
    (Nat.succ_pos k) ψF x.1 x.2 d hd A.obj A.property.1 hA A'.obj A'.property.1).1 hA'x
  have hχT := K.canonicalTopologicalData.eq_unramifiedCharacter χ
    (isUnramifiedCharacter_of_isUnramifiedQuasicharacter K hχ)
  generalize χ K.canonicalTopologicalData.uniformizerUnit = z at hχT
  subst hχT
  refine ⟨z, Quotient.sound ⟨GeneralLinear.SupercuspidalRep.isoMk (SmoothRep.mkIso e.symm)⟩⟩

end Instances

end Langlands.BushnellKutzko
