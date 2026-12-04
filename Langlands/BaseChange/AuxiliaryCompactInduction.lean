import Langlands.Representation.Induction.CarayolIrreducible
import Langlands.Representation.Induction.CompactInductionSupercuspidal
import Langlands.Representation.Induction.CompactInductionCoefficients
import Langlands.BushnellKutzko.MaximalSimpleTypeInductionProof
import Langlands.Representation.IrreducibleLine

/-!
# Compact induction from a character with small intertwining

Let `J` be an open subgroup of `GL_N(K)`, for a nonarchimedean local field `K`, and let `Λ` be
a smooth character of `J`.

* If a compact open subgroup `K₁ ≤ J` is such that every element of `GL_N(K)` intertwining
  `Λ|_{K₁}` lies in `J`, the compact induction of `Λ` is irreducible
  (`isIrreducible_charInduced`).
* If moreover `N > 0` and `J ∩ {g : |det g| = 1}` is compact, it is supercuspidal
  (`isSupercuspidal_charInduced`).
* The function equal to `Λ` on `J` and to `0` off `J` is one of its matrix coefficients, with
  a smooth functional (`exists_coefficient_charInduced`); this needs no further hypothesis.

Henniart–Herb, Appendix A.1 (printed p. 185), cite Gérardin for their supercuspidal
representation `π(θ)` and recall that it is compactly induced from a character of
`K_θ = E'^× (1 + ϖ^a End_{O_F}(O_{E'}))`. The proof here applies
the Library's criterion `Induction.Carayol.isIrreducible_compactInduced` and the
supercuspidality criterion `GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients`.
-/

noncomputable section

open Langlands.Induction Langlands.Induction.Carayol Langlands.BushnellKutzko

namespace Langlands.BaseChange.AuxiliaryInduction

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

/-- The one-dimensional representation of `J` given by a character `Λ`. -/
abbrev charRep (J : Subgroup (GeneralLinear N K)) (Λ : J →* ℂˣ) : Representation ℂ J ℂ :=
  Langlands.BushnellKutzko.characterRepresentation Λ

/-- The compact induction of a character `Λ` of `J`. -/
abbrev charInduced (J : Subgroup (GeneralLinear N K)) (Λ : J →* ℂˣ) :
    Representation ℂ (GeneralLinear N K) (CompactFunctions J (charRep J Λ)) :=
  compactInduced J (charRep J Λ)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem isSmooth_charRep (J : Subgroup (GeneralLinear N K)) (Λ : J →* ℂˣ)
    (hΛ : IsOpen ((Λ.ker : Subgroup J) : Set J)) : IsSmooth (charRep J Λ) := by
  intro v
  refine ⟨⟨Λ.ker, hΛ⟩, ?_⟩
  intro k
  change (Langlands.BushnellKutzko.characterRepresentation Λ) k v = v
  rw [Langlands.BushnellKutzko.characterRepresentation_apply, show Λ k = 1 from k.2, Units.val_one, one_mul]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem isIrreducible_charRep (J : Subgroup (GeneralLinear N K)) (Λ : J →* ℂˣ) :
    (charRep J Λ).IsIrreducible :=
  Representation.isIrreducible_of_complex_finrank_eq_one _ (Module.finrank_self ℂ)

/-- The restriction of a character of `J` to `K₁ ≤ J`. -/
abbrev restrictChar {J K₁ : Subgroup (GeneralLinear N K)} (h : K₁ ≤ J) (Λ : J →* ℂˣ) :
    K₁ →* ℂˣ :=
  Λ.comp (Subgroup.inclusion h)

/-- **Irreducibility.** If every element intertwining `Λ|_{K₁}` lies in `J`, then the compact
induction of `Λ` from `J` is irreducible. -/
theorem isIrreducible_charInduced {J K₁ : Subgroup (GeneralLinear N K)} (hK₁J : K₁ ≤ J)
    (hJ : IsOpen (J : Set (GeneralLinear N K))) (hK₁ : IsOpen (K₁ : Set (GeneralLinear N K)))
    (hK₁c : IsCompact (K₁ : Set (GeneralLinear N K))) (Λ : J →* ℂˣ)
    (hΛ : IsOpen ((Λ.ker : Subgroup J) : Set J))
    (hint : ∀ x : GeneralLinear N K, (∀ (h : K₁) (hh : x * (h : GeneralLinear N K) * x⁻¹ ∈ K₁),
        Λ (Subgroup.inclusion hK₁J ⟨_, hh⟩) = Λ (Subgroup.inclusion hK₁J h)) → x ∈ J) :
    (charInduced J Λ).IsIrreducible := by
  have hcont : Continuous (Subgroup.inclusion hK₁J) :=
    continuous_subtype_val.subtype_mk _
  have hρ : IsSmooth (charRep K₁ (restrictChar hK₁J Λ)) :=
    isSmooth_charRep K₁ _ (hΛ.preimage hcont)
  let φ₀ : TypeMaps hK₁J (charRep K₁ (restrictChar hK₁J Λ)) (charRep J Λ) :=
    (LinearMap.id).intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  have hφ₀ : φ₀ ≠ 0 := by
    intro h0
    have := congrArg (fun T : TypeMaps hK₁J (charRep K₁ (restrictChar hK₁J Λ)) (charRep J Λ) =>
      T (1 : ℂ)) h0
    exact one_ne_zero this
  have hsurj : Function.Surjective
      (typeSum hK₁J (charRep K₁ (restrictChar hK₁J Λ)) (charRep J Λ)) := by
    intro v
    exact ⟨Finsupp.single φ₀ v, by rw [typeSum_single]; rfl⟩
  have hint' : ∀ x, Intertwines (charRep K₁ (restrictChar hK₁J Λ))
      (charRep K₁ (restrictChar hK₁J Λ)) x → x ∈ J := by
    intro x hx
    exact hint x ((mem_representationIntertwining_characterRepresentation_iff _ _ x).1 hx)
  exact isIrreducible_compactInduced hK₁J hJ hK₁ hK₁c hρ hint' (isSmooth_charRep J Λ hΛ)
    (isIrreducible_charRep J Λ) hsurj φ₀ hφ₀

/-- **Supercuspidality.** An irreducible compact induction of a character from an open `J` with
`J ∩ {|det| = 1}` compact is supercuspidal. -/
theorem isSupercuspidal_charInduced (hN : 0 < N) {J : Subgroup (GeneralLinear N K)}
    (hJ : IsOpen (J : Set (GeneralLinear N K)))
    (hJc : IsCompact ((J : Set (GeneralLinear N K)) ∩
      {g | (LocalFieldData.ofInstances K).determinantNorm N g = 1}))
    (Λ : J →* ℂˣ) (hirr : (charInduced J Λ).IsIrreducible) :
    GeneralLinear.IsSupercuspidal (charInduced J Λ) := by
  let π : SmoothRep.{0, u, u} ℂ (GeneralLinear N K) :=
    SmoothRep.of (charInduced J Λ) (compactInduced_smooth J _)
  have hadm : IsAdmissible (charInduced J Λ) :=
    GLSimpleTypeData.isAdmissible_of_isIrreducible π hirr
  exact GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients hN _ hadm
    fun v ℓ hℓ => hasCompactSupport_determinantUnit_coefficient hN hJ hJc (charRep J Λ) hadm
      v ℓ hℓ

open Classical in
/-- The function equal to `Λ` on `J` and to `0` off `J` is a matrix coefficient of the compact
induction of `Λ`, with a smooth functional: evaluation at `1` against the function supported on
`J` with value `1` at the identity. -/
theorem exists_coefficient_charInduced {J : Subgroup (GeneralLinear N K)}
    (hJ : IsOpen (J : Set (GeneralLinear N K))) (Λ : J →* ℂˣ)
    (hΛ : IsOpen ((Λ.ker : Subgroup J) : Set J)) :
    ∃ (w : CompactFunctions J (charRep J Λ))
      (ℓ : Module.Dual ℂ (CompactFunctions J (charRep J Λ))),
      IsSmoothVector (charInduced J Λ).dual ℓ ∧
        ∀ g, matrixCoefficient (charInduced J Λ) ℓ w g =
          if hg : g ∈ J then ((Λ ⟨g, hg⟩ : ℂˣ) : ℂ) else 0 := by
  have hσ := isSmooth_charRep J Λ hΛ
  refine ⟨unitFunction J hJ (charRep J Λ) hσ 1, evalLinear J (charRep J Λ) 1, ?_, ?_⟩
  · refine ⟨openSubgroupMap J hJ ⟨Λ.ker, hΛ⟩, ?_⟩
    rw [fixedVectors, Representation.mem_invariants]
    rintro ⟨k, hk⟩
    obtain ⟨k₀, hk₀, rfl⟩ := Subgroup.mem_map.1 hk
    apply LinearMap.ext
    intro f
    change evalLinear J (charRep J Λ) 1 (charInduced J Λ (k₀ : GeneralLinear N K)⁻¹ f) =
      evalLinear J (charRep J Λ) 1 f
    simp only [evalLinear_apply]
    rw [eval_compactInduced, one_mul,
      show ((k₀ : GeneralLinear N K))⁻¹ = (((k₀⁻¹ : J) : GeneralLinear N K)) * 1 by simp,
      eval_mul_left]
    change (Langlands.BushnellKutzko.characterRepresentation Λ) k₀⁻¹ _ = _
    rw [Langlands.BushnellKutzko.characterRepresentation_apply, map_inv, show Λ k₀ = 1 from hk₀, inv_one,
      Units.val_one, one_mul]
  · intro g
    change eval J (charRep J Λ) (charInduced J Λ g (unitFunction J hJ (charRep J Λ) hσ 1)).1 1 = _
    rw [eval_compactInduced, one_mul, eval_unitFunction]
    split_ifs with hg
    · change (Langlands.BushnellKutzko.characterRepresentation Λ) ⟨g, hg⟩ 1 = _
      rw [Langlands.BushnellKutzko.characterRepresentation_apply, mul_one]
    · rfl

end Langlands.BaseChange.AuxiliaryInduction
