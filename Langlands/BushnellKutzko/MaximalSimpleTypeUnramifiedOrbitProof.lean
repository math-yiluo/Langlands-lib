import Langlands.Representation.Induction.SplitStagesComparison
import Langlands.BushnellKutzko.MaximalSimpleTypeUnramifiedOrbitStatement
import Langlands.BushnellKutzko.MaximalSimpleTypeInductionProof
import Langlands.BushnellKutzko.CyclicExtensionTwist
import Langlands.BushnellKutzko.BetaExtensionTwistProof
import Langlands.BushnellKutzko.RelativeCuspidalLayer
import Langlands.BushnellKutzko.MaximalSimpleTypeLevelZero
import Langlands.BushnellKutzko.ZeroDepthCharacterStepConstruction
import Langlands.BushnellKutzko.ConjugateRepresentationTransport
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Clifford.IrreduciblePullback
import Langlands.AllField.LocalField.SmoothCharacterNormProof

/-!
# The unramified twist orbit of a maximal simple type

Proof of `MaximalSimpleTypeUnramifiedOrbitStatement` (Bushnell–Kutzko 1993, (6.2.3), last
assertion): two irreducible smooth representations of `GL_n(F)` containing a maximal simple
type `(J, ρ)` differ by an unramified determinant twist, and conversely.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

open ValuativeRel

namespace Langlands.BushnellKutzko

open Langlands.Induction Langlands.Induction.Carayol

universe uF uρ uπ uπ'

section Unramified

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An integer unit has normalized absolute value one. -/
theorem normalizedAbsUnits_integerUnit (u : 𝒪[F]ˣ) :
    (LocalFieldData.ofInstances F).normalizedAbsUnits
      (Units.map 𝒪[F].subtype.toMonoidHom u) = 1 := by
  have hv : valuation F ((u : 𝒪[F]) : F) = 1 :=
    (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp u.isUnit
  have h := ((LocalFieldData.ofInstances F).normalizedAbs_eq_one_iff_valuation_eq_one
    ((u : 𝒪[F]) : F)).2 hv
  apply Units.ext
  apply NNReal.coe_injective
  rw [LocalFieldData.normalizedAbsUnits_coe]
  exact h

/-- An unramified quasicharacter is trivial on the determinants of matrices with
`|det g| = 1`. -/
theorem IsUnramifiedQuasicharacter.apply_determinant_eq_one {χ : Fˣ →* ℂˣ}
    (hχ : IsUnramifiedQuasicharacter χ) {n : ℕ} {g : GeneralLinear n F}
    (hg : (LocalFieldData.ofInstances F).determinantNorm n g = 1) :
    χ (GeneralLinear.determinant g) = 1 := by
  set a : Fˣ := GeneralLinear.determinant g
  have h1 : (LocalFieldData.ofInstances F).normalizedAbs (a : F) = 1 := by
    have h := congrArg (fun x : NNRealˣ => ((x : NNReal) : ℝ)) hg
    rw [Units.val_one, NNReal.coe_one] at h
    exact h
  have hv : valuation F (a : F) = 1 :=
    ((LocalFieldData.ofInstances F).normalizedAbs_eq_one_iff_valuation_eq_one (a : F)).1 h1
  have hv' : valuation F ((a⁻¹ : Fˣ) : F) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
  let u : 𝒪[F]ˣ := ⟨⟨a, (Valuation.mem_integer_iff _ _).2 hv.le⟩,
    ⟨(a⁻¹ : Fˣ), (Valuation.mem_integer_iff _ _).2 hv'.le⟩,
    Subtype.ext a.val_inv, Subtype.ext a.inv_val⟩
  have hu : Units.map 𝒪[F].subtype.toMonoidHom u = a := Units.ext rfl
  rw [← hu]
  exact hχ u

end Unramified

namespace GLSimpleTypeData

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ψF : AddChar F ℂ}
  {J : Subgroup (GeneralLinear n F)} {ρ : SmoothRep.{0, uF, uρ} ℂ J}

set_option maxHeartbeats 1800000 in
/-- **A maximal simple type is irreducible.** In kind (a), the inflation `σ` is irreducible
because the layer reduction is surjective, and `κ ⊗ σ` is irreducible by the beta-extension
twist theorem; in kind (b), `σ₀ ∘ φ` is irreducible because the layer reduction is
surjective. -/
theorem isIrreducible (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1) :
    ρ.representation.IsIrreducible := by
  suffices h : (glRepresentationToAut ρ).IsIrreducible by
    rw [representation_eq_glRepresentationToAut_comp ρ]
    exact isIrreducible_comp_mulEquiv _ (glSubgroupToAutEquiv J) h
  cases d with
  | positiveDepth S q e h =>
    change e = 1 at hd
    subst hd
    obtain ⟨hψ, hr, _, hS, hp, θ, hθ, dη, η, hη, dκ, κ, hκ, n', d', σ₀, hσ₀, hc,
      b, φ, hφ, dσ, σ, _, hσtriv, ⟨hσeq⟩, hpair⟩ := h
    let E := elementAlgebra S.b
    let : Field E := hS.1.1.fst.toField
    let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
    let : IsDiscreteValuationRing (subfieldIntegers F E) :=
      subfieldIntegers_isDiscreteValuationRing F E
    let : IsSimpleModule (MonoidAlgebra ℂ _) σ₀.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ₀).mp hσ₀
    let : Nontrivial (Fin d' → ℂ) := IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (GeneralLinear n' (IsLocalRing.ResidueField (subfieldIntegers F E))))
      σ₀.asModule
    obtain ⟨hSurj, -⟩ := relativeCuspidalLayer S hS hp.symm n' σ₀ hc b φ hφ
    let incl := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
    have hσIrr : σ.IsIrreducible := by
      have hI : Representation.IsIrreducible (σ₀.comp ((Pi.evalMonoidHom _ 0).comp φ)) :=
        Induction.isIrreducible_comp_of_surjective _ _ hSurj hσ₀
      have hI' := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv
        (hσeq.trans (tensorPowerOneEquiv σ₀ φ))).2 hI
      exact FiniteRepresentation.SplitDegree.isIrreducible_of_comp σ incl hI'
    obtain ⟨-, -, hIrr⟩ := betaExtensionTwist.{uF, uF, 0, 0, 0} F (Fin n → F) ψF hψ S hr hS q
      θ hθ _ η hη _ κ hκ _ σ hσIrr hσtriv
    exact IsPairIsomorphic.isIrreducible hpair hIrr
  | levelZero L e h =>
    change e = 1 at hd
    subst hd
    obtain ⟨_, hp, f, d', σ₀, hσ₀, hc, b, φ, hφ, _, hpair⟩ := h
    have hSurj := L.layerReduction_surjective_periodOne hp.symm b φ hφ
    have hI : Representation.IsIrreducible (σ₀.comp ((Pi.evalMonoidHom _ 0).comp φ)) :=
      Induction.isIrreducible_comp_of_surjective _ _ hSurj hσ₀
    exact IsPairIsomorphic.isIrreducible hpair
      ((CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (tensorPowerOneEquiv σ₀ φ)).2 hI)

/-- A character of `Eˣ J` trivial on `J` is the restriction of `χ ∘ det` for an unramified
quasicharacter `χ` of `Fˣ`: it is trivial on `Eˣ J ∩ {g : |det g| = 1} = J`, so it factors
through `|det|`, and the factor extends from the image of `|det|` to all of `ℝ≥0ˣ`. -/
theorem exists_unramified_comp_determinant (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1)
    (hn : 0 < n) (ξ : d.extensionSubgroup →* ℂˣ)
    (hξ : ∀ j : J, ξ (Subgroup.inclusion d.le_extensionSubgroup j) = 1) :
    ∃ χ : Fˣ →* ℂˣ, IsUnramifiedQuasicharacter χ ∧
      (χ.comp GeneralLinear.determinant).comp d.extensionSubgroup.subtype = ξ := by
  set T := LocalFieldData.ofInstances F
  let N : d.extensionSubgroup →* NNRealˣ :=
    (T.determinantNorm n).comp d.extensionSubgroup.subtype
  have hN (k : d.extensionSubgroup) (hk : N k = 1) : ξ k = 1 := by
    have hk' : (k : GeneralLinear n F) ∈ (d.extensionSubgroup : Set (GeneralLinear n F)) ∩
        {g | T.determinantNorm n g = 1} := ⟨k.2, hk⟩
    rw [d.extensionSubgroup_inter_determinantNorm_eq hd hn] at hk'
    have h := hξ ⟨k, hk'⟩
    have hk'' : Subgroup.inclusion d.le_extensionSubgroup ⟨k, hk'⟩ = k := Subtype.ext rfl
    rwa [hk''] at h
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_eq N ξ hN
  refine ⟨ψ.comp T.normalizedAbsUnits, fun u => ?_, ?_⟩
  · rw [MonoidHom.comp_apply, normalizedAbsUnits_integerUnit, map_one]
  · ext k
    exact congrArg Units.val (hψ k)

/-- Every element of `Eˣ J` is `j * w ^ k` with `j ∈ J`, for the image `w` of a uniformizer
of `E`. -/
theorem exists_mul_zpow (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1) :
    ∃ w : d.extensionSubgroup, ∀ h : d.extensionSubgroup, ∃ j : J, ∃ k : ℤ,
      h = Subgroup.inclusion d.le_extensionSubgroup j * w ^ k := by
  obtain ⟨ϖ, hdec⟩ := d.exists_zpow_decomposition
  have hf : d.fieldUnitsHom.range ≤ Subgroup.normalizer (J : Set (GeneralLinear n F)) :=
    (le_sup_right (a := J)).trans
      ((d.extensionSubgroup_le_pairNormalizer hd).trans fun _ h => h.1)
  refine ⟨⟨d.fieldUnitsHom ϖ, le_sup_right (a := J) ⟨ϖ, rfl⟩⟩, fun h => ?_⟩
  have hh : (h : GeneralLinear n F) ∈
      ((J ⊔ d.fieldUnitsHom.range : Subgroup (GeneralLinear n F)) : Set (GeneralLinear n F)) :=
    h.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left J d.fieldUnitsHom.range hf] at hh
  obtain ⟨j, hj, _, ⟨a, rfl⟩, hja⟩ := hh
  obtain ⟨u, k, hu, rfl⟩ := hdec a
  refine ⟨⟨j * d.fieldUnitsHom u, J.mul_mem hj hu⟩, k, Subtype.ext ?_⟩
  rw [← hja]
  simp [mul_assoc]

/-- **Two representations containing the type differ by an unramified twist.** Each of `π`,
`π'` is compactly induced from a finite-dimensional irreducible representation `Λ`, `Λ'` of
`Eˣ J` containing `ρ`; both restrict to `J` as copies of `ρ`, so `Λ'` is a twist of `Λ` by a
character of `Eˣ J` trivial on `J`, which is `χ ∘ det` for an unramified `χ`; and compact
induction commutes with the twist. -/
theorem exists_unramifiedTwist_equiv (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1)
    (hn : 0 < n) (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F)) (hπ : π.IsIrreducible)
    (hcont : ContainsType π ρ) (π' : SmoothRep.{0, uF, uπ'} ℂ (GeneralLinear n F))
    (hπ' : π'.IsIrreducible) (hcont' : ContainsType π' ρ) :
    ∃ (χ : Fˣ →* ℂˣ) (hχ : IsUnramifiedQuasicharacter χ),
      Nonempty (π'.representation.Equiv (unramifiedTwist π χ hχ).representation) := by
  have := d.finiteDimensional hd
  have hρi := d.isIrreducible hd
  have hJH := d.le_extensionSubgroup
  have hH := d.isOpen_extensionSubgroup
  have hJ := d.isOpen
  have hJc := d.isCompact_isOpen.1
  have hρ := ρ.isSmooth
  have hnorm : ∀ h ∈ d.extensionSubgroup, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : ρ ≃ₗ[ℂ] ρ,
      ∀ (j : J) (w : ρ), T (ρ.representation j w) =
        ρ.representation ⟨h * j * h⁻¹, hn j j.2⟩ (T w) :=
    fun h hh => d.exists_linearEquiv_conj hd hh
  have hint : ∀ x, Intertwines ρ.representation ρ.representation x →
      x ∈ d.extensionSubgroup :=
    fun x hx => d.mem_extensionSubgroup_of_intertwines hd hx
  obtain ⟨φ, hφ⟩ := hcont
  obtain ⟨φ', hφ'⟩ := hcont'
  obtain ⟨X, hXfin, hX⟩ := exists_inducing_subrepresentation hJH hJ hJc hρ hnorm
    (isAdmissible_of_isIrreducible π hπ) φ hφ
  obtain ⟨X', hXfin', hX'⟩ := exists_inducing_subrepresentation hJH hJ hJc hρ hnorm
    (isAdmissible_of_isIrreducible π' hπ') φ' hφ'
  obtain ⟨E⟩ := nonempty_compactInduced_equiv_of_inducing hJH hH hJ hJc hρ hnorm hint hπ hX
  obtain ⟨E'⟩ := nonempty_compactInduced_equiv_of_inducing hJH hH hJ hJc hρ hnorm hint hπ' hX'
  obtain ⟨w, hdec⟩ := d.exists_mul_zpow hd
  obtain ⟨hw, T, hT⟩ := hnorm w w.2
  obtain ⟨-, hXi, ⟨φ₀, hφ₀⟩, -⟩ := hX
  obtain ⟨-, hXi', ⟨φ₀', hφ₀'⟩, -⟩ := hX'
  obtain ⟨ψ, hψ⟩ := exists_bijective_typeMap hJH w hw T hT hρi hXi hdec φ₀ hφ₀
  obtain ⟨ψ', hψ'⟩ := exists_bijective_typeMap hJH w hw T hT hρi hXi' hdec φ₀' hφ₀'
  let e₁ := ψ.ofBijective hψ
  let e₂ := ψ'.ofBijective hψ'
  have hirr : Representation.IsIrreducible (X.toRepresentation.comp (Subgroup.inclusion hJH)) :=
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e₁).1 hρi
  have hJn : ∀ h : d.extensionSubgroup, ∀ j ∈ J, (h : GeneralLinear n F)⁻¹ * j * h ∈ J := by
    intro h j hj
    obtain ⟨hn', -⟩ := hnorm _ (d.extensionSubgroup.inv_mem h.2)
    simpa using hn' j hj
  obtain ⟨ξ, hξJ, ⟨eT⟩⟩ := exists_twist_equiv hJH hJn hirr (e₁.symm.trans e₂)
  obtain ⟨χ, hχ, hχξ⟩ := d.exists_unramified_comp_determinant hd hn ξ hξJ
  subst hχξ
  let chi : SmoothCharacter ℂ (GeneralLinear n F) :=
    ⟨χ.comp GeneralLinear.determinant, hχ.isOpen_ker_det n⟩
  refine ⟨χ, hχ, ⟨?_⟩⟩
  exact E'.symm.trans ((Langlands.Induction.compactInducedEquiv _ eT.symm).trans
    ((compactInductionTwistEquiv d.extensionSubgroup chi X.toRepresentation).symm.trans
      (twistEquiv chi.toMonoidHom E)))

/-- **An unramified twist of a representation containing the type contains it.** The
character `χ ∘ det` is trivial on the compact group `J`. -/
theorem containsType_of_equiv_unramifiedTwist (d : GLSimpleTypeData ψF ρ)
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F)) (hcont : ContainsType π ρ)
    (π' : SmoothRep.{0, uF, uπ'} ℂ (GeneralLinear n F)) (χ : Fˣ →* ℂˣ)
    (hχ : IsUnramifiedQuasicharacter χ)
    (e : π'.representation.Equiv (unramifiedTwist π χ hχ).representation) :
    ContainsType π' ρ := by
  obtain ⟨φ, hφ⟩ := hcont
  have hJ1 (j : J) : (χ (GeneralLinear.determinant (j : GeneralLinear n F)) : ℂ) = 1 := by
    rw [hχ.apply_determinant_eq_one ((LocalFieldData.ofInstances F).determinantNorm_eq_one_of_mem_compact
      n J d.isCompact_isOpen.1 j j.2), Units.val_one]
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hφ (Representation.IntertwiningMap.ext (LinearMap.ext hcon))
  refine ⟨(e.symm.toLinearMap ∘ₗ φ.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
    fun j v => ?_, fun h0 => hx ?_⟩
  · change e.symm (φ (ρ.representation j v)) = π'.representation j (e.symm (φ v))
    have h1 : φ (ρ.representation j v) = π.representation j (φ v) :=
      LinearMap.congr_fun (φ.isIntertwining' j) v
    have h2 : (unramifiedTwist π χ hχ).representation j (φ v) = π.representation j (φ v) := by
      change (χ (GeneralLinear.determinant (j : GeneralLinear n F)) : ℂ) •
        π.representation j (φ v) = _
      rw [hJ1, one_smul]
    rw [h1, ← h2]
    exact LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' j) (φ v)
  · have h1 := DFunLike.congr_fun h0 x
    change e.symm (φ x) = 0 at h1
    have h2 := congrArg e h1
    rw [Representation.Equiv.apply_symm_apply] at h2
    exact h2.trans (map_zero e.toIntertwiningMap)

end GLSimpleTypeData

/-- **BK93 (6.2.3), last assertion.** The irreducible smooth representations of `GL_n(F)`
containing a maximal simple type form one orbit under unramified determinant twists. -/
theorem maximalSimpleTypeUnramifiedOrbit :
    MaximalSimpleTypeUnramifiedOrbitStatement.{uF, uρ, uπ, uπ'} := by
  intro F _ _ _ _ n hn ψF J ρ d hd π hπ hcont π' hπ'
  exact ⟨fun hcont' => d.exists_unramifiedTwist_equiv hd hn π hπ hcont π' hπ' hcont',
    fun ⟨χ, hχ, ⟨e⟩⟩ => d.containsType_of_equiv_unramifiedTwist π hcont π' χ hχ e⟩

end Langlands.BushnellKutzko
