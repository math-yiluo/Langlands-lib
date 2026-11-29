import Langlands.BushnellKutzko.MaximalSimpleTypeInductionStatement
import Langlands.Representation.Induction.CarayolExhaustion
import Langlands.AllField.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.Representation.Smooth.SmallRealizationProof
import Langlands.BushnellKutzko.MaximalTypeExtension
import Langlands.Representation.Induction.CompactInductionCoefficients
import Langlands.Representation.Induction.CompactInductionSupercuspidal

/-!
# Compact induction from a maximal simple type

Assembly of Bushnell–Kutzko 1993, (6.1.2) and (6.2.2), from the support criterion for compact
induction from a type (namespace `Langlands.Induction.Carayol`), the properties of the pair
`(Eˣ J, ρ)`, and supercuspidality from compactly supported coefficients, proved in this module
as `GLSimpleTypeData.isSupercuspidal_compactInduce`. The support criterion replaces
Bushnell–Kutzko's use of Carayol 1984, Proposition 1.5 and of their (6.1.2) for uniqueness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BushnellKutzko

open Langlands.Induction Langlands.Induction.Carayol

universe uF uρ uΛ uΛ' uπ uG uV

section Realization

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A finite-dimensional smooth complex representation has an equivalent bundled smooth
realization on a carrier in any prescribed universe. -/
theorem exists_smoothRep_equiv_of_finiteDimensional {V : Type uV} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (Λ₀ : Representation ℂ G V) (hΛ₀ : IsSmooth Λ₀) :
    ∃ Λ : SmoothRep.{0, uG, uΛ} ℂ G, Nonempty (Λ₀.Equiv Λ.representation) := by
  let e : V ≃ₗ[ℂ] ULift.{uΛ} (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.trans ULift.moduleEquiv.symm
  let E := transportRepresentationEquiv Λ₀ e
  exact ⟨SmoothRep.of (transportRepresentation Λ₀ e)
    (isSmooth_of_injective E.symm.toIntertwiningMap E.symm.injective hΛ₀), ⟨E⟩⟩

end Realization

namespace GLSimpleTypeData

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ψF : AddChar F ℂ}
  {J : Subgroup (GeneralLinear n F)} {ρ : SmoothRep.{0, uF, uρ} ℂ J}

/-- Irreducible smooth representations of `GL_n(F)` are admissible. -/
theorem isAdmissible_of_isIrreducible (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F)) (hπ : π.IsIrreducible) :
    IsAdmissible π.representation :=
  (AllField.CuspidalSupport.cuspidalEmbedding F (LocalFieldData.ofInstances F) n π hπ).1

/-- The representation of `Eˣ J` underlying `d.compactInduce Λ`, before induction. -/
theorem compactInduce_representation (d : GLSimpleTypeData ψF ρ)
    (Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup) :
    (d.compactInduce Λ).representation =
      compactInduced d.extensionSubgroup (universeLiftRepresentation.{uF} Λ.representation) :=
  rfl

/-- The properties of an inducing representation pass to its universe lift. -/
theorem inducing_universeLift (d : GLSimpleTypeData ψF ρ)
    {Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup} (hΛ : d.IsInducingRepresentation Λ) :
    IsSmooth (universeLiftRepresentation.{uF} Λ.representation) ∧
      (universeLiftRepresentation.{uF} Λ.representation).IsIrreducible ∧
      ∃ φ₀ : TypeMaps d.le_extensionSubgroup ρ.representation
        (universeLiftRepresentation.{uF} Λ.representation), φ₀ ≠ 0 :=
  ⟨(isSmooth_universeLift_iff _).mpr Λ.isSmooth, (isIrreducible_universeLift_iff _).mpr hΛ.1,
    exists_typeMap_of_equiv d.le_extensionSubgroup (universeLiftEquiv _) hΛ.2⟩

/-- A finite-dimensional inducing subrepresentation of `π|_{Eˣ J}` has a realization `Λ` in any
universe; `Λ` is an inducing representation, and its universe lift keeps a nonzero map to
`π`. -/
theorem exists_inducing_of_subrepresentation (d : GLSimpleTypeData ψF ρ)
    {U : Type uV} [AddCommGroup U] [Module ℂ U] {π : Representation ℂ (GeneralLinear n F) U}
    (X : Subrepresentation (π.comp d.extensionSubgroup.subtype))
    [FiniteDimensional ℂ X.toSubmodule]
    (hX : IsSmooth X.toRepresentation ∧ X.toRepresentation.IsIrreducible ∧
      (∃ φ₀ : TypeMaps d.le_extensionSubgroup ρ.representation X.toRepresentation, φ₀ ≠ 0) ∧
      ∃ T : X.toRepresentation.IntertwiningMap (π.comp d.extensionSubgroup.subtype), T ≠ 0) :
    ∃ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup, d.IsInducingRepresentation Λ ∧
      IsSmooth (universeLiftRepresentation.{uF} Λ.representation) ∧
      (universeLiftRepresentation.{uF} Λ.representation).IsIrreducible ∧
      (∃ φ₀ : TypeMaps d.le_extensionSubgroup ρ.representation
        (universeLiftRepresentation.{uF} Λ.representation), φ₀ ≠ 0) ∧
      ∃ T : (universeLiftRepresentation.{uF} Λ.representation).IntertwiningMap
        (π.comp d.extensionSubgroup.subtype), T ≠ 0 := by
  obtain ⟨Λ, ⟨E⟩⟩ : ∃ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup,
      Nonempty (X.toRepresentation.Equiv Λ.representation) :=
    exists_smoothRep_equiv_of_finiteDimensional _ hX.1
  have h := inducing_of_equiv d.le_extensionSubgroup E hX
  exact ⟨Λ, ⟨h.2.1, h.2.2.1⟩,
    inducing_of_equiv d.le_extensionSubgroup (universeLiftEquiv _) h⟩

/-- An irreducible representation of `GL_n(F)` containing the type has an inducing
subrepresentation on restriction to `Eˣ J`, realized in any universe. -/
theorem exists_inducing_of_containsType (d : GLSimpleTypeData ψF ρ) [FiniteDimensional ℂ ρ]
    (hnorm : ∀ h ∈ d.extensionSubgroup, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : ρ ≃ₗ[ℂ] ρ,
      ∀ (j : J) (w : ρ), T (ρ.representation j w) =
        ρ.representation ⟨h * j * h⁻¹, hn j j.2⟩ (T w))
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F)) (hπ : π.IsIrreducible)
    (hcont : ContainsType π ρ) :
    ∃ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup, d.IsInducingRepresentation Λ ∧
      IsSmooth (universeLiftRepresentation.{uF} Λ.representation) ∧
      (universeLiftRepresentation.{uF} Λ.representation).IsIrreducible ∧
      (∃ φ₀ : TypeMaps d.le_extensionSubgroup ρ.representation
        (universeLiftRepresentation.{uF} Λ.representation), φ₀ ≠ 0) ∧
      ∃ T : (universeLiftRepresentation.{uF} Λ.representation).IntertwiningMap
        (π.representation.comp d.extensionSubgroup.subtype), T ≠ 0 := by
  obtain ⟨φ, hφ⟩ := hcont
  obtain ⟨X, hXfin, hX⟩ := exists_inducing_subrepresentation d.le_extensionSubgroup d.isOpen
    d.isCompact_isOpen.1 ρ.isSmooth hnorm (isAdmissible_of_isIrreducible π hπ) φ hφ
  exact exists_inducing_of_subrepresentation d X hX

/-- **Assembly of BK93 (6.1.2) and (6.2.2)** from the properties of the pair `(Eˣ J, ρ)`:
`ρ` is nonzero and finite-dimensional, `Eˣ J` normalizes `(J, ρ)`, every element of
`GL_n(F)` intertwining `ρ` lies in `Eˣ J`, and compact inductions of inducing representations
that are irreducible are supercuspidal. -/
theorem maximalSimpleTypeInduction_of (d : GLSimpleTypeData ψF ρ)
    [FiniteDimensional ℂ ρ] [Nontrivial ρ]
    (hnorm : ∀ h ∈ d.extensionSubgroup, ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : ρ ≃ₗ[ℂ] ρ,
      ∀ (j : J) (w : ρ), T (ρ.representation j w) =
        ρ.representation ⟨h * j * h⁻¹, hn j j.2⟩ (T w))
    (hint : ∀ x, Intertwines ρ.representation ρ.representation x → x ∈ d.extensionSubgroup)
    (hsc : ∀ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup, d.IsInducingRepresentation Λ →
      (d.compactInduce Λ).IsIrreducible → GeneralLinear.IsSupercuspidal (d.compactInduce Λ).representation) :
    (∃ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup, d.IsInducingRepresentation Λ) ∧
      (∀ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup, d.IsInducingRepresentation Λ →
        GeneralLinear.supercuspidalProperty (d.compactInduce Λ)) ∧
      (∀ π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F),
        π.IsIrreducible → ContainsType π ρ →
        ∃ Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup, d.IsInducingRepresentation Λ ∧
          Nonempty (π.representation.Equiv (d.compactInduce Λ).representation)) ∧
      ∀ (Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup)
        (Λ' : SmoothRep.{0, uF, uΛ'} ℂ d.extensionSubgroup),
        d.IsInducingRepresentation Λ → d.IsInducingRepresentation Λ' →
        Nonempty ((d.compactInduce Λ).representation.Equiv
          (d.compactInduce Λ').representation) →
        Nonempty (Λ.representation.Equiv Λ'.representation) := by
  have hJH := d.le_extensionSubgroup
  have hH := d.isOpen_extensionSubgroup
  have hJ := d.isOpen
  have hJc := d.isCompact_isOpen.1
  have hρ := ρ.isSmooth
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Existence.
    obtain ⟨C, hC, hcont⟩ := exists_irreducible_containing hJ hJc hρ
    obtain ⟨Λ, hΛ, -⟩ := exists_inducing_of_containsType.{uF, uρ, uΛ} d hnorm C hC hcont
    exact ⟨Λ, hΛ⟩
  · -- Irreducibility and supercuspidality.
    intro Λ hΛ
    obtain ⟨hs, hi, φ₀, hφ₀⟩ := inducing_universeLift d hΛ
    have hirr : (d.compactInduce Λ).IsIrreducible :=
      isIrreducible_compactInduced hJH hH hJ hJc hρ hint hs hi
        (typeSum_surjective hJH hnorm hi φ₀ hφ₀) φ₀ hφ₀
    exact ⟨hirr, hsc Λ hΛ hirr⟩
  · -- Exhaustion.
    intro π hπ hcont
    obtain ⟨Λ, hΛ, h⟩ := exists_inducing_of_containsType.{uF, uρ, uΛ} d hnorm π hπ hcont
    obtain ⟨e⟩ := nonempty_compactInduced_equiv_of_inducing hJH hH hJ hJc hρ hnorm hint hπ h
    exact ⟨Λ, hΛ, ⟨e.symm⟩⟩
  · -- Uniqueness.
    intro Λ Λ' hΛ hΛ' ⟨e⟩
    obtain ⟨hs, hi, φ₀, hφ₀⟩ := inducing_universeLift d hΛ
    obtain ⟨-, hi', φ₀', hφ₀'⟩ := inducing_universeLift d hΛ'
    obtain ⟨E⟩ := nonempty_equiv_of_compactInduced_equiv hJH hH hJ hJc hρ hint hs hi φ₀ hφ₀
      hi' (typeSum_surjective hJH hnorm hi' φ₀' hφ₀') e
    exact ⟨(universeLiftEquiv _).trans (E.trans (universeLiftEquiv _).symm)⟩

/-- **Supercuspidality** of the compact induction of an inducing representation, for a type of
period one. The compact induction is admissible when irreducible; its coefficients have compact
support on `{g : |det g| = 1}` because `Eˣ J ∩ {g : |det g| = 1}` is compact; Harish-Chandra's
criterion then gives supercuspidality. -/
theorem isSupercuspidal_compactInduce (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1)
    (hn : 0 < n) (Λ : SmoothRep.{0, uF, uΛ} ℂ d.extensionSubgroup)
    (hirr : (d.compactInduce Λ).IsIrreducible) :
    GeneralLinear.IsSupercuspidal (d.compactInduce Λ).representation := by
  have hadm := isAdmissible_of_isIrreducible (d.compactInduce Λ) hirr
  exact GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients hn
    (d.compactInduce Λ).representation hadm fun v ℓ hℓ =>
      Induction.hasCompactSupport_determinantUnit_coefficient hn d.isOpen_extensionSubgroup
        (d.isCompact_extensionSubgroup_inter_determinantNorm hd hn)
        (universeLiftRepresentation.{uF} Λ.representation) hadm v ℓ hℓ

end GLSimpleTypeData

/-- **BK93 (6.1.2) and (6.2.2)** for maximal simple types of period one. -/
theorem maximalSimpleTypeInduction :
    MaximalSimpleTypeInductionStatement.{uF, uρ, uΛ, uΛ', uπ} := by
  intro F _ _ _ _ n hn ψF J ρ d hd
  have := d.finiteDimensional hd
  have := d.nontrivial hd
  exact d.maximalSimpleTypeInduction_of (fun h hh => d.exists_linearEquiv_conj hd hh)
    (fun x hx => d.mem_extensionSubgroup_of_intertwines hd hx)
    (fun Λ _ hirr => d.isSupercuspidal_compactInduce hd hn Λ hirr)

end Langlands.BushnellKutzko
