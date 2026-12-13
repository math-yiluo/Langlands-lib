import Langlands.Covering.KazhdanPatterson.KPSatakeExpansion
import Langlands.TraceFormula.InducedSphericalCharacters
import Langlands.Representation.Hecke.UnitaryCornerCharacter

/-! # Bounds for the spherical characters in the KP comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.Automorphic
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified Langlands.TraceFormula
open PairedHecke

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} {r : ℕ}

local instance (F : PadicField.{0} p) (r : ℕ) : IsInvInvariant (sphericalHaar F r) :=
  sphericalHaar_isInvInvariant F r

local instance (F : PadicField.{0} p) (r : ℕ) : IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

/-- The parameter occurs on a unitarizable spherical representation. -/
def KPUnitarySatakeParameter (F : PadicField.{0} p) {r : ℕ} (u : Eigenvalues (r + 1)) : Prop :=
  ∃ A : AutomorphicObject.{0, 0} F r.succPNat, IsUnitarizable A.obj.representation ∧
    HasSphericalHeckeSpectrum F A u

private theorem coeff_bound {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ) (x : V) (g : G) :
    ‖b.inner x (ρ g x)‖ ≤ ‖b.inner x x‖ := by
  have h : ‖b.inner x (ρ g x)‖ * ‖b.inner (ρ g x) x‖ ≤
      (b.inner x x).re * (b.inner (ρ g x) (ρ g x)).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (c := b.toInnerProductCore.toCore) x (ρ g x)
  rw [← b.conj_inner_symm (ρ g x) x, Complex.norm_conj, b.invariant, ← sq, ← sq] at h
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans (Complex.abs_re_le_norm _))

set_option maxHeartbeats 1500000 in
/-- The Haar integral of the absolute value bounds every unitary Satake value.
Inversion and conjugation realize the adjoint for the same family. -/
theorem KPUnitarySatakeParameter.bound_star {u : Eigenvalues (r + 1)}
    (hu : KPUnitarySatakeParameter F u) {χ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ}
    (hχ : IsSatakeCharacter F r u χ) (f : SphericalHeckeAlgebra F r) :
    ‖χ f‖ ≤ (∫ g, ‖f g‖ ∂sphericalHaar F r) ∧ χ (star f) = starRingEnd ℂ (χ f) := by
  obtain ⟨A, hA, hs⟩ := hu
  constructor
  · obtain ⟨b⟩ := hA
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hs.1
    let a : fixedVectors A.obj.representation (sphericalSubgroup F r) := ⟨v, hv⟩
    obtain ⟨ω, hω, hact⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hs
    rw [hω.unique hχ] at hact
    have he : corner F A.obj.representation A.obj.isSmooth f a = χ f • a :=
      DFunLike.congr_fun (hact f) a
    have hi := functional_corner F A.obj.representation A.obj.isSmooth f a (formRight b v)
    rw [he, Submodule.coe_smul, map_smul, smul_eq_mul, formRight_apply] at hi
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (inner_self_ne_zero b hv0))
    change ‖χ f‖ * ‖b.inner v (a.val)‖ ≤ _
    rw [← norm_mul, hi, ← integral_mul_const]
    refine norm_integral_le_of_norm_le
      ((Hecke.corner_integrable _ _ _ f).norm.mul_const _) (Filter.Eventually.of_forall ?_)
    intro g
    rw [norm_mul, formRight_apply]
    exact mul_le_mul_of_nonneg_left (coeff_bound b v g) (norm_nonneg _)
  · apply (isSatakeCharacter_adjoint_iff hχ).mpr _ f
    have h := conjSpectrum_eq_map_inv_of_hasSphericalHeckeSpectrum F A hA hs
    calc
      conjSpectrum (u.map Inv.inv) = (conjSpectrum u).map Inv.inv := by
        simp only [conjSpectrum, Sym.map_map, Function.comp_def, map_inv]
      _ = u := by
        rw [h]
        simp [Sym.map_map]

set_option maxHeartbeats 1500000 in
/-- Sums given on all Satake realizations of the unitary spectra suffice for
comparison. The uniform bounds and the conjugate tests follow from unitarity. -/
theorem KPSatakeExpansion.of_unitarizable
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {V : Finset (FinitePlace K)} {q : {v // v ∉ V} → ℕ} [∀ w, Fact (q w).Prime]
    {E : ∀ w, PadicField.{0} (q w)} {X J : Type}
    {b : X → ℂ} {l : IsobaricData K → ℂ} {A : Type*}
    {C : A → PositiveRankCuspidalClass K}
    {a : A → {v // v ∉ V} → Eigenvalues (r + 1)} {L : A → X → Prop}
    (d : J → ℂ)
    (u : (X ⊕ J) ⊕ IsobaricData K → {v // v ∉ V} → Eigenvalues (r + 1))
    (hu : ∀ k w, KPUnitarySatakeParameter (E w) (u k w))
    (hl : ∀ i, u (.inr (IsobaricData.ofCuspidal (C i))) = a i)
    (hf : ∀ i x, L i x → u (.inl (.inl x)) = a i)
    (hg : ∀ i x, b x ≠ 0 → u (.inl (.inl x)) = a i → L i x)
    (hj : ∀ j, d j ≠ 0 → ∃ D : IsobaricData K, Multiset.card D ≠ 1 ∧
      KPHasIsobaricParameters (V := V) D (u (.inl (.inr j))))
    (hd : ∀ D, l D ≠ 0 → KPHasIsobaricParameters (V := V) D (u (.inr D)))
    (hsum : ∀ χ : (X ⊕ J) ⊕ IsobaricData K → ∀ w, SphericalHeckeAlgebra (E w) r →ₐ[ℂ] ℂ,
      (∀ k w, IsSatakeCharacter (E w) r (u k w) (χ k w)) →
      ∀ (T : Finset {v // v ∉ V}) (h : ∀ w, SphericalHeckeAlgebra (E w) r), ∃ z : ℂ,
        HasSum (fun k => Sum.elim b d k * ∏ w ∈ T, χ (.inl k) w (h w)) z ∧
        HasSum (fun D => l D * ∏ w ∈ T, χ (.inr D) w (h w)) z) :
    KPSatakeExpansion V r E b l C a L := by
  classical
  have hex (k : (X ⊕ J) ⊕ IsobaricData K) (w : {v // v ∉ V}) :
      ∃ χ : SphericalHeckeAlgebra (E w) r →ₐ[ℂ] ℂ, IsSatakeCharacter (E w) r (u k w) χ := by
    obtain ⟨_, _, hs⟩ := hu k w
    obtain ⟨χ, hχ, -⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hs
    exact ⟨χ, hχ⟩
  choose χ hχ using hex
  refine ⟨J, d, u, χ, hχ, hl, hf, hg, hj, hd, ?_, ?_, hsum χ hχ⟩
  · intro w f
    exact ⟨_, fun k => ((hu k w).bound_star (hχ k w) f).1⟩
  · intro w f
    exact ⟨star f, fun k => ((hu k w).bound_star (hχ k w) f).2⟩

end Langlands.KazhdanPatterson
