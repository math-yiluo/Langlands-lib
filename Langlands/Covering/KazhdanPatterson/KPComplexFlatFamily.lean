import Langlands.Covering.KazhdanPatterson.KPComplexSimpleLineFamily
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension

/-!
# Flat families of the principal series of `GL_r(ℂ)`

Facts about the flat families `IsKPComplexFlatFamily k F` of the module
`KPComplexJacquetFunctionalEquationStatement`:

* a function of the principal series of `(k, s)` is determined by its restriction to `U(r)`
  (`eq_of_eqOn_unitaryGroup`), hence a flat family is determined by any one of its members
  (`IsKPComplexFlatFamily.eq_of_apply_eq`);
* every `U(r)`-finite function `f` of the principal series of `(k, s₀)` is the member at `s₀` of the
  flat family `kpComplexFlatExtension f`, whose members are all `U(r)`-finite
  (`isKPComplexFlatFamily_flatExtension`, `kpComplexFlatExtension_apply_self`,
  `kpComplexFlatExtension_mem`);
* if one member of a flat family is `U(r)`-finite, all are (`SimpleLineFamily.mem_kFinite`);
* the flat families for `k` form a subspace (`kpComplexFlatFamilies`).

The extension is the explicit extension `ComplexPrincipalSeriesExtension.extension` of
`U(n)`-finite functions on `U(n)`, applied to the restriction of `f` to `U(r)`.
-/

noncomputable section

open scoped Manifold Matrix.Norms.Operator

set_option autoImplicit false

-- The charts on units need reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (Iwasawa.diagonalUnits)
open Langlands.Archimedean.ComplexGramFormula (phaseUnit phaseUnit_val norm_phaseUnit)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseMatrix extension)

variable {r : ℕ}

/-- The exponents `e_l = s_l` for `l < r` and `e_l = 0` for `l ≥ r` of the characters
`kpComplexCharacterFamily k s`. -/
def kpComplexCharacterExponent (s : Fin r → ℂ) (l : ℕ) : ℂ :=
  if h : l < r then s ⟨l, h⟩ else 0

/-- `χ_l(z) = χ_l(z/|z|) · |z|_ℂ^{e_l}` for the characters `χ = kpComplexCharacterFamily k s`. -/
theorem kpComplexCharacterFamily_eq_phase (k : Fin r → ℤ) (s : Fin r → ℂ) (l : ℕ) (z : ℂˣ) :
    kpComplexCharacterFamily k s l z =
      kpComplexCharacterFamily k s l (phaseUnit z) *
        ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ kpComplexCharacterExponent s l := by
  unfold kpComplexCharacterFamily kpComplexCharacterExponent
  split_ifs with h
  · unfold kpComplexCharacter
    rw [norm_phaseUnit, phaseUnit_val]
    simp
  · simp

/-- The value of `principalSeriesCharacter` at phases does not depend on `s`. -/
theorem principalSeriesCharacter_phase (k : Fin r → ℤ) (s s' : Fin r → ℂ) (a : Fin r → ℂˣ) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) (fun i => phaseUnit (a i)) =
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s') (fun i => phaseUnit (a i)) := by
  unfold principalSeriesCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  have hi : (i : ℕ) < r := i.2
  simp only [kpComplexCharacterFamily, hi, ↓reduceDIte, kpComplexCharacter, norm_phaseUnit]
  simp

theorem continuous_unitary_toUnits :
    Continuous (Unitary.toUnits : Matrix.unitaryGroup (Fin r) ℂ → Langlands.GeneralLinear r ℂ) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val, (continuous_star.comp continuous_subtype_val).congr fun _ => rfl⟩

theorem toUnits_phaseMatrix (a : Fin r → ℂˣ) :
    (Unitary.toUnits (phaseMatrix a) : Langlands.GeneralLinear r ℂ) =
      Iwasawa.diagonalUnits (fun i => phaseUnit (a i)) :=
  Units.ext rfl

theorem toUnits_mem_unitaryCompact (κ : Matrix.unitaryGroup (Fin r) ℂ) :
    (Unitary.toUnits κ : Langlands.GeneralLinear r ℂ) ∈ unitaryCompact ℂ r :=
  κ.2

theorem eq_toUnits_of_mem_unitaryCompact {x : Langlands.GeneralLinear r ℂ}
    (hx : x ∈ unitaryCompact ℂ r) :
    x = Unitary.toUnits (⟨(x : Matrix (Fin r) (Fin r) ℂ), hx⟩ : Matrix.unitaryGroup (Fin r) ℂ) :=
  Units.ext rfl

section Restriction

variable {χ : ℕ → ℂˣ → ℂ} {f : Langlands.GeneralLinear r ℂ → ℂ}

/-- A function of the principal series is determined by its values on `U(r)`. -/
theorem eq_of_eqOn_unitaryGroup {g : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r χ) (hg : g ∈ principalSeries ℂ r χ)
    (h : ∀ κ : Matrix.unitaryGroup (Fin r) ℂ, f (Unitary.toUnits κ) = g (Unitary.toUnits κ)) :
    f = g :=
  ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary hf hg fun x hx => by
    rw [eq_toUnits_of_mem_unitaryCompact hx]
    exact h _

theorem continuous_restriction (hf : f ∈ principalSeries ℂ r χ) :
    Continuous (fun κ : Matrix.unitaryGroup (Fin r) ℂ => f (Unitary.toUnits κ)) :=
  hf.1.continuous.comp continuous_unitary_toUnits

theorem finiteDimensional_restriction_translates
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r χ) (unitaryCompact ℂ r)) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin r) ℂ =>
      fun x => f (Unitary.toUnits (x * k)))) := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact ℂ r =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ)
        (k : Langlands.GeneralLinear r ℂ) f)) :=
    (mem_kFiniteVectors_iff _ _ _).mp (Submodule.mem_inf.mp hf).2
  let R := LinearMap.funLeft ℂ ℂ
    (Unitary.toUnits : Matrix.unitaryGroup (Fin r) ℂ → Langlands.GeneralLinear r ℂ)
  have hle : Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin r) ℂ =>
      fun x => f (Unitary.toUnits (x * k))) ≤
      (Submodule.span ℂ (Set.range fun k : unitaryCompact ℂ r =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ)
          (k : Langlands.GeneralLinear r ℂ) f)).map R := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨⟨Unitary.toUnits k, k.2⟩, rfl⟩, ?_⟩
    funext x
    change f (Unitary.toUnits x * Unitary.toUnits k) = f (Unitary.toUnits (x * k))
    rw [map_mul]
  exact Submodule.finiteDimensional_of_le hle

theorem restriction_phase (hf : f ∈ principalSeries ℂ r χ) (a : Fin r → ℂˣ)
    (κ : Matrix.unitaryGroup (Fin r) ℂ) :
    f (Unitary.toUnits (phaseMatrix a * κ)) =
      principalSeriesCharacter ℂ r χ (fun i => phaseUnit (a i)) * f (Unitary.toUnits κ) := by
  have h := hf.2 (fun i => phaseUnit (a i)) 1 (Unitary.toUnits κ)
  rw [map_mul, toUnits_phaseMatrix]
  simpa using h

end Restriction

/-- The flat family through a function `f`: at `s` it is the extension, with the exponents of
the principal series of `(k, s)`, of the restriction of `f` to `U(r)`. -/
def kpComplexFlatExtension (f : Langlands.GeneralLinear r ℂ → ℂ) (s : Fin r → ℂ) :
    Langlands.GeneralLinear r ℂ → ℂ :=
  extension (GramFormula.shiftedExponent r (kpComplexCharacterExponent s))
    (fun κ => f (Unitary.toUnits κ))

theorem kpComplexFlatExtension_unitary (f : Langlands.GeneralLinear r ℂ → ℂ) (s : Fin r → ℂ)
    (κ : Matrix.unitaryGroup (Fin r) ℂ) :
    kpComplexFlatExtension f s (Unitary.toUnits κ) = f (Unitary.toUnits κ) :=
  ComplexPrincipalSeriesExtension.extension_unitary _ _ κ

section Extension

variable {k : Fin r → ℤ} {s₀ : Fin r → ℂ} {f : Langlands.GeneralLinear r ℂ → ℂ}

theorem kpComplexFlatExtension_mem
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s₀))
      (unitaryCompact ℂ r)) (s : Fin r → ℂ) :
    kpComplexFlatExtension f s ∈
      kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s)) (unitaryCompact ℂ r) := by
  have hps := (Submodule.mem_inf.mp hf).1
  exact ComplexPrincipalSeriesExtension.extension_mem_kFiniteFunctions (kpComplexCharacterExponent s)
    (kpComplexCharacterFamily_eq_phase k s) (continuous_restriction hps)
    (finiteDimensional_restriction_translates hf)
    (fun a κ => by
      rw [principalSeriesCharacter_phase k s s₀]
      exact restriction_phase hps a κ)

theorem isKPComplexFlatFamily_flatExtension
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s₀))
      (unitaryCompact ℂ r)) :
    IsKPComplexFlatFamily k (kpComplexFlatExtension f) := by
  refine ⟨fun s => (Submodule.mem_inf.mp (kpComplexFlatExtension_mem hf s)).1,
    fun s s' x hx => ?_⟩
  rw [eq_toUnits_of_mem_unitaryCompact hx, kpComplexFlatExtension_unitary,
    kpComplexFlatExtension_unitary]

theorem kpComplexFlatExtension_apply_self
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s₀))
      (unitaryCompact ℂ r)) :
    kpComplexFlatExtension f s₀ = f :=
  eq_of_eqOn_unitaryGroup (Submodule.mem_inf.mp (kpComplexFlatExtension_mem hf s₀)).1
    (Submodule.mem_inf.mp hf).1 fun κ => kpComplexFlatExtension_unitary f s₀ κ

end Extension

namespace IsKPComplexFlatFamily

variable {k : Fin r → ℤ} {F G : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ}

/-- Two flat families with one common member are equal. -/
theorem eq_of_apply_eq (hF : IsKPComplexFlatFamily k F) (hG : IsKPComplexFlatFamily k G)
    {s₀ : Fin r → ℂ} (h : F s₀ = G s₀) : F = G := by
  funext s
  refine eq_of_eqOn_unitaryGroup (hF.1 s) (hG.1 s) fun κ => ?_
  rw [hF.2 s s₀ _ (toUnits_mem_unitaryCompact κ), hG.2 s s₀ _ (toUnits_mem_unitaryCompact κ), h]

end IsKPComplexFlatFamily

/-- The flat families for `k`, a subspace of the functions `ℂ^r → (GL_r(ℂ) → ℂ)`. -/
def kpComplexFlatFamilies (k : Fin r → ℤ) :
    Submodule ℂ ((Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ) where
  carrier := {F | IsKPComplexFlatFamily k F}
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ _ _ => rfl⟩
  add_mem' {F G} hF hG := ⟨fun s => add_mem (hF.1 s) (hG.1 s), fun s s' x hx => by
    simp only [Pi.add_apply]
    rw [hF.2 s s' x hx, hG.2 s s' x hx]⟩
  smul_mem' c F hF := ⟨fun s => Submodule.smul_mem _ c (hF.1 s), fun s s' x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hF.2 s s' x hx]⟩

theorem mem_kpComplexFlatFamilies {k : Fin r → ℤ}
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} :
    F ∈ kpComplexFlatFamilies k ↔ IsKPComplexFlatFamily k F :=
  Iff.rfl

end Langlands.KazhdanPatterson
