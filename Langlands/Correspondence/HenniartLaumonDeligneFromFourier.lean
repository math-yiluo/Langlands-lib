import Langlands.Correspondence.HenniartCloseFieldsWeilStrata
import Langlands.Correspondence.HenniartLadicWeilOrbitComparisonProof
import Langlands.Correspondence.HenniartLaumonDeligneStatement
import Langlands.Correspondence.HenniartLaumonRefinedOrbitEquiv

/-!
# The Laumon–Deligne count from Laumon's ℓ-adic rank shift

Laumon's twist-equivariant rank shift of ℓ-adic Swan strata over a Laurent-series field
gives an equivalence of refined Weil orbit strata in ranks `k + 1` and `k + s + 1` over
that field, and the close-fields comparison carries it to every p-adic field in the range
`s < (k + 1) * e`.
-/

noncomputable section

set_option autoImplicit false

universe uK uΩ uW

namespace Langlands.Henniart.LocalNumerical

open scoped ValuativeRel

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) (ι : PadicAlgCl ℓ →+* ℂ)

/-- Transport of ℓ-adic Galois classes to complex Weil classes identifies the ℓ-adic
refined stratum of rank `k + 1`, Swan exponent `s` and torsion number `f` with the complex
Weil refined stratum of the same invariants, when `ℓ` differs from the residue
characteristic. -/
def ladicWeilRefinedStratumEquiv (k s f : ℕ) :
    ladicRefinedStratum.{uK, uΩ, uW} K Ω ℓ ι k s f ≃
      weilRefinedStratum.{uK, uΩ, uW} K Ω k s f :=
  ((ladicWeilOrbitEquiv K Ω ℓ ι
      (_root_.Langlands.Henniart.ladicWeilTransport K Ω ℓ hℓ ι)).image _).trans
    (Equiv.subtypeEquivRight (Set.ext_iff.mp (ladicWeilOrbitEquiv_image_refinedStratum K Ω ℓ ι
      (_root_.Langlands.Henniart.ladicWeilTransport K Ω ℓ hℓ ι) k s f)))

variable {r r' s : ℕ}
  (Φ : {a : IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ r.succPNat //
      LadicHasSwan K Ω ℓ ι a s} ≃
    {b : IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ r'.succPNat //
      LadicHasSwan K Ω ℓ ι b s})
  (hΦ : ∀ (χ : ladicUnramifiedCharacters K Ω ℓ) (a : {a // LadicHasSwan K Ω ℓ ι a s}),
    ∃ ha : LadicHasSwan K Ω ℓ ι (ladicUnramifiedTwist K Ω ℓ r χ a.val) s,
      (Φ ⟨ladicUnramifiedTwist K Ω ℓ r χ a.val, ha⟩).val =
        ladicUnramifiedTwist K Ω ℓ r' χ (Φ a).val)

/-- A twist-equivariant bijection of ℓ-adic classes of fixed Swan exponent `s` between
ranks `r + 1` and `r' + 1` gives an equivalence of the complex Weil refined strata of
those ranks at every torsion number, when `ℓ` differs from the residue characteristic. -/
def weilRefinedStratumEquivOfLadicTwistEquiv (f : ℕ) :
    weilRefinedStratum.{uK, uΩ, uW} K Ω r s f ≃
      weilRefinedStratum.{uK, uΩ, uW} K Ω r' s f :=
  (ladicWeilRefinedStratumEquiv K Ω ℓ hℓ ι r s f).symm.trans
    ((ladicRefinedStratumEquiv K Ω ℓ ι Φ hΦ f).trans
      (ladicWeilRefinedStratumEquiv K Ω ℓ hℓ ι r' s f))

end Langlands.Henniart.LocalNumerical

namespace Langlands.Henniart

open LocalNumerical
open scoped ValuativeRel
open Weil.Local (localResidueField)

attribute [local instance] LocalField.Laurent.valuativeRel

universe u v

/-- Laumon's twist-equivariant rank shift gives an equivalence of the refined Weil strata
of ranks `k + 1` and `k + s + 1` over a Laurent-series field, at every positive Swan
exponent `s` and every torsion number `f`. -/
theorem nonempty_laurentWeilRefinedStratumShiftEquiv
    (hFourier : LaumonLadicTwistBijectionStatement.{u, v})
    (𝓀 : Type u) [Field 𝓀] [Finite 𝓀] (k s f : ℕ) (hs : 1 ≤ s) :
    Nonempty
      (LocalNumerical.weilRefinedStratum.{u, u, v} (LaurentSeries 𝓀)
          (SeparableClosure (LaurentSeries 𝓀)) k s f ≃
        LocalNumerical.weilRefinedStratum.{u, u, v} (LaurentSeries 𝓀)
          (SeparableClosure (LaurentSeries 𝓀)) (k + s) s f) := by
  obtain ⟨ℓ, hlarger, hp⟩ := Nat.exists_infinite_primes (ringChar 𝓀 + 1)
  let : Fact ℓ.Prime := ⟨hp⟩
  have hk : (ℓ : 𝓀) ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀) hp).mp
      ((CharP.cast_eq_zero_iff 𝓀 (ringChar 𝓀) ℓ).mp h)
    omega
  let ι := (GaloisRepresentation.padicAlgClComplexEquiv ℓ).toRingHom
  have hX : (ℓ : 𝓀[LaurentSeries 𝓀]) ≠ 0 := by
    intro h
    apply hk
    simpa only [map_natCast, map_zero] using congrArg (LocalField.Laurent.residueEquiv 𝓀) h
  obtain ⟨Φ, hΦ⟩ := hFourier 𝓀 ℓ hk ι k s hs
  exact ⟨weilRefinedStratumEquivOfLadicTwistEquiv (LaurentSeries 𝓀)
    (SeparableClosure (LaurentSeries 𝓀)) ℓ hX ι Φ hΦ f⟩

/-- An equivalence of the refined Weil strata of ranks `k + 1` and `k + s + 1` over a
Laurent-series field, chosen from Laumon's twist-equivariant rank shift. -/
def laurentWeilRefinedStratumShiftEquiv
    (hFourier : LaumonLadicTwistBijectionStatement.{u, v})
    (𝓀 : Type u) [Field 𝓀] [Finite 𝓀] (k s f : ℕ) (hs : 1 ≤ s) :
    LocalNumerical.weilRefinedStratum.{u, u, v} (LaurentSeries 𝓀)
        (SeparableClosure (LaurentSeries 𝓀)) k s f ≃
      LocalNumerical.weilRefinedStratum.{u, u, v} (LaurentSeries 𝓀)
        (SeparableClosure (LaurentSeries 𝓀)) (k + s) s f :=
  (nonempty_laurentWeilRefinedStratumShiftEquiv hFourier 𝓀 k s f hs).some

/-- Laumon's twist-equivariant rank shift of ℓ-adic Swan strata implies his numerical
statement: over a Laurent-series field the refined Weil strata of ranks `d + 1` and
`d + s + 1` have the same extended cardinality. -/
theorem laumonNumerical_of_ladicTwistBijection
    (hFourier : LaumonLadicTwistBijectionStatement.{u, v}) :
    LaumonNumericalStatement.{u, v} := by
  intro 𝓀 _ _ d s f X Ω hs _
  exact Set.encard_congr (laurentWeilRefinedStratumShiftEquiv hFourier 𝓀 d s f hs)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The close-fields range is stable under the rank shift: `s < (k + 1) * e` implies
`s < (k + s + 1) * e`. -/
theorem lt_shift_mul_ramificationIndex {k s : ℕ}
    (hsmall : s < (k + 1) * F.canonicalTopologicalData.ramificationIndex) :
    s < (k + s + 1) * F.canonicalTopologicalData.ramificationIndex :=
  hsmall.trans_le (Nat.mul_le_mul_right _ (by omega))

/-- Over a p-adic field with absolute ramification index `e`, the refined Weil strata of
ranks `k + 1` and `k + s + 1` with Swan exponent `1 ≤ s < (k + 1) * e` and torsion number
`f` are equivalent: the close-fields equivalences in both ranks carry over the rank shift
of the Laurent-series field over the residue field. -/
def padicWeilRefinedStratumShiftEquiv
    (hFourier : LaumonLadicTwistBijectionStatement.{u, v}) (k s f : ℕ) (hs : 1 ≤ s)
    (hsmall : s < (k + 1) * F.canonicalTopologicalData.ramificationIndex) :
    Numerical.weilRefinedStratum.{u, v} F k s f ≃
      Numerical.weilRefinedStratum.{u, v} F (k + s) s f :=
  (closeFieldsWeilRefinedStratumEquiv F k s f hsmall).trans
    ((laurentWeilRefinedStratumShiftEquiv hFourier (localResidueField F) k s f hs).trans
      (closeFieldsWeilRefinedStratumEquiv F (k + s) s f
        (lt_shift_mul_ramificationIndex F hsmall)).symm)

/-- The refined Weil strata of ranks `k + 1` and `k + s + 1` over a p-adic field have the
same extended cardinality at every torsion number, for `1 ≤ s < (k + 1) * e`. -/
theorem padicWeilRefinedStratum_encard_shift
    (hFourier : LaumonLadicTwistBijectionStatement.{u, v}) (k s f : ℕ) (hs : 1 ≤ s)
    (hsmall : s < (k + 1) * F.canonicalTopologicalData.ramificationIndex) :
    (Numerical.weilRefinedStratum.{u, v} F k s f).encard =
      (Numerical.weilRefinedStratum.{u, v} F (k + s) s f).encard :=
  Set.encard_congr (padicWeilRefinedStratumShiftEquiv F hFourier k s f hs hsmall)

/-- Laumon's numerical statement over Laurent-series fields implies the Laumon–Deligne
count over p-adic fields: the close-fields count comparison in ranks `k + 1` and
`k + s + 1` carries the equal-characteristic rank shift at torsion number one. -/
theorem laumonDeligneCount_of_laumonNumerical (hLaumon : LaumonNumericalStatement.{u, v}) :
    LaumonDeligneCountStatement.{u, v} := by
  intro p _ K k s hs hsmall
  have hShift := hLaumon (localResidueField K) k s 1 hs (one_dvd _)
  exact (closeFieldsWeilTwistIrreducibleCount K k s hsmall).trans
    (hShift.trans (closeFieldsWeilTwistIrreducibleCount K (k + s) s
      (lt_shift_mul_ramificationIndex K hsmall)).symm)

/-- Laumon's twist-equivariant rank shift of ℓ-adic Swan strata implies the
Laumon–Deligne count over every p-adic field. -/
theorem laumonDeligneCount_of_ladicTwistBijection
    (hFourier : LaumonLadicTwistBijectionStatement.{u, v}) :
    LaumonDeligneCountStatement.{u, v} :=
  laumonDeligneCount_of_laumonNumerical (laumonNumerical_of_ladicTwistBijection hFourier)

end Langlands.Henniart
