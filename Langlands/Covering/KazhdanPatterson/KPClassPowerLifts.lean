import Langlands.Covering.KazhdanPatterson.KPRegularSheet
import Langlands.Representation.Hecke.ClassPowerSeparation
import Langlands.JacquetLanglands.RegularLargePowers
import Langlands.BaseChange.RegularOrbitParameters

/-! # Invariant power tests on the good regular locus -/

namespace Langlands.KazhdanPatterson

open Function Set BaseChange JacquetLanglands Shimura.LevelHecke
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

/-- The good lifts of regular semisimple matrices. -/
def goodRegularLocus {F E : Type*} [Field F] [Group E] {r : ℕ}
    (π : E →* GeneralLinear r F) : Set E :=
  {x | IsGoodCoverElement π x ∧ IsRegularSemisimple (π x)}

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

private theorem mapsTo_goodRegularLocus {E : Type*} [Group E] (π : E →* GeneralLinear r F)
    {p : ℕ} [Fact p.Prime] (hp : glPowerBound F r < p) (j : ℕ) :
    MapsTo (fun x => x ^ (p ^ j)) (goodRegularLocus π) (goodRegularLocus π) := by
  rintro x ⟨hg, hr⟩
  refine ⟨?_, by rw [map_pow]; exact regular_large_pow hp _ hr j⟩
  intro a ha
  apply Commute.pow_right _ _
  apply hg
  apply mul_inv_eq_iff_eq_mul.mp
  apply gl_injective_large_pow hp j
  change (π a * π x * (π a)⁻¹) ^ (p ^ j) = (π x) ^ (p ^ j)
  rw [conj_pow, ← map_pow, ha.eq, mul_inv_cancel_right]

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "π" => projection σ

private theorem coeff_preimage_clopen {B : Set (Fin r → F)} (hb : IsClopen B) :
    letI := D.topology
    ClassClopen ((coefficients ∘ π) ⁻¹' B) := by
  let := D.topology
  refine ⟨hb.preimage (continuous_coefficients.comp D.continuous_projection), ?_⟩
  intro a x
  have he : coefficients (π (a * x * a⁻¹)) = coefficients (π x) := by
    simpa only [map_mul, map_inv, inv_inv] using coefficients_conj (π a)⁻¹ (π x)
  simp only [mem_preimage, comp_apply, he]

variable [CharZero F]

theorem goodRegularLocus_hasClassSeparation (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    HasClassSeparation (goodRegularLocus π) := by
  let := D.topology
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  rintro x ⟨hx, hreg⟩
  obtain ⟨U, hu, hxu⟩ := exists_invariantSheet σ D hr hn x hx hreg
  have hu' : ClassClopen U := ⟨hu.clopen, hu.inv⟩
  constructor
  · obtain ⟨B, hb, hxb, hsub⟩ :=
      exists_isClopen_mem_of_isOpen (isOpen_separable_polynomialOfCoefficients (F := F) r)
        ((isRegularSemisimple_iff_separable_coefficients (π x)).mp hreg)
    exact ⟨_, hu'.inter (coeff_preimage_clopen σ D hb), ⟨hxu, hxb⟩,
      fun y hy => ⟨hu.good hy.1, (isRegularSemisimple_iff_separable_coefficients (π y)).mpr
        (hsub hy.2)⟩⟩
  · intro y hxy
    by_cases he : coefficients (π x) = coefficients (π y)
    · refine ⟨U, hu', hxu, fun hy => hxy ?_⟩
      obtain ⟨a, ha⟩ := exists_conj_of_regular_coefficients_eq hreg he
      obtain ⟨b, rfl⟩ := projection_surjective σ a
      exact isConj_iff.mpr ⟨b⁻¹, hu.inj ((hu.inv b⁻¹ x).mpr hxu) hy
        (by rw [inv_inv, map_mul, map_mul, map_inv, ha])⟩
    · obtain ⟨B, hb, hxb, hsub⟩ := exists_isClopen_mem_of_isOpen
        (isClosed_singleton (X := Fin r → F) (x := coefficients (π y))).isOpen_compl he
      exact ⟨_, coeff_preimage_clopen σ D hb, hxb, fun hy => hsub hy rfl⟩

/-- On any prescribed compact set the indicator can be read from powers of
any sufficiently large prime by a locally constant class function. -/
theorem goodRegularLocus_powerLifts (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ {V : Set σ.Extension}, ClassClopen V → V ⊆ goodRegularLocus π →
      HasClassPowerLifts (V.indicator (1 : σ.Extension → ℤ)) := by
  let := D.topology
  have := D.isTopologicalGroup
  intro V hv hsub
  apply (goodRegularLocus_hasClassSeparation σ D hr hn).powerLifts hv hsub
    (max (glPowerBound F r) n)
  intro p h hp j
  obtain ⟨hb, hnp⟩ := max_lt_iff.mp h
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn0 hnp)
  exact ⟨cover_injective_large_pow π σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) hb hcop j,
    mapsTo_goodRegularLocus π hb j⟩

end Langlands.KazhdanPatterson
