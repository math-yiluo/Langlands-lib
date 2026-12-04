import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityStatement
import Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingStatement
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction

/-!
# Regular nonvanishing of `κ`-twisted traces from local integrability

For a nonarchimedean local field `F` of characteristic zero, a character `κ` of `F^×`, an
irreducible admissible representation `π` of `GL_n(F)` and a nonzero intertwiner `A` from
`(κ ∘ det) ⊗ π` to `π`, the twisted trace `φ ↦ tr(π(φ) ∘ A)` is nonzero on some Schwartz–Bruhat
function supported in the regular semisimple set, provided the twisted character is represented
by a locally integrable function that is locally constant near regular semisimple elements:
`KappaTwistedTraceRegularNonvanishingFromLocalIntegrabilityStatement` states that
`KappaTwistedCharacterLocalIntegrabilityStatement` implies
`KappaTwistedTraceRegularNonvanishingStatement`, and
`kappaTwistedTraceRegularNonvanishingFromLocalIntegrability` proves it (Henniart–Lemaire 2010,
2.7 and 4.10).

The generic lemma `exists_twistedDistribution_eq_one_of_scalar_twist` shows that on a locally
profinite group the twisted trace of an irreducible admissible representation, twisted by a
nonzero operator that intertwines the representation with its product by a scalar function,
takes the value `1` on some test function. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u uG uV

section Generic

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Let `ρ` be an irreducible admissible representation of a locally profinite group `G` and
`A ≠ 0` an endomorphism of its space with `ρ(g) ∘ A = c(g) · (A ∘ ρ(g))` for a function
`c : G → ℂ`. Then the twisted trace `φ ↦ tr(ρ(φ) ∘ A)` takes the value `1` on some test
function. The function is found in the Hecke corner of a compact open subgroup `K` that fixes a
vector `v` and `A v ≠ 0`: then `c = 1` on `K`, `A` preserves the `K`-fixed vectors, and
Burnside's theorem realizes a rank-one operator on them by the corner. -/
theorem exists_twistedDistribution_eq_one_of_scalar_twist (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (A : Module.End ℂ V) (hA : A ≠ 0) (c : G → ℂ)
    (hc : ∀ g, ρ g ∘ₗ A = c g • (A ∘ₗ ρ g)) :
    ∃ φ : SchwartzBruhat G, twistedDistribution μ ρ hρ A φ = 1 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (LinearMap.ext h)
  obtain ⟨U₁, hU₁⟩ := hρ.1 v
  obtain ⟨U₂, hU₂⟩ := hρ.1 (A v)
  obtain ⟨K, hKU, hK, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ (U₁ ⊓ U₂)
  have hK₁ : K ≤ U₁ := hKU.trans inf_le_left
  have hK₂ : K ≤ U₂ := hKU.trans inf_le_right
  have hcK : ∀ k ∈ K, c k = 1 := by
    intro k hk
    have h1 : ρ k v = v := hU₁ ⟨k, hK₁ hk⟩
    have h2 : ρ k (A v) = A v := hU₂ ⟨k, hK₂ hk⟩
    have h := LinearMap.congr_fun (hc k) v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, h1, h2] at h
    have h0 : (c k - 1) • A v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    rcases smul_eq_zero.1 h0 with h' | h'
    · exact sub_eq_zero.1 h'
    · exact absurd h' hv
  have hvK : v ∈ fixedVectors ρ K.toSubgroup := fun k => hU₁ ⟨k.1, hK₁ k.2⟩
  have hTK : ∀ w ∈ fixedVectors ρ K.toSubgroup, A w ∈ fixedVectors ρ K.toSubgroup := by
    intro w hw k
    change ρ k (A w) = A w
    have h := LinearMap.congr_fun (hc k) w
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hcK k k.2,
      one_smul] at h
    rw [h]
    exact congrArg A (hw k)
  have : FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K
  let M := fixedVectors ρ K.toSubgroup
  let C := Hecke.HeckeAlgebra.Corner μ K hK
  let _ : Module C M := Hecke.cornerModule μ ρ hρ.1 K hK
  have _ : IsScalarTower ℂ C M := Hecke.cornerModule_isScalarTower μ ρ hρ.1 K hK
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  have _ : IsSimpleModule C M := by
    apply CompactCoefficientClass.isSimpleModule_fixedVectors μ ρ hρ.1 K hK hirr
    intro h
    exact hv0 ((Submodule.mem_bot ℂ).mp (h ▸ hvK))
  let A' : Module.End ℂ M := A.restrict hTK
  let v' : M := ⟨v, hvK⟩
  have hAv' : A' v' ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hAv'
  obtain ⟨e, he⟩ :=
    RankOneGraded.exists_forall_eq_smul_of_isSimpleModule (A := C) (ℓ.smulRight v')
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK e), ?_⟩
  rw [twistedDistribution_corner_of_preserves_fixedVectors μ ρ hρ A K hK hTK]
  have hact : Hecke.cornerAction μ ρ hρ.1 K hK e ∘ₗ A.restrict hTK =
      (ℓ ∘ₗ A').smulRight v' :=
    LinearMap.ext fun x => (he (A' x)).symm
  rw [hact, LinearMap.trace_smulRight]
  exact hℓ

end Generic

/-- Local integrability of `κ`-twisted characters, with local constancy near regular semisimple
elements, implies that `κ`-twisted traces are detected by regularly supported test functions
(Henniart–Lemaire 2010, 2.7, printed pp. 50–51, and 4.10, printed p. 77). The two universe
parameters of the premise and of the conclusion agree. -/
def KappaTwistedTraceRegularNonvanishingFromLocalIntegrabilityStatement : Prop :=
  KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV} →
    KappaTwistedTraceRegularNonvanishingStatement.{u, uV}

/-- Proof of `KappaTwistedTraceRegularNonvanishingFromLocalIntegrabilityStatement`: the twisted
character function is not almost everywhere zero, since the twisted trace takes the value `1`
somewhere; the non-regular set is null, so the function is nonzero at a regular semisimple `g`,
where it is locally constant; the indicator of a small compact open neighbourhood of `g` in the
open regular semisimple set has nonzero twisted trace. -/
theorem kappaTwistedTraceRegularNonvanishingFromLocalIntegrability :
    KappaTwistedTraceRegularNonvanishingFromLocalIntegrabilityStatement.{u, uV} := by
  intro h F _ _ _ _ _ n κ
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro V _ _ π hπ hirr A hA μ _
  obtain ⟨Θ, hΘ, hloc⟩ := h F n κ π hπ hirr A hA
  obtain ⟨hRopen, hRnull⟩ := regularSemisimpleOpenConull F n
  obtain ⟨f₀, hf₀⟩ := exists_twistedDistribution_eq_one_of_scalar_twist μ π hπ hirr A hA.1
    (fun g => (κ (GeneralLinear.determinant g) : ℂ)) hA.2
  have hex : ∃ g, IsRegularSemisimple g ∧ Θ g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hae : Θ =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun x hx hreg => hx (hcon x hreg)) (hRnull μ)
    have h₀ := (hΘ μ).2 f₀
    rw [hf₀, integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx])] at h₀
    exact one_ne_zero h₀
  obtain ⟨g, hg, hΘg⟩ := hex
  obtain ⟨φ, hφR, hφ⟩ := exists_support_subset_ne_zero_of_hasLocalValue
    ((hΘ.hasTwistedCharacterValue (hloc g hg)) μ) hΘg hRopen hg
  exact ⟨φ, fun x hx => hφR hx, hφ⟩

end Langlands.BaseChange
