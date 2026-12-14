import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.JacquetLanglands.LocalCharacter

/-! # Character values at the identity and dimensions of fixed spaces -/

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis

variable {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The dimensions of fixed spaces for all sufficiently small compact open subgroups
have a common value, viewed as a complex number. -/
def HasStableFixedDimension (ρ : Representation ℂ G V) (a : ℂ) : Prop :=
  ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ J : OpenSubgroup G,
    IsCompact (J : Set G) → J ≤ K → (Module.finrank ℂ (fixedVectors ρ J.toSubgroup) : ℂ) = a

variable {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ} {a : ℂ}

/-- Smoothness writes every vector in a smaller fixed space, which must be the same
space by dimension stability and admissibility. -/
theorem HasStableFixedDimension.finite [IsTopologicalGroup G] (h : HasStableFixedDimension ρ a) (ha : IsAdmissible ρ) :
    FiniteDimensional ℂ V ∧ (Module.finrank ℂ V : ℂ) = a := by
  obtain ⟨K, hK, hd⟩ := h
  have hk := hd K hK le_rfl
  have he : fixedVectors ρ K.toSubgroup = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨U, hu⟩ := ha.1 v
    let J := K ⊓ U
    have hj : IsCompact (J : Set G) := hK.inter_right U.isClosed
    have hle : fixedVectors ρ K.toSubgroup ≤ fixedVectors ρ J.toSubgroup :=
      fun _ hw k => hw ⟨k, k.property.1⟩
    have heq : Module.finrank ℂ (fixedVectors ρ J.toSubgroup) =
        Module.finrank ℂ (fixedVectors ρ K.toSubgroup) := by
      exact_mod_cast (hd J hj inf_le_left).trans hk.symm
    have := ha.2 J
    rw [Submodule.eq_of_le_of_finrank_le hle heq.le]
    exact fun k => hu ⟨k, k.property.2⟩
  have hf := ha.2 K
  rw [he] at hk hf
  exact ⟨Module.Finite.of_surjective (Submodule.subtype (⊤ : Submodule ℂ V))
    (fun v => ⟨⟨v, trivial⟩, rfl⟩), by simpa using hk⟩

variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The unit of each sufficiently small Hecke corner detects the dimension of its
fixed space, since it is supported in the neighborhood of the character value. -/
theorem HasCharacterValue.stableFixedDimension (h : HasCharacterValue ρ hρ 1 a) :
    HasStableFixedDimension ρ a := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨U, hU, h1, hu⟩ := h μ
  obtain ⟨K, hK, hKU⟩ := compactOpenSubgroupBasis G U (hU.mem_nhds h1)
  refine ⟨K, hK, fun J hJ hj => ?_⟩
  let f := Character.cornerTestFunction μ J hJ 1
  have hs : Function.support f ⊆ U := by
    intro g hg
    apply hKU
    apply hj
    by_contra hn
    apply hg
    change (μ.real (J : Set G) : ℂ)⁻¹ * (J : Set G).indicator (fun _ => (1 : ℂ)) g = 0
    rw [Set.indicator_of_notMem hn, mul_zero]
  have hi : (∫ g, f g ∂μ) = 1 := Hecke.Homomorphism.integral_normalizedIndicator μ J hJ
  have hh := hu f hs
  rw [hi, mul_one] at hh
  have := hρ.2 J
  rw [← hh, Character.distribution_cornerTestFunction, map_one, LinearMap.trace_one]

/-- An admissible representation with a local character value at the identity is
finite-dimensional, and the value is its dimension. -/
theorem HasCharacterValue.finite_of_one (h : HasCharacterValue ρ hρ 1 a) :
    FiniteDimensional ℂ V ∧ (Module.finrank ℂ V : ℂ) = a :=
  h.stableFixedDimension.finite hρ

end Langlands.JacquetLanglands
