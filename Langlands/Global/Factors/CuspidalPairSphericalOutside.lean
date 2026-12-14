import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetSection
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetClosure

/-! # A common finite exceptional set for all compact slices of a cuspidal section -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open scoped Classical
namespace Langlands.Global.CuspidalPairEisenstein

open NumberField AdelicBlockParabolic Automorphic FiniteAdelicGL
  AdelicBlockDeterminantCharacter PrimitiveAdelicHeight ArchimedeanJacquet

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

/-- Restrict to the full Levi and divide by the half modulus. -/
def normalizedLeviRestriction (F : Type u) [Field F] [NumberField F] (r t : ℕ) :
    (AdelicGL F (r + t + 2) → ℂ) →ₗ[ℂ] (FullLevi F (blockShape r t) → ℂ) :=
  LinearMap.pi fun m =>
    (leviHalfCharacter F (blockShape r t) m : ℂ)⁻¹ •
      LinearMap.proj ((blockShape r t).leviEmbedding (Adeles F) m)

variable [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
  {T' : CuspidalOperatorRealization F t}

theorem sphericalPairSpan_mono (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : Monotone (sphericalPairSpan T T') := by
  intro S S' h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  exact pairFunction_mem_sphericalPairSpan (IsSphericalOutside.mono h hx)
    (IsSphericalOutside.mono h hy)

theorem pairSpan_le_iSup_sphericalPairSpan (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : pairSpan T T' ≤ ⨆ S, sphericalPairSpan T T' S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨S, hx⟩ := exists_isSphericalOutside T x
  obtain ⟨U, hy⟩ := exists_isSphericalOutside (dualRealization T') y
  exact (le_iSup (sphericalPairSpan T T') (S ∪ U))
    (pairFunction_mem_sphericalPairSpan (IsSphericalOutside.mono Finset.subset_union_left hx)
      (IsSphericalOutside.mono Finset.subset_union_right hy))

/-- Compact finiteness makes the exceptional set uniform over the compact translates. -/
theorem IsSection.exists_isSphericalSectionOutside {φ : AdelicGL F (r + t + 2) → ℂ}
    (hφ : IsSection T T' φ) : ∃ S, IsSphericalSectionOutside T T' S φ := by
  let D := normalizedLeviRestriction F r t
  let V := Submodule.span ℂ (Set.range
    (fun k : standardCompact F (r + t + 2) => fun g => φ (g * k.val)))
  have hfg : V.FG := Module.Finite.iff_fg.mp hφ.2.2.1
  have hle : V.map D ≤ pairSpan T T' := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hφ.2.2.2.2 k
  have hc := (Submodule.fg_iff_compact _).mp (hfg.map D)
  obtain ⟨_, ⟨S, rfl⟩, hS⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
    (Set.range (sphericalPairSpan T T')) (Set.range_nonempty _)
    (sphericalPairSpan_mono T T').directed_le.directedOn_range
    (by rw [sSup_range]; exact hle.trans (pairSpan_le_iSup_sphericalPairSpan T T'))
  obtain ⟨J, hJ⟩ := hφ.2.1
  obtain ⟨U, hU⟩ := exists_localInclusion_mem J
  refine ⟨S ∪ U, ?_, ?_⟩
  · intro v hv k hk g
    exact hJ ⟨_, hU v (fun h => hv (Finset.mem_union_right S h)) k hk⟩ g
  · intro k
    exact (hS.trans (sphericalPairSpan_mono T T' Finset.subset_union_left))
      (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self k)))

end Langlands.Global.CuspidalPairEisenstein
