import Langlands.Stabilization.Local.Archimedean.RealKComparison

/-! # Comparison on a real K-space under (Hyp) (MW IX.7.4) -/

namespace Langlands.Stabilization.Local.Archimedean

/-- Compare the three theta maps, the coefficient on every tempered
presentation and the compact integrals on the range of dual transfer. -/
theorem realKComparison : RealKComparisonStatement := by
  intro geometry rho bounds uniform spectral geom theta support link regroup ci si orbit endo fi detect
    spectrum family fourier one cont sep sigma cancel A C W _ _ D hyp ih links data
    E _ _ _ Φ H _ _ ω part V _ _ U Γ hU O _ _ L M _ _ I R J τ T F B P h ρ ell cusp Y₀ Y Y' types
    separates twist dense stable hmatch qtr eval decompose elliptic zero height cuspidal
    distinguish shift entire typeEq cover bounded btr read chamber ordinary poles stablePoles
  -- Keep (1) for the integral comparison. The spectral step uses (2) and compactness.
  obtain ⟨orbital, split, compact, integral⟩ := geometry geom theta support link regroup ci si orbit
    endo fi detect D hyp ih links data
  obtain ⟨_, ρ', endoHeight, _, formula⟩ := rho spectrum F U hU I R P h D.tr D.endoscopicRational Y₀
    separates twist dense stable hmatch qtr eval decompose
  -- The formula for every presentation applies in particular to the elliptic witness.
  have lower : ∀ π ∈ ell, ρ' π - ρ π ∈ LinearMap.range (L.subtype.lTensor (↥U)) := by
    intro π hπ
    obtain ⟨q, eq, mem⟩ := elliptic π hπ
    rw [← eq] at mem ⊢
    rw [formula q]
    exact mem
  have chambers := (bounds family B types D.tr (D.B' ⊥) bounded btr).2 ω
    (fun π : ell => Y π.val) Y' read chamber
  have endoPoles (π : ell) := uniform bounds family B types D.tr (D.B' ⊥) bounded btr
    Γ.axis Γ.exceptional (Y π.val 0) (fun e => Y' e π 0) (read π 0) (stablePoles π)
  have inj := (spectrum U hU I R separates twist dense).1
  obtain ⟨hq, hb, hc, hr⟩ := spectral fourier one cont sep sigma cancel ω part Γ hU L I R T ell ρ ρ'
    (D.c ⊥) (D.c' ⊥) (D.B ⊥) (D.B' ⊥) D.rational D.endoscopicRational
    (realCompactClasses D.chart) cusp Y split compact cuspidal distinguish shift entire
    (by
      intro b hb π hπ
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · refine ⟨ordinary π hπ, ?_⟩
        intro Ω
        rw [typeEq Ω]
        exact poles π hπ Ω
      · obtain rfl := Set.mem_singleton_iff.mp hb
        constructor
        · intro f
          obtain ⟨Ω, hf⟩ := cover f
          obtain ⟨r, hr⟩ := chambers Ω
          exact ⟨r, hr f hf ⟨π, hπ⟩⟩
        · intro Ω
          rw [typeEq Ω]
          exact endoPoles ⟨π, hπ⟩ Ω)
    (by intro π f X; rw [zero]; exact height π f X)
    (by intro π f X; rw [zero]; exact endoHeight π f X) lower inj
  rw [hr] at formula
  refine ⟨⟨hq, hb, hc⟩, formula, ?_, integral hc⟩
  intro d
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  apply sub_eq_zero.mp
  rw [orbital, hc, sub_self, map_zero]

end Langlands.Stabilization.Local.Archimedean
