import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityReduction
import Langlands.Representation.RealReductive.HilbertChamberFamily
import Langlands.Representation.RealReductive.ClosedChamberGrowth
import Langlands.Representation.RealReductive.CoefficientLpSufficiency

/-! # Square integrability from strict coinvariant bounds -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The strict coinvariant inequalities force square integrability of every
compact-finite coefficient on the zero group. -/
theorem strictCoinvariantSquareIntegrability (R : RealReductiveGroup 𝔸 G) :
    StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R := by
  intro hR _ π hirr hu ρ d h hs _ _ m hm
  refine ⟨fun g => hu g, ?_⟩
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hu
  let X := GKModule.ofRepresentation π.toFrechet ρ d h
  have hX : X.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf hadm hirr h
  have hA : X.IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h
  obtain ⟨L, hL⟩ := exists_minimalParabolicPair R
  have hmin : L.opposite.IsMinimal := hL
  have hpos := (X.hasStrictCoinvariants_iff.mp hs) L hL
  obtain ⟨A⟩ := HilbertChamberFamily.nonempty_of_admissible hR hmin h hadm hu
  intro a ha b hb
  have he := harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm
  let x : harishChandraSpace R π.toFrechet := ⟨a, he.symm ▸ ha⟩
  let y : harishChandraSpace R π.toFrechet := ⟨b, he.symm ▸ hb⟩
  obtain ⟨hZ, hK⟩ := HilbertChamberFamily.coefficient_finiteness hR h hadm hu x y
  have hg := L.opposite.growthCriterion hmin hR hZ hK (A.chamber x y) (A.finite x y)
  have hmem := CoefficientExpansion.memLp_of_strict_leadingExponents hR hmin
    (NilradicalVanishing.continuous_coefficient x y) (A.finite x y) hg (p := 2)
    (by norm_num) m hm (by
      intro ν hν H hH hroot
      obtain ⟨μ, hμ, hle⟩ := A.dominated_by_splitCoinvariantExponent hR L hL h hu hX hA hν.1
      have hne : H ≠ 0 := by
        obtain ⟨α, _, hα⟩ := hroot
        intro hz
        simp [hz] at hα
      let T : L.splitPart := H
      have hneg : -T ∈ L.closedPositiveChamber := by
        intro α hα
        rw [map_neg]
        exact hH (-α) ((TemperedOpposite.mem_opposite_positiveRoots_iff L _).mpr ⟨α, hα, rfl⟩)
      have hlt := hpos μ hμ (-T) hneg (neg_ne_zero.mpr hne)
      rw [map_neg, Complex.neg_re, neg_pos] at hlt
      simpa using (hle H hH).trans_lt hlt)
  simp only [ENNReal.ofReal_ofNat] at hmem
  exact hmem

end Langlands.RealReductive
