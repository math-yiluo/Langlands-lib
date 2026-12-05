import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor
import Langlands.Representation.Smooth.ConstituentSupport

/-! Bounds for the multiplicities of constituents detected by an exact functor. -/

noncomputable section

open CategoryTheory Langlands.VirtualRepresentation

namespace Langlands.SmoothRep

open FiniteLengthGrothendieckGroup IrreducibleGrothendieckProof

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

/-- A constituent coefficient of an actual finite-length object is nonnegative. -/
theorem factorMap_coefficient_nonneg
    (A : SmoothRep.{0,uG,uV} ℂ G) (hA : A.HasFiniteLength) (c : IrreducibleIsoClass ℂ G) :
    0 ≤ factorMap (ofRepresentation A hA) c := by
  obtain ⟨C, hC, rfl⟩ := IrreducibleIsoClass.exists_eq c
  rw [factorMap_ofRepresentation, compositionFactors_apply]
  exact Int.natCast_nonneg _

/-- A positive coefficient of an irreducible is equivalent to an actual
subquotient of the supplied object. -/
theorem factorMap_coefficient_pos_iff
    (A : SmoothRep.{0,uG,uV} ℂ G) (hA : A.HasFiniteLength)
    (C : SmoothRep.{0,uG,uV} ℂ G) (hC : C.IsIrreducible) :
    0 < factorMap (ofRepresentation A hA) (irreducibleIsoClass C hC) ↔ IsSubquotient C A := by
  rw [factorMap_ofRepresentation, compositionFactors_apply, Int.natCast_pos]
  exact compositionMultiplicity_pos_iff_isSubquotient ⟨A, hA⟩ C hC

/-- If each class in a finite set contributes a given irreducible under the
functor, the sum of its source multiplicities is bounded by the target
multiplicity of that irreducible. -/
theorem sum_factorMap_coefficient_le_exactImage
    (J : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uH,uV} ℂ H)
    (hJ : PreservesFiniteLengthShortExact J)
    (hL : PreservesFiniteLength J)
    (A : SmoothRep.{0,uG,uV} ℂ G) (hA : A.HasFiniteLength)
    (D : SmoothRep.{0,uH,uV} ℂ H) (hD : D.IsIrreducible)
    (S : Finset (IrreducibleIsoClass.{0,uG,uV} ℂ G))
    (hS : ∀ c ∈ S, ∃ (C : SmoothRep.{0,uG,uV} ℂ G) (hC : C.IsIrreducible),
      irreducibleIsoClass C hC = c ∧ IsSubquotient D (J.obj C)) :
    ∑ c ∈ S, factorMap (ofRepresentation A hA) c ≤
      factorMap (ofRepresentation (J.obj A) (hL A hA)) (irreducibleIsoClass D hD) := by
  classical
  let x := ofRepresentation A hA
  let m := factorMap x
  let b := realizeIrreducibles.{0,uG,uV} ℂ G
  let L := (Finsupp.lapply (irreducibleIsoClass D hD)).comp
    (factorMap.comp (FiniteLengthGrothendieckGroup.map J hL hJ))
  let v (c : IrreducibleIsoClass.{0,uG,uV} ℂ G) := L (b (generator c))
  have hEval (C : SmoothRep.{0,uG,uV} ℂ G) (hC : C.IsIrreducible) :
      v (irreducibleIsoClass C hC) =
        factorMap (ofRepresentation (J.obj C) (hL C (hasFiniteLength_of_isIrreducible hC)))
          (irreducibleIsoClass D hD) := by
    dsimp only [v, L, b, LinearMap.comp_apply, Finsupp.lapply_apply]
    rw [realizeIrreducibles_generator_irreducibleIsoClass _ hC
      (hasFiniteLength_of_isIrreducible hC), map_ofRepresentation]
  have hv (c : IrreducibleIsoClass.{0,uG,uV} ℂ G) : 0 ≤ v c := by
    obtain ⟨C, hC, rfl⟩ := IrreducibleIsoClass.exists_eq c
    rw [hEval]
    exact factorMap_coefficient_nonneg _ _ _
  have hvS (c : IrreducibleIsoClass.{0,uG,uV} ℂ G) (hc : c ∈ S) : 1 ≤ v c := by
    obtain ⟨C, hC, rfl, hsub⟩ := hS c hc
    rw [hEval]
    exact ((factorMap_coefficient_pos_iff _ _ D hD).2 hsub)
  have hExpand : x = ∑ c ∈ m.support, m c • b (generator c) := by
    calc
      x = b m := (LinearMap.congr_fun realize_comp_factorMap x).symm
      _ = ∑ c ∈ m.support, m c • b (generator c) := by
        conv_lhs => rw [← Finsupp.sum_single m]
        rw [map_finsuppSum]
        apply Finset.sum_congr rfl
        intro c _
        change b (Finsupp.single c (m c)) = _
        have he : Finsupp.single c (m c) = m c • generator c := by simp [generator]
        rw [he, map_smul]
  have hImage : L x = ∑ c ∈ m.support, m c * v c := by
    conv_lhs => rw [hExpand]
    simp only [map_sum, map_smul, smul_eq_mul, v]
  have hPad : ∑ c ∈ m.support, m c * v c = ∑ c ∈ m.support ∪ S, m c * v c := by
    refine Finset.sum_subset Finset.subset_union_left fun c _ hc => ?_
    rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
  calc
    ∑ c ∈ S, m c ≤ ∑ c ∈ S, m c * v c :=
      Finset.sum_le_sum (fun c hc => by
        calc
          m c = m c * 1 := (mul_one _).symm
          _ ≤ m c * v c :=
            mul_le_mul_of_nonneg_left (hvS c hc) (factorMap_coefficient_nonneg A hA c))
    _ ≤ ∑ c ∈ m.support ∪ S, m c * v c :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun c _ _ => mul_nonneg (factorMap_coefficient_nonneg A hA c) (hv c))
    _ = L x := hPad.symm.trans hImage.symm
    _ = _ := by simp only [L, x, LinearMap.comp_apply, Finsupp.lapply_apply, map_ofRepresentation]

end Langlands.SmoothRep
