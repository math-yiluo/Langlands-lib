import Langlands.Representation.RealReductive.FineLimitSingularCorootData
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.OrthogonalSumCommutant
import Langlands.Representation.RealReductive.ParabolicLeviRestrictionInduction
import Langlands.Representation.RealReductive.VoganRefinedTransport

/-! # Lifting finite fine decompositions from a zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.ParabolicPair
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (η : P.ComplexDual)

/-- The conclusion of `DiscreteSeriesInductionCayleyDecompositionStatement` for
one inducing datum, with the same universe for all coefficient spaces. -/
def HasCayleyDecomposition : Prop :=
  ∃ (n : ℕ) (Q : Fin n → ParabolicPair R)
    (δ : (i : Fin n) → HilbertRepresentation.{v, w} (Q i).zeroLeviSubgroup)
    (ν : (i : Fin n) → (Q i).ComplexDual),
    (P.normalizedInduction σ η).IsUnitary ∧
    (P.normalizedInduction σ η).IsOrthogonalSumOf
      (fun i => (Q i).normalizedInduction (δ i) (ν i)) ∧
    ∀ i, (Q i).IsBasicData (δ i) (ν i) ∧
      (∀ a : (Q i).splitPart, (ν i a).re = 0) ∧
      ((Q i).zeroLevi.IsIrreducibleDiscreteSeries (δ i) ∨
        (Q i).zeroLevi.HasLimitWithSingularCorootData (δ i))

/-- On full real points the lattice condition in the decomposition is exactly
what is needed to upgrade basic data to fine basic data. -/
theorem isFineBasicData_iff_basic_and_singularCorootData (hR : R.IsConnectedRealPoints) :
    P.IsFineBasicData σ η ↔ P.IsBasicData σ η ∧
      (P.zeroLevi.IsIrreducibleDiscreteSeries σ ∨ P.zeroLevi.HasLimitWithSingularCorootData σ) := by
  rw [IsFineBasicData, P.isFineLimit_iff_nondegenerateLimit_and_singularCorootData hR]
  refine ⟨fun ⟨hb,hf⟩ => ⟨hb, hf.imp_right And.right⟩, fun ⟨hb,h⟩ => ⟨hb, ?_⟩⟩
  rcases hb.2 with hd | hl
  · exact Or.inl hd
  · exact h.imp_right fun hsing => ⟨hl.1, hsing⟩

/-- Use any finite index set and fine basic inducing data. -/
theorem hasCayleyDecomposition_of_fine (hR : R.IsConnectedRealPoints)
    (hu : (P.normalizedInduction σ η).IsUnitary) {ι : Type i} [Fintype ι]
    (Q : ι → ParabolicPair R) (δ : (a : ι) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup)
    (ν : (a : ι) → (Q a).ComplexDual)
    (hsum : (P.normalizedInduction σ η).IsOrthogonalSumOf
      (fun a => (Q a).normalizedInduction (δ a) (ν a)))
    (hf : ∀ a, (Q a).IsFineBasicData (δ a) (ν a)) (hν : ∀ a H, (ν a H).re = 0) :
    P.HasCayleyDecomposition σ η := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, fun j => Q (e j), fun j => δ (e j), fun j => ν (e j), hu, hsum.reindex e, ?_⟩
  intro j
  have h := ((Q (e j)).isFineBasicData_iff_basic_and_singularCorootData _ _ hR).mp (hf (e j))
  exact ⟨h.1, hν (e j), h.2⟩

/-- An irreducible induction already gives the required one-term sum. -/
theorem hasCayleyDecomposition_of_irreducible (hR : R.IsConnectedRealPoints)
    (hc : P.IsCuspidal) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hu : σ.IsUnitary) (hη : ∀ H, (η H).re = 0) (hi : (P.normalizedInduction σ η).IsIrreducible) :
    P.HasCayleyDecomposition σ η := by
  have hπ := P.isUnitary_normalizedInduction σ η (connectedRealPointsInnerType _ _ R hR) hu hη
  refine ⟨1, fun _ => P, fun _ => σ, fun _ => η, hπ, ?_, fun _ => ⟨⟨hc, .inl hd⟩, hη, .inl hd⟩⟩
  refine ⟨fun _ => LinearIsometry.id, fun _ => ⟨hi, fun _ _ => rfl⟩,
    fun _ _ h => (h (Subsingleton.elim _ _)).elim, fun x => ⟨fun _ => x, ?_⟩⟩
  exact Fin.sum_univ_one _

/-- In the scalar commutant case one can take the original datum. -/
theorem hasCayleyDecomposition_of_commutant_le_one (hR : R.IsConnectedRealPoints)
    (hc : P.IsCuspidal) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hu : σ.IsUnitary) (hη : ∀ H, (η H).re = 0)
    (hcount : Module.finrank ℂ (P.normalizedInduction σ η).commutant ≤ 1) :
    P.HasCayleyDecomposition σ η := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hπ := P.isUnitary_normalizedInduction σ η hI hu hη
  let := P.finiteDimensional_commutant_normalizedInduction σ η hI hd.1 hu hη
  let : Nontrivial σ.Space := hd.1.1
  refine ⟨1, fun _ => P, fun _ => σ, fun _ => η, hπ, ?_, fun _ => ⟨⟨hc, .inl hd⟩, hη, .inl hd⟩⟩
  exact (P.normalizedInduction σ η).isOrthogonalSumOf_of_finrank_commutant_le
    (fun _ : Fin 1 => P.normalizedInduction σ η) hπ (by simpa using hcount)
    (fun _ => P.nontrivial_normalizedInduction σ η) (fun _ => LinearIsometry.id)
    (fun _ _ _ => rfl) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun x => ⟨fun _ => x, Fin.sum_univ_one _⟩)

section Lift
variable (S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
  (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- Induce in stages through a cuspidal pair. The inner irreducibles are
unitary fine limits or discrete series. The bound on the ambient commutant
forces irreducibility after the outer induction. -/
theorem hasCayleyDecomposition_of_zeroLeviParabolic (hR : R.IsConnectedRealPoints)
    (hc : P.IsCuspidal) (hi : ρ.IsIrreducible) (hu : ρ.IsUnitary) (hν : ∀ H, (ν H).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    {ι : Type i} [Fintype ι] (δ : ι → HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hs : ((P.zeroLeviParabolic S hle).normalizedInduction
      (P.zeroLeviParabolicCoefficient S hle ρ) (P.zeroLeviParabolicInnerParameter S hle ν)
      ).IsOrthogonalSumOf δ)
    (hf : ∀ a, P.zeroLevi.IsIrreducibleDiscreteSeries (δ a) ∨
      P.zeroLevi.IsFineLimit (δ a) ∧ (δ a).IsUnitary)
    (hcount : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤ Fintype.card ι) :
    S.HasCayleyDecomposition ρ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hπ := S.isUnitary_normalizedInduction ρ ν hI hu hν
  let := S.finiteDimensional_commutant_normalizedInduction ρ ν hI hi hu hν
  have hsum := P.zeroLeviParabolicInduction_isOrthogonalSumOf_of_commutant_bound S hle ρ ν
    hclosed δ hs hπ hcount
  refine S.hasCayleyDecomposition_of_fine ρ ν hR hπ (fun _ => P) δ
    (fun _ => P.zeroLeviParabolicOuterParameter S hle ν) hsum (fun a => ?_)
    (fun _ H => hν (Submodule.inclusion hle H))
  exact ⟨⟨hc, (hf a).imp_right fun h => ⟨h.1.1, h.2⟩⟩, (hf a).imp_right And.left⟩

end Lift

end Langlands.RealReductive.ParabolicPair
