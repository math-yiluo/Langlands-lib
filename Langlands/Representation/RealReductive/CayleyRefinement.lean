import Langlands.Representation.RealReductive.CayleyCentralSplit
import Langlands.Representation.RealReductive.FullSliceCharacterSum

/-! # Refinement of transformed Hilbert sums inside a zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.ParabolicPair
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P S : ParabolicPair R)

section Sum
variable (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- An orthogonal sum with exactly `n` terms, each an irreducible induction
of fine basic data with imaginary exponent. -/
def HasFineInductionSum (n : ℕ) : Prop :=
  ∃ (Q : Fin n → ParabolicPair R)
    (δ : (a : Fin n) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup)
    (η : (a : Fin n) → (Q a).ComplexDual),
    (S.normalizedInduction σ ν).IsUnitary ∧
    (S.normalizedInduction σ ν).IsOrthogonalSumOf
      (fun a => (Q a).normalizedInduction (δ a) (η a)) ∧
    ∀ a, (Q a).IsFineBasicData (δ a) (η a) ∧ ∀ X, (η a X).re = 0

/-- The singular coroot witnesses imply fineness without an ambient density hypothesis. -/
theorem exists_fineInductionSum_of_hasCayleyDecomposition (h : S.HasCayleyDecomposition σ ν) :
    ∃ n, S.HasFineInductionSum σ ν n := by
  obtain ⟨n,Q,δ,η,hu,hs,hf⟩ := h
  refine ⟨n,Q,δ,η,hu,hs,fun a => ⟨⟨(hf a).1,?_⟩,(hf a).2.1⟩⟩
  rcases (hf a).2.2 with hd | ⟨V,hV,hv,t,lam,Δ,hne,hl,hnd,hc⟩
  · exact .inl hd
  rcases (hf a).1.2 with hd | hlim
  · exact .inl hd
  refine .inr ⟨hlim.1,V,hV,hv,t,lam,Δ,hne,hl,hnd,fun α hr he => ?_⟩
  exact (Q a).zeroLevi.identityComponent.not_isRealizedReflection_of_hasReflectionLatticeObstruction
    (Q a).zeroLevi t α (hc α hr he)

theorem hasCayleyDecomposition_iff_exists_fineInductionSum (hR : R.IsConnectedRealPoints) :
    S.HasCayleyDecomposition σ ν ↔ ∃ n, S.HasFineInductionSum σ ν n := by
  refine ⟨S.exists_fineInductionSum_of_hasCayleyDecomposition σ ν, ?_⟩
  rintro ⟨n,Q,δ,η,hu,hs,hf⟩
  exact S.hasCayleyDecomposition_of_fine σ ν hR hu Q δ η hs (fun a => (hf a).1)
    (fun a => (hf a).2)
end Sum

section Refine
variable (Q : ParabolicPair P.zeroLevi) (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup)
  (η : Q.ComplexDual) (ξ : P.ComplexDual)

/-- Fineness transfers along the zero Levi identification in a refinement. -/
theorem isFineBasicData_refinement (hf : Q.IsFineBasicData δ η) :
    (P.refinement Q).IsFineBasicData (P.refinementCoefficient Q δ)
      (P.parabolicRefinementParameter Q η ξ) := by
  let e : Q.zeroLeviSubgroup ≃ₜ* (P.refinement Q).zeroLeviSubgroup :=
    { P.refinementZeroLeviEquiv Q with
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact Q.isFineBasicData_toUnitsEquiv (P.refinement Q) e (fun _ => rfl) P.zeroLevi_dagger hf _

theorem imaginary_parabolicRefinementParameter (hη : ∀ X, (η X).re = 0) (hξ : ∀ Y, (ξ Y).re = 0)
    (H : (P.refinement Q).splitPart) : (P.parabolicRefinementParameter Q η ξ H).re = 0 := by
  obtain ⟨⟨X,Y⟩,rfl⟩ := (P.refinementSplitEquiv Q).surjective H
  rw [P.parabolicRefinementParameter_apply, Complex.add_re, hη, hξ, zero_add]
end Refine

section Induction
variable (hle : P.splitPart ≤ S.splitPart) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
  (ν : S.ComplexDual)
local notation "T" => P.zeroLeviParabolic S hle
local notation "σ₀" => P.zeroLeviParabolicCoefficient S hle σ
local notation "ν₀" => P.zeroLeviParabolicInnerParameter S hle ν
local notation "ξ" => P.zeroLeviParabolicOuterParameter S hle ν

set_option maxHeartbeats 1200000 in
/-- A full outer Levi preserves the orthogonal sum with no bound on the commutant. -/
theorem zeroLeviParabolicInduction_isOrthogonalSumOf_of_fullLevi
    (hP : P.leviSubgroup = ⊤)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    {ι : Type*} [Fintype ι] (ρ : ι → HilbertRepresentation.{v,i} P.zeroLeviSubgroup)
    (hu : ((T).normalizedInduction σ₀ ν₀).IsUnitary)
    (hs : ((T).normalizedInduction σ₀ ν₀).IsOrthogonalSumOf ρ) :
    (S.normalizedInduction σ ν).IsOrthogonalSumOf (fun a => P.normalizedInduction (ρ a) ξ) := by
  obtain ⟨j,hj,ho,hsum⟩ := hs
  have hρ (a : ι) : (ρ a).IsUnitary := by
    intro g x y
    rw [← (j a).inner_map_map, (hj a).2, (hj a).2, hu, (j a).inner_map_map]
  obtain ⟨J,hJ,horth,hsurj⟩ := P.normalizedInduction_orthogonalSum
    (σ := (T).normalizedInduction σ₀ ν₀) ξ ρ j (fun a => (hj a).2) ho hsum
  obtain ⟨e,he⟩ := P.exists_zeroLeviParabolicInductionEquivalence S hle σ ν hclosed
  refine ⟨fun a => e.symm.toLinearIsometry.comp (J a), fun a =>
    ⟨P.isIrreducible_normalizedInduction_of_fullLevi hP (ρ a) ξ (hρ a) (hj a).1, ?_⟩,
    fun a b hab x y => (e.symm.inner_map_map _ _).trans (horth a b hab x y), fun z => ?_⟩
  · intro g x
    apply e.injective
    change e (e.symm (J a _)) = e ((S.normalizedInduction σ ν).action g (e.symm (J a x)))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    exact hJ a g x
  · obtain ⟨x,hx⟩ := hsurj (e z)
    refine ⟨x, ?_⟩
    change (∑ a, e.symm (J a (x a))) = z
    change (∑ a, J a (x a)) = e z at hx
    rw [← map_sum e.symm, hx, e.symm_apply_apply]

set_option maxHeartbeats 1800000 in
/-- Lift an arbitrary transformed sum from the zero Levi, preserving its length.
The outer induction is irreducible on each summand if the outer Levi is full
or if the commutant dimension is bounded by the inner sum length. -/
theorem hasFineInductionSum_of_zeroLeviParabolic (hI : R.IsInnerType)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    {n : ℕ} (hf : (T).HasFineInductionSum σ₀ ν₀ n)
    (hcount : P.leviSubgroup = ⊤ ∨ Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ n) :
    S.HasFineInductionSum σ ν n := by
  obtain ⟨Q,δ,η,hunit,hs,hf⟩ := hf
  let ρ (a : Fin n) := (Q a).normalizedInduction (δ a) (η a)
  have hπ := S.isUnitary_normalizedInduction σ ν hI hu hν
  have hsum : (S.normalizedInduction σ ν).IsOrthogonalSumOf (fun a => P.normalizedInduction (ρ a) ξ) := by
    rcases hcount with hP | hb
    · exact P.zeroLeviParabolicInduction_isOrthogonalSumOf_of_fullLevi S hle σ ν hP hclosed ρ hunit hs
    let := S.finiteDimensional_commutant_normalizedInduction σ ν hI hi hu hν
    exact P.zeroLeviParabolicInduction_isOrthogonalSumOf_of_commutant_bound S hle σ ν hclosed ρ
      hs hπ (by simpa using hb)
  refine ⟨fun a => P.refinement (Q a), fun a => P.refinementCoefficient (Q a) (δ a),
    fun a => P.parabolicRefinementParameter (Q a) (η a) ξ, hπ, ?_, fun a =>
    ⟨P.isFineBasicData_refinement (Q a) (δ a) (η a) ξ (hf a).1,
      P.imaginary_parabolicRefinementParameter (Q a) (η a) ξ (hf a).2
        (fun Y => hν (Submodule.inclusion hle Y))⟩⟩
  exact hsum.of_summandIsometries (fun a => P.refinementEquivalence (Q a) (δ a) (η a) ξ)
    (fun a => P.refinementEquivalence_intertwines (Q a) (δ a) (η a) ξ)
end Induction

/-- An arbitrary transformed decomposition on the norm-one group suffices
when the outer pair has the central split part. -/
theorem hasCayleyDecomposition_of_centralSplitDecomposition (h : P.HasCentralSplitPart)
    (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hν : ∀ X, (ν X).re = 0)
    (hf : (P.zeroLeviParabolic S (h.le S)).HasCayleyDecomposition
      (P.zeroLeviParabolicCoefficient S (h.le S) σ) (P.zeroLeviParabolicInnerParameter S (h.le S) ν)) :
    S.HasCayleyDecomposition σ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  obtain ⟨n,hn⟩ := exists_fineInductionSum_of_hasCayleyDecomposition _ _ _ hf
  apply (S.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
  exact ⟨n,P.hasFineInductionSum_of_zeroLeviParabolic S (h.le S) σ ν hI hi hu hν
    (fun _ ha => (h.root_eq_zero S ha.1 P.regularElement).ge) hn
    (.inl (P.leviSubgroup_eq_top_of_splitLiePart_eq hI h))⟩
end Langlands.RealReductive.ParabolicPair
