import Langlands.Representation.RealReductive.CayleyComponentCount
import Langlands.Representation.RealReductive.InnerTypeRegularHaarProof

/-! # Irreducibility from a character sum and the commutant dimension -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean
namespace Langlands.RealReductive
universe u v w z t i k l
variable {G : Type v} [Group G] [TopologicalSpace G] {π : HilbertRepresentation.{v,z} G}
  {ι : Type i} [Fintype ι] {τ : ι → HilbertRepresentation.{v,t} G}
  {κ : ι → Type k} [∀ a, Fintype (κ a)] {δ : (a : ι) → κ a → HilbertRepresentation.{v,w} G}

namespace HilbertRepresentation
/-- If the number of nonzero blocks reaches the commutant bound, a decomposition
indexed by the irreducible pieces of all blocks already splits into those blocks. -/
theorem IsOrthogonalSumOf.of_sigma_of_commutant_bound
    (hs : π.IsOrthogonalSumOf (fun p : Sigma κ => δ p.1 p.2))
    (hu : π.IsUnitary) (hbound : Module.finrank ℂ π.commutant ≤ Fintype.card ι)
    (hne : ∀ a, Nontrivial (τ a).Space) (hd : ∀ a, (τ a).IsOrthogonalSumOf (δ a)) :
    π.IsOrthogonalSumOf τ := by
  classical
  choose j hj _ hsum using hd
  have hn (a : ι) : Nonempty (κ a) := by
    by_contra! h
    let := hne a
    obtain ⟨x,hx⟩ := exists_ne (0 : (τ a).Space)
    obtain ⟨y,hy⟩ := hsum a x
    change ∑ b, j a b (y b) = x at hy
    exact hx (hy.symm.trans (Finset.sum_of_isEmpty _))
  let b (a : ι) := (hn a).some
  have hsur : Function.Surjective (Sigma.fst : Sigma κ → ι) := fun a => ⟨⟨a,b a⟩,rfl⟩
  have hbij : Function.Bijective (Sigma.fst : Sigma κ → ι) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsur,le_antisymm
      ((hs.card_le_finrank_commutant hu).trans hbound) (Fintype.card_le_of_surjective _ hsur)⟩
  have heq (a : ι) (c : κ a) : c = b a := by
    have h : (⟨a,c⟩ : Sigma κ) = ⟨a,b a⟩ := hbij.1 rfl
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  let p : ι ≃ Sigma κ := ⟨fun a => ⟨a,b a⟩,Sigma.fst,fun _ => rfl,fun _ => hbij.1 rfl⟩
  have hjb (a : ι) : Function.Surjective (j a (b a)) := by
    intro x
    obtain ⟨y,hy⟩ := hsum a x
    change ∑ c, j a c (y c) = x at hy
    rw [Finset.sum_eq_single (b a) (fun c _ h => (h (heq a c)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)] at hy
    exact ⟨_,hy⟩
  let e (a : ι) := LinearIsometryEquiv.ofSurjective (j a (b a)) (hjb a)
  refine (hs.reindex p).of_summandIsometries (fun a => (e a).symm) ?_
  intro a g x
  apply (e a).injective
  change e a ((e a).symm _) = e a ((δ a (b a)).action g ((e a).symm x))
  rw [(e a).apply_symm_apply]
  exact (congrArg ((τ a).action g) ((e a).apply_symm_apply x).symm).trans
    ((hj a (b a)).2 g ((e a).symm x)).symm
end HilbertRepresentation

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup A G}
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
open private hasGlobalCharacter_of_summand from
  Langlands.Representation.RealReductive.FullSliceCharacterSum

/-- On a full slice of a group of inner type, regular character equality
implies ordinary trace equality, also for reducible terms. -/
theorem HasRegularCharacterSum.hasGlobalCharacterSum_of_innerType
    (h : HasRegularCharacterSum R μ π τ) (hI : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hπ : HasGlobalCharacter R π (μ.map (R.fullSliceEquiv h₀)))
    (hτ : ∀ a, HasGlobalCharacter R (τ a) (μ.map (R.fullSliceEquiv h₀))) :
    HasGlobalCharacterSum R (μ.map (R.fullSliceEquiv h₀)) π τ := by
  obtain ⟨Θ,Φ,hΘ,hΦ,he⟩ := h
  intro f
  have hf : f.val ∈ TestFunction R 1 := (R.mem_testFunction_of_fullSlice h₀ hs).mpr f.property
  rw [hΘ.character_fullSlice h₀ hs hπ]
  calc
    _ = ∫ g : R.zeroGroup, ∑ a, f.val (g : G) * Φ a g ∂μ := by
      apply integral_congr_ae
      filter_upwards [(innerTypeRegularHaar R hI).2 μ inferInstance] with g hg
      rw [he g hg,Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => (hΦ a).2.1 f.val hf)]
      exact Finset.sum_congr rfl fun a _ => ((hΦ a).character_fullSlice h₀ hs (hτ a) f).symm

/-- An identity of ordinary characters and an upper bound on the dimension
of the commutant prove the irreducibility of all proposed nonzero blocks. -/
theorem HasGlobalCharacterSum.isOrthogonalSumOf_of_commutant_bound
    {m : Measure G} [m.IsHaarMeasure] {J : Type l} [Fintype J]
    {σ : J → HilbertRepresentation.{v,w} G}
    (h : HasGlobalCharacterSum R m π τ) (hI : R.IsInnerType)
    (hu : π.IsUnitary) (hs : π.IsOrthogonalSumOf σ) (hπ : HasGlobalCharacter R π m)
    (htu : ∀ a, (τ a).IsUnitary) (hne : ∀ a, Nontrivial (τ a).Space)
    (hd : ∀ a, (τ a).IsOrthogonalSumOf (δ a)) (hτ : ∀ a, HasGlobalCharacter R (τ a) m)
    (hbound : Module.finrank ℂ π.commutant ≤ Fintype.card ι) : π.IsOrthogonalSumOf τ := by
  have hc (a : ι) := hasGlobalCharacter_of_summand hI m (hd a) (htu a)
  have hsum : HasGlobalCharacterSum R m π (fun p : Sigma κ => δ p.1 p.2) := by
    intro f
    rw [h f,finiteCharacterSum,finiteCharacterSum,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ => (hd a).hasGlobalCharacterSum (hτ a) (hc a) f
  have hδ (a : ι) (b : κ a) : (δ a b).IsUnitary ∧ (δ a b).IsIrreducible := by
    obtain ⟨j,hj,_⟩ := hd a
    exact ⟨HilbertRepresentation.isUnitary_of_isometricEmbedding (j b) (hj b).2 (htu a),(hj b).1⟩
  have hr := hs.of_hasGlobalCharacterSum hu hπ (hasGlobalCharacter_of_summand hI m hs hu)
    (τ := fun p : Sigma κ => δ p.1 p.2) (fun p => hc p.1 p.2)
    (fun p => (hδ p.1 p.2).1) (fun p => (hδ p.1 p.2).2) hsum
  exact hr.of_sigma_of_commutant_bound hu hbound hne hd

namespace ParabolicPair
variable (P : ParabolicPair R) (ρ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

theorem hasGlobalCharacter_normalizedInduction (hI : R.IsInnerType)
    (hi : ρ.IsIrreducible) (hu : ρ.IsUnitary) (m : Measure G) [m.IsHaarMeasure] :
    HasGlobalCharacter R (P.normalizedInduction ρ ν) m := by
  let := R.locallyCompactSpace_zeroGroup
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R P hI).2.2.1
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary ρ hi hu
  have hb := (irreducibleTraceClass A P.zeroLeviSubgroup P.zeroLevi ρ hM hi ha).1
  exact (globalCharacter A G R hI _ 1 (P.isAdmissible_normalizedInduction ρ ν ha)
    (P.hasKTypeMultiplicityBound_normalizedInduction ρ ν 1 hb) m Measure.haar).1

variable {n : ℕ} (Q : Fin n → ParabolicPair R)
  (σ : (a : Fin n) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup)
  (η : (a : Fin n) → (Q a).ComplexDual)

set_option maxHeartbeats 1400000 in
/-- Ordinary character comparison for imaginary induction. Neither the source
nor any proposed induction is assumed irreducible. -/
theorem normalizedInduction_isOrthogonalSumOf_of_globalCharacter_count
    (hI : R.IsInnerType) (hi : ρ.IsIrreducible) (hu : ρ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hσ : ∀ a, (σ a).IsIrreducible ∧ (σ a).IsUnitary) (hη : ∀ a X, (η a X).re = 0)
    {m : Measure G} [m.IsHaarMeasure]
    (h : HasGlobalCharacterSum R m (P.normalizedInduction ρ ν)
      (fun a => (Q a).normalizedInduction (σ a) (η a)))
    (hcount : Module.finrank ℂ (P.normalizedInduction ρ ν).commutant ≤ n) :
    (P.normalizedInduction ρ ν).IsOrthogonalSumOf
      (fun a => (Q a).normalizedInduction (σ a) (η a)) := by
  obtain ⟨r,V,hV⟩ := P.exists_isOrthogonalSumOf_normalizedInduction ρ ν hI hi hu hν
  choose s W hW using fun a => (Q a).exists_isOrthogonalSumOf_normalizedInduction
    (σ a) (η a) hI (hσ a).1 (hσ a).2 (hη a)
  refine h.isOrthogonalSumOf_of_commutant_bound (δ := W) hI
    (P.isUnitary_normalizedInduction ρ ν hI hu hν) hV
    (P.hasGlobalCharacter_normalizedInduction ρ ν hI hi hu m)
    (fun a => (Q a).isUnitary_normalizedInduction (σ a) (η a) hI (hσ a).2 (hη a)) ?_ hW
    (fun a => (Q a).hasGlobalCharacter_normalizedInduction (σ a) (η a) hI (hσ a).1 (hσ a).2 m)
    (by rwa [Fintype.card_fin])
  intro a
  let := (hσ a).1.1
  exact (Q a).nontrivial_normalizedInduction (σ a) (η a)

/-- A regular character expansion into imaginary inductions from fine basic
data, before establishing irreducibility of the proposed inductions. -/
def HasFineRegularCharacterSum (μ : Measure R.zeroGroup) (Q : Fin n → ParabolicPair R)
    (σ : (a : Fin n) → HilbertRepresentation.{v,w} (Q a).zeroLeviSubgroup)
    (η : (a : Fin n) → (Q a).ComplexDual) : Prop :=
  (∀ a, (Q a).IsFineBasicData (σ a) (η a) ∧ ∀ X, (η a X).re = 0) ∧
    HasRegularCharacterSum R μ (P.normalizedInduction ρ ν)
      (fun a => (Q a).normalizedInduction (σ a) (η a))

set_option maxHeartbeats 1200000 in
/-- For a group equal to its norm-one subgroup with zero split Lie center,
a regular character identity with fine data and the commutant bound suffice.
The resulting sum has exactly the dimension of the commutant. -/
theorem hasFineInductionSum_of_regularCharacter_count
    (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hi : ρ.IsIrreducible) (hu : ρ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hexp : P.HasFineRegularCharacterSum ρ ν μ Q σ η)
    (hcount : Module.finrank ℂ (P.normalizedInduction ρ ν).commutant ≤ n) :
    Module.finrank ℂ (P.normalizedInduction ρ ν).commutant = n ∧ P.HasFineInductionSum ρ ν n := by
  obtain ⟨hf,h⟩ := hexp
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := (R.fullSliceEquiv h₀).isHaarMeasure_map μ
  have hd (a : Fin n) : (σ a).IsIrreducible ∧ (σ a).IsUnitary :=
    ⟨(hf a).1.1.isIrreducible, (hf a).1.1.isUnitary⟩
  have hg := h.hasGlobalCharacterSum_of_innerType hI h₀ hs
    (P.hasGlobalCharacter_normalizedInduction ρ ν hI hi hu m)
    (fun a => (Q a).hasGlobalCharacter_normalizedInduction (σ a) (η a) hI (hd a).1 (hd a).2 m)
  have hsum := P.normalizedInduction_isOrthogonalSumOf_of_globalCharacter_count ρ ν Q σ η
    hI hi hu hν hd (fun a => (hf a).2) hg hcount
  have ht : P.HasFineInductionSum ρ ν n :=
    ⟨Q,σ,η,P.isUnitary_normalizedInduction ρ ν hI hu hν,hsum,hf⟩
  exact ⟨le_antisymm hcount (HasFineInductionSum.le_finrank_commutant P ρ ν ht),ht⟩

end ParabolicPair
end Langlands.RealReductive
