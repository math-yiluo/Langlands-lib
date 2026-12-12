import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Character.SeparationProof
import Langlands.Representation.Character.CornerTrace
import Langlands.Topology.LocallyProfiniteProof

/-! # Detecting finite-length representations by product characters -/

noncomputable section

namespace Langlands.KazhdanPatterson.ProductDetection

open MeasureTheory Filter _root_.Topology HarmonicAnalysis JacquetLanglands Character BaseChange

private theorem replace_coordinates {ι J : Type} [Fintype ι] [Fintype J] [Nonempty J]
    {G : ι → Type} [∀ i, One (G i)] (S : ∀ i, Set (G i))
    (f : ∀ i, J → G i → ℂ) (d : ι → J → ℕ) (hd : ∀ i j, 0 < d i j)
    (h : ∀ i (a : J → ℂ), (∀ x ∈ S i, ∑ j, f i j x * a j = 0) →
      ∑ j, (d i j : ℂ) * a j = 0) :
    ∃ x : ∀ i, G i, (∀ i, x i ∈ S i) ∧ ∑ j, ∏ i, f i j (x i) ≠ 0 := by
  classical
  have step (s : Finset ι) : ∃ x : ∀ i, G i, (∀ i ∈ s, x i ∈ S i) ∧
      ∑ j, ∏ i, (if i ∈ s then f i j (x i) else (d i j : ℂ)) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, by simp, ?_⟩
      simp only [Finset.notMem_empty, ite_false]
      have hp : 0 < ∑ j, ∏ i, d i j :=
        Finset.sum_pos (fun j _ => Finset.prod_pos fun i _ => hd i j) Finset.univ_nonempty
      exact_mod_cast hp.ne'
    | @insert i s hi ih =>
      obtain ⟨x, hx, hn⟩ := ih
      let a (j : J) := ∏ l ∈ Finset.univ.erase i,
        if l ∈ s then f l j (x l) else (d l j : ℂ)
      have ha : ∑ j, (d i j : ℂ) * a j ≠ 0 := by
        convert hn using 1
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_right hi]
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ S i, ∑ j, f i j y * a j ≠ 0 := by
        by_contra! hzero
        exact ha (h i a hzero)
      refine ⟨Function.update x i y, ?_, ?_⟩
      · intro l hl
        by_cases he : l = i
        · subst l
          simpa using hy
        · rw [Function.update_of_ne he]
          exact hx l ((Finset.mem_insert.mp hl).resolve_left he)
      · convert hy' using 1
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left (Finset.mem_insert_self _ _),
          Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro l hl
        have he := (Finset.mem_erase.mp hl).1
        simp [he]
  simpa using step Finset.univ

section Single

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private theorem common_fixed {J : Type} [Finite J] (V : J → ModuleCat.{0} ℂ)
    (ρ : ∀ j, Representation ℂ G (V j)) (ha : ∀ j, IsAdmissible (ρ j))
    (hn : ∀ j, Nontrivial (V j)) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U ∧
      ∀ j, 0 < Module.finrank ℂ (fixedVectors (ρ j) K.toSubgroup) := by
  choose v hv using fun j => exists_ne (0 : V j)
  choose L hL using fun j => (ha j).1 (v j)
  obtain ⟨K, hK, hsub⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
    Topology.isLocallyProfinite_of_mathlib).2 _ (inter_mem hU
      (iInter_mem.mpr fun j => (L j).mem_nhds_one))
  refine ⟨K, hK, fun _ hg => (hsub hg).1, fun j => ?_⟩
  have := (ha j).2 K
  have hfix : v j ∈ fixedVectors (ρ j) K.toSubgroup := fun k =>
    hL j ⟨k, Set.mem_iInter.mp (hsub k.property).2 j⟩
  have : Nontrivial (fixedVectors (ρ j) K.toSubgroup) :=
    ⟨⟨⟨v j, hfix⟩, 0, fun he => hv j (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private theorem integral_fixed {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ha : IsAdmissible ρ) (θ : G → ℂ)
    (hθ : ∀ f : SchwartzBruhat G, distribution μ ρ ha f = ∫ g, f g * θ g ∂μ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    (∫ g in (K : Set G), θ g ∂μ) = (μ.real (K : Set G) : ℂ) *
      Module.finrank ℂ (fixedVectors ρ K.toSubgroup) := by
  rw [← distribution_subgroupIndicator μ ρ ha K hK, hθ,
    ← integral_indicator K.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with g
  change _ = (K : Set G).indicator (fun _ => (1 : ℂ)) g * θ g
  by_cases hg : g ∈ (K : Set G) <;> simp [hg]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem integrate_relation {J : Type} [Fintype J] (S : Set G) (hs : ∀ᵐ g ∂μ, g ∈ S)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (θ : J → G → ℂ)
    (hθ : ∀ j, LocallyIntegrable (θ j) μ) (d : J → ℕ)
    (hd : ∀ j, (∫ g in (K : Set G), θ j g ∂μ) = (μ.real (K : Set G) : ℂ) * d j)
    (a : J → ℂ) (h : ∀ g ∈ S ∩ (K : Set G), ∑ j, θ j g * a j = 0) :
    ∑ j, (d j : ℂ) * a j = 0 := by
  have hpos : (μ.real (K : Set G) : ℂ) ≠ 0 := by
    exact_mod_cast ENNReal.toReal_ne_zero.mpr
      ⟨K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩, hK.measure_lt_top.ne⟩
  apply mul_left_cancel₀ hpos
  rw [mul_zero, Finset.mul_sum]
  calc
    _ = ∑ j, ∫ g in (K : Set G), θ j g * a j ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const, hd, mul_assoc]
    _ = ∫ g in (K : Set G), ∑ j, θ j g * a j ∂μ := by
      rw [integral_finsetSum _ fun j _ => ((hθ j).integrableOn_isCompact hK).mul_const (a j)]
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem K.isOpen.measurableSet] with g hg hg'
      exact h g ⟨hg, hg'⟩

end Single

/-- The factorwise character hypothesis for product detection. The set is conull
for the Borel Haar measure and every irreducible admissible character has a
locally integrable representative giving its local values on this set. -/
def HasCharacterDensitiesOn (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (S : Set G) : Prop :=
  letI := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  (∀ᵐ g ∂(Measure.haar : Measure G), g ∈ S) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (ha : IsAdmissible ρ), ρ.IsIrreducible → ∃ θ : G → ℂ,
      LocallyIntegrable θ Measure.haar ∧
      (∀ f : SchwartzBruhat G, distribution Measure.haar ρ ha f =
        ∫ g, f g * θ g ∂Measure.haar) ∧
      ∀ g ∈ S, HasCharacterValue ρ ha g (θ g)

section Product

variable {k : ℕ} (H : Fin k → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, SecondCountableTopology (H i)]

set_option maxHeartbeats 1000000 in
/-- A nonzero admissible finite-length representation of a nonempty finite product
has a nonzero character value arbitrarily close to one on the product of conull
sets, provided irreducible admissible characters of each factor are locally
integrable densities giving local character values there. -/
theorem exists_product_character (hk : 0 < k) (S : ∀ i, Set (H i))
    (hS : ∀ i, HasCharacterDensitiesOn (H i) (S i))
    (U : ∀ i, Set (H i)) (hU : ∀ i, U i ∈ 𝓝 1)
    (J : SmoothRep.{0, 0, 0} ℂ (∀ i, H i)) (ha : J.IsAdmissible)
    (hl : J.HasFiniteLength) (hn : Nontrivial J) :
    ∃ (x : ∀ i, H i) (a : ℂ), (∀ i, x i ∈ S i ∩ U i) ∧ a ≠ 0 ∧
      HasCharacterValue J.representation ha x a := by
  classical
  let : MeasurableSpace (∀ i, H i) := borel _
  have : BorelSpace (∀ i, H i) := ⟨rfl⟩
  obtain ⟨r, σ, hσ, hi, -, hsum⟩ := exists_irreducible_subquotients_distribution_sum J ha hl
  have : Nonempty (Fin r) := by
    by_contra! h
    obtain ⟨K, hK, -, hp⟩ := common_fixed (fun _ : Unit => ModuleCat.of ℂ J)
      (fun _ => J.representation) (fun _ => ha) (fun _ => hn) univ_mem
    let μ : Measure (∀ i, H i) := Measure.haar
    have hz := (distribution_subgroupIndicator μ J.representation ha K hK).symm
    rw [hsum μ, Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply] at hz
    have hpos : (μ.real (K : Set (∀ i, H i)) : ℂ) ≠ 0 := by
      exact_mod_cast ENNReal.toReal_ne_zero.mpr
        ⟨K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩, hK.measure_lt_top.ne⟩
    exact mul_ne_zero hpos (Nat.cast_ne_zero.mpr (hp ()).ne') hz
  choose V ρ hρ he using fun j => TensorDecomposition.exists_fin_factorization k hk H
    (σ j) (σ j).representation (hσ j) (hi j)
  let : ∀ i, MeasurableSpace (H i) := fun i => borel _
  have : ∀ i, BorelSpace (H i) := fun i => ⟨rfl⟩
  choose θ hint hdist hval using fun i j => (hS i).2 (V j i) (ρ j i) (hρ j i).1 (hρ j i).2
  choose K hK hKU hp using fun i => common_fixed (fun j => V j i) (fun j => ρ j i)
    (fun j => (hρ j i).1) (fun j => CharacterSeparation.nontrivial_of_isIrreducible
      (hρ j i).2) (hU i)
  obtain ⟨x, hx, hne⟩ := replace_coordinates (fun i => S i ∩ (K i : Set (H i))) θ _ hp
    (fun i => integrate_relation Measure.haar (S i) (hS i).1 (K i) (hK i) (θ i) (hint i) _
      (fun j => integral_fixed Measure.haar (ρ j i) (hρ j i).1 (θ i j) (hdist i j) (K i) (hK i)))
  refine ⟨x, _, fun i => ⟨(hx i).1, hKU i (hx i).2⟩, hne, fun μ _ => ?_⟩
  rw [hsum μ]
  apply hasLocalValue_sum μ _ x (fun j => ∏ i, θ i j (x i))
  intro j
  have ht := hasTwistedCharacterValue_external (ρ j) (fun i => (hρ j i).1) (fun _ => 1)
    x (fun i => θ i j (x i)) (fun i => (hasTwistedCharacterValue_one_iff _ _ _ _).mpr
      (hval i j (x i) (hx i).1))
  rw [PiTensorProduct.map_one, hasTwistedCharacterValue_one_iff] at ht
  obtain ⟨e⟩ := he j
  exact ((hasCharacterValue_iff_of_equivariant (σ j).representation (hσ j) _ _ e.toLinearEquiv
    (fun g v => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v)
    x _).mpr ht) μ

end Product
end Langlands.KazhdanPatterson.ProductDetection
