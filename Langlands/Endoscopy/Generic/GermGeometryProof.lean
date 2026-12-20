import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Tempered.OrbitalTransferProof

/-! # Construction of the germ comparison from quotient orbit data -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open MulAction HarmonicAnalysis.Distribution Set
universe g i v o k r

/-- Convert one orbit decomposition into the finite cone, the family of regular
measures and the support exclusions for the Whittaker tests. -/
private theorem fiber_data
    {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y]
    {b : ℕ} {f : A.Y → Fin b → F} (hf : A.OrbitFiber f) :
    A.D.InvariantFiber (G := G) f ∧ A.Orbital ∧
    (∀ a, InvariantOrbital G (A.x a) (A.D.regular a)) ∧
    ∀ a U χ, GermModel.Lattices.{g,i,v,o,k,r} A a U χ →
      GermModel.AtOrbit.{g,i,v,o,k,r} A a U χ := by
  classical
  let := t2Space_of_finiteDimensional F A.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  have := A.totallyDisconnectedSpace
  obtain ⟨hc, hinv, z, hN, hopen, hdist, hsep, hq, hl⟩ := hf
  let N := f ⁻¹' {f 0}
  have hclosed : IsClosed N := isClosed_singleton.preimage hc
  have hr (a) : orbit G (A.x a) ⊆ N := by
    rw [show N = _ from hN]
    exact (subset_iUnion (fun a => orbit G (A.x a)) a).trans subset_union_left
  have hk (j) : orbit G (z j) ⊆ N := by
    rw [show N = _ from hN]
    exact (subset_iUnion (fun j => orbit G (z j)) j).trans subset_union_right
  obtain ⟨ho, hreg, hsr, hsk, havoid⟩ :=
    quotientOrbits A z N hclosed hr hk hopen hdist hsep hq hl
  refine ⟨⟨hc, hinv, ⟨hclosed, ?_⟩, A.reg, A.lower⟩, ho, hreg,
    fun a _ _ h => ⟨(havoid a).1, (havoid a).2, h⟩⟩
  let S := Finset.univ.image A.x ∪ Finset.univ.image z
  have hmem (y : A.Y) : y ∈ S ↔ (∃ a, A.x a = y) ∨ ∃ j, z j = y := by
    simp [S]
  have hw (y : A.Y) (hy : y ∈ S) : ∃ D : Distribution A.Y,
      D ∈ range A.D.regular ∪ range A.D.lower ∧ OrbitSupport G y D := by
    rcases (hmem y).mp hy with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨A.D.regular a, Or.inl ⟨a, rfl⟩, hsr a⟩
    · exact ⟨A.D.lower j, Or.inr ⟨j, rfl⟩, hsk j⟩
  choose! L hL using hw
  refine ⟨S, L, ?_, ?_⟩
  · rw [hN]
    ext y
    simp only [mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨a, ha⟩ | ⟨j, hj⟩)
      · exact ⟨_, (hmem _).mpr (Or.inl ⟨a, rfl⟩), ha⟩
      · exact ⟨_, (hmem _).mpr (Or.inr ⟨j, rfl⟩), hj⟩
    · rintro ⟨x, hx, hy⟩
      rcases (hmem x).mp hx with ⟨a, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨a, hy⟩
      · exact Or.inr ⟨j, hy⟩
  · intro x hx
    obtain ⟨hm, hs, hp⟩ := hL x hx
    exact ⟨hm, (support_subset_iff_mem_supportedOn isClosed_closure _).mp hs.subset,
      subset_closure.trans hs.symm.subset, hp⟩

theorem germGeometry : GermGeometryStatement := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ _ ν _
    I J π σ O _ P _ A B _ _ _ _ U χ U' χ' a₀ forms Δ b b' f f' R X Z M rank q₀ c
    hA hB hU hU' hK hΔ hv hi hd hd' hM hc hnorm hr hx hz
  obtain ⟨hf, ho, hreg, ha⟩ := fiber_data A hA
  obtain ⟨hf', -, hreg', hb⟩ := fiber_data B hB
  let t : ℕ → Fˣ := fun n => (c ^ 2) ^ n
  have ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0) := by
    simpa only [t, Units.val_pow_eq_pow_val] using hc
  have htrans := orbitalTransfer ψ μ ν A.symm A.nondeg A.dY B.symm B.nondeg B.dY
    A.D B.D Δ X Z A.e B.e M rank f f' q₀ c hv hi hd hd' hM hf hf' hc hnorm hr hx hz t
  refine ⟨hreg, hreg', ⟨A, B, a₀, ha _ _ _ hU, fun a => hb _ _ _ (hU' a),
      ho, forms, hK, Δ, hΔ, t, ht, LieMatches X Z, htrans⟩,
    rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

end Langlands.Endoscopy.Generic
