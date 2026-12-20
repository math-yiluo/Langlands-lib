import Langlands.Covering.KazhdanPatterson.KPLeviBlockDiscreteness
import Langlands.Covering.KazhdanPatterson.KPLeviPartialPairing

/-! # Genuine block summands detected by cyclic coefficients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Analysis Global GeneralLinear KTheory
open Covering.GenuineAutomorphic BlockQuotientMeasure
open NormalizedTwoCocycle.Extension (inl)
open scoped _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction

private theorem discrete_partial_of_coefficients
    {k : ℕ} {H : Fin k → Type} [∀ i, Group (H i)] {Δ : ∀ i, Subgroup (H i)}
    [∀ i, MeasurableSpace (LeftCosetSpace (Δ i))] (D : ∀ i, BlockQuotientMeasure (Δ i))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M U A : Type} [Group M] [Group U] [Group A] (ξ : Representation ℂ M E)
    (α : U →* M) (β : U →* ∀ i, H i) (i : Fin k) (L : Subgroup (H i)) (j : L →* M)
    (χ : A → ℂ) (ι : A →* H i) (δ : A →* M)
    (hc : ∀ a, ∃ p, β p = Pi.mulSingle i (ι a) ∧ α p = δ a)
    (hs : ∀ g : L, ∃ p, β p = Pi.mulSingle i g.val ∧ α p = j g)
    (hd : ∀ w : Lp ℂ 2 (D i).ν,
      (∀ a, blockQuotientL2Action (D i).ν (D i).hν (ι a) w = χ a • w) →
      HasFiniteCyclicCoefficients ((blockQuotientL2Action (D i).ν (D i).hν).comp L.subtype) w →
      w ∈ discretePart (blockQuotientL2Action (D i).ν (D i).hν))
    (J : E →L[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν))
    (he : ∀ p x, J (ξ (α p) x) = translate D (β p) (J x))
    (hu : ∀ g x, ‖ξ g x‖ = ‖x‖) (z : E) (hg : ∀ a, ξ (δ a) z = χ a • z)
    (hf : HasFiniteCyclicCoefficients (ξ.comp j) z) :
    letI : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
    ∀ v, partialBlockPairing (fun t => (D t).ν) v i (J z) ∈
      discretePart (blockQuotientL2Action (D i).ν (D i).hν) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  intro v
  let T := partialBlockPairing (fun t => (D t).ν) v i
  let ρ := blockQuotientL2Action (D i).ν (D i).hν
  have ht (p) (g : H i) (hp : β p = Pi.mulSingle i g) (x : E) :
      T (J (ξ (α p) x)) = ρ g (T (J x)) := by
    rw [he, hp]
    exact partialBlockPairing_translate D v i g (J x)
  refine hd (T (J z)) ?_ ?_
  · intro a
    obtain ⟨p,hp,ha⟩ := hc a
    have h := ht p (ι a) hp z
    rw [ha,hg,map_smul,map_smul] at h
    exact h.symm
  · refine hf.map (σ := ρ.comp L.subtype) (fun _ x => hu _ x)
      (fun g x => Lp.norm_compMeasurePreserving x ((D i).hν g.val)) (T ∘L J) ?_
    intro g x
    obtain ⟨p,hp,ha⟩ := hs g
    have h := ht p g.val hp x
    rw [ha] at h
    exact h

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
  {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "G" => coveredBlock P B
local notation "N" => coveredBlockPowerSubgroup P B n
local notation "Γ" => C.coveredBlockAutomorphicSubgroup B
local notation "κ" => coveredLeviCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum)

/-- Inclusion of the determinant-power subgroup of one block into the covered Levi. -/
def powerBlockInclusion (i : Fin B.length) : (N) i →* coveredLevi P B :=
  ((G) i).subtype.comp ((N) i).subtype

/-- The finite cyclic coefficient condition on each individual power subgroup. -/
def HasFiniteBlockCoefficients (ξ : Representation ℂ (coveredLevi P B) R) (z : R) : Prop :=
  ∀ i, HasFiniteCyclicCoefficients (ξ.comp (C.powerBlockInclusion B i)) z

theorem powerBlockTuple_mulSingle (i : Fin B.length) (g : (N) i) :
    C.powerBlockTuple B (Pi.mulSingle i g) = Pi.mulSingle i g.val := by
  funext j
  change (Pi.mulSingle (M := fun j => (N) j) i g j).val = _
  by_cases h : j = i
  · subst j; simp only [Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h]
  rfl

variable [CompleteSpace R]

/-- Power-equivariant pullback sends a genuine vector satisfying the coefficient
condition to a vector with discrete contractions. -/
theorem discrete_contractions {ξ : Representation ℂ (coveredLevi P B) R}
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    (hu : ∀ g x, ‖ξ g x‖ = ‖x‖) (z : R) (hg : ∀ a, ξ ((κ) a) z = (C.ε.val a : ℂ) • z)
    (hf : C.HasFiniteBlockCoefficients B ξ z) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
    ∀ (D : ∀ i, BlockQuotientMeasure ((Γ) i))
      (J : R →L[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν)),
      (∀ p x, J (ξ (C.powerBlockProduct B p) x) = translate D (C.powerBlockTuple B p) (J x)) →
      letI : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
      ∀ i v, partialBlockPairing (fun j => (D j).ν) v i (J z) ∈
        discretePart (blockQuotientL2Action (D i).ν (D i).hν) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
  intro D J he
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  intro i
  exact discrete_partial_of_coefficients D ξ (C.powerBlockProduct B) (C.powerBlockTuple B)
    i ((N) i) (C.powerBlockInclusion B i) (fun a => C.ε.val a) (C.blockCoeffHom B i) (κ)
    (C.coefficient_powerBlockTuple B i)
    (fun g => ⟨_, C.powerBlockTuple_mulSingle B i g, C.powerBlockProduct_mulSingle B i g⟩)
    (C.mem_block_discretePart B hr h1 i (D i)) J he hu z hg (hf i)

/-- Select genuine irreducible block summands and a nonzero equivariant
multilinear map using one vector with finite cyclic coefficients. -/
theorem globalBlockMap_of_finiteCoefficients {ξ : Representation ℂ (coveredLevi P B) R}
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    (hu : ∀ g x, ‖ξ g x‖ = ‖x‖) (Z : Submodule ℂ R) [CompleteSpace Z]
    (hZ : ∀ g x, x ∈ Z → ξ g x ∈ Z)
    (hg : ∀ a, ∀ z ∈ Z, ξ ((κ) a) z = (C.ε.val a : ℂ) • z)
    (z : R) (hz : z ∈ Z) (hf : C.HasFiniteBlockCoefficients B ξ z) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
    ∀ (D : ∀ i, BlockQuotientMeasure ((Γ) i))
      (J : R →L[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν)),
      (∀ p x, J (ξ (C.powerBlockProduct B p) x) = translate D (C.powerBlockTuple B p) (J x)) →
      J z ≠ 0 → ∃ S, C.HasGlobalBlockMap B S ξ Z := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
  intro D J he hn
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  let : ∀ i, SigmaFinite (D i).ν := fun i => inferInstance
  let ρ := fun i => blockQuotientL2Action (D i).ν (D i).hν
  have hd := C.discrete_contractions B hr h1 hu z (fun a => hg a z hz) hf D J he
  obtain ⟨W,v,hW,hv,hv'⟩ := pairing_of_discrete_partialBlockPairing (fun i => (D i).ν) ρ hd hn
  have hm : HasEquivariantBlockMap ρ W ξ Z (C.powerBlockProduct B) (C.powerBlockTuple B) :=
    HasEquivariantBlockMap.of_l2Pairing (fun p i => (D i).hν (C.powerBlockTuple B p i))
      (fun _ _ _ => rfl) (fun _ => inner_map_map_of_norm hu _) hZ (J ∘L Z.subtypeL)
      (fun p x => he p x) ⟨⟨z,hz⟩,v,hv,hv'⟩
  have hgen (i) (x) (hx : x ∈ W i) (a) :
      ρ i (C.blockCoeffHom B i a) x = (C.ε.val a : ℂ) • x := by
    obtain ⟨p,hp,ha⟩ := C.coefficient_powerBlockTuple B i a
    exact hm.scalar i (hW i) (fun g y => Lp.norm_compMeasurePreserving y ((D i).hν g))
      (C.blockCoeffHom_central B i a) p hp (by rw [ha]; exact hg a) x hx
  exact ⟨fun i => ⟨(D i).ν,(D i).hν,(D i).hfin,(D i).hne,W i,hgen i,hW i⟩,hm⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
