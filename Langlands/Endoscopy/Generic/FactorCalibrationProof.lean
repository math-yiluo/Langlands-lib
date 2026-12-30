import Langlands.Endoscopy.Generic.FactorCalibration
import Langlands.Endoscopy.Generic.TensorCoefficientProof
import Langlands.Endoscopy.Generic.TensorComparisonProof
import Langlands.Endoscopy.Generic.TensorAveragingProof
import Langlands.Endoscopy.Generic.TensorChartsProof
import Langlands.Endoscopy.Generic.TensorCosetsProof
import Langlands.Endoscopy.Generic.TensorTransferProof
import Langlands.Endoscopy.Generic.OrbitSymmetryProof
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Tempered.WhittakerRayProof
import Langlands.Endoscopy.Tempered.OrbitalTransferProof

/-! # Connected comparison from separate regular orbit calculations -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
namespace FactorCalibration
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

end FactorCalibration
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
open LocalClassField Packet ECR ClassicalPacket FactorCalibration

universe u v w i g r o j b h z e a m p q k l d n s t y

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- Calibrate the source ray with the Whittaker factor, then pass from
factorwise transfer to the averaged comparison. -/
theorem factorCalibration :
    FactorCalibrationStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} := by
  intro p₀ _ F C S P X w' s₀ D U V N data src pos neg
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let M := fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)
  cases data with
  | mk gr gr₁ gr₂ gr₃ _ _ _ ψ dF O _ R _ R' _ plus minus A B B' _ _ _ _ _ _
      a₀ b₀ b₁ b₂ f f₁ f₂ I Y Z Z' r₁ r₂ q₀ c C₀ C₁ C₂
      W W₁ W₂ _ _ _ _ _ _ _ _ _ τ τ₁ τ₂ Q Q' Δ Λ t δ weights E J J'
      htr hτ hτ₁ hτ₂ hε hw hs hΛ hs₁ hs₂ hA hB hB' hU hV hN hv hi hd hd₁ hd₂
      hM hc hnorm hshift he he₁ he₂ h₁ h₂ =>
    obtain ⟨hf, ho, hr, ha⟩ := fiber_data.{h,j,z,m,k,n} A hA
    obtain ⟨hf₁, -, hr₁, hb⟩ := fiber_data.{h,j,z,p,l,s} B hB
    obtain ⟨hf₂, -, hr₂, hb'⟩ := fiber_data.{h,j,z,q,d,t} B' hB'
    obtain ⟨T, -⟩ := tensorCoefficient.{h,h,j,j,z,z,p,q,l,d,s,t} ψ D.pos.μ D.neg.μ
      D.pos.Q.characters D.neg.Q.characters D.tensor.adm D.tensor.irr B B'
    let := t2Space_of_finiteDimensional F.Carrier B.Y
    let := t2Space_of_finiteDimensional F.Carrier B'.Y
    let := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
    let : MulAction (D.pos.G × D.neg.G) (B.Y × B'.Y) := T.model.act
    let Λ' := fun x => (Δ.epsilon : ℂ) * Λ x
    obtain ⟨hSlices, -, ⟨_, forms, hK, -, -, hΔ, -⟩, -⟩ :=
      whittakerRay F.canonicalTopologicalData ψ dF A.β T.model.β B.β B'.β C₀ C₁ C₂ htr
        (LinearEquiv.refl F.Carrier (B.Y × B'.Y)) (fun _ _ => rfl)
        τ τ₁ τ₂ hτ hτ₁ hτ₂ Δ hε (Y q₀) A.D c a₀ Λ t δ weights hw hs hΛ
    have transfer := tensorTransfer ψ X.μ D.pos.μ D.neg.μ X.Q.characters D.pos.Q.characters
      D.neg.Q.characters D.tensor.adm D.tensor.irr A B B' T Z Z'
    obtain ⟨P₀, hp⟩ := transfer.1
    obtain ⟨hvalue, ht⟩ := transfer.2 P₀ hp
    obtain ⟨hvol, hint⟩ := tensorCosets ψ Y Z Z' P₀ A.dY.measure
      (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      B.symm B.nondeg B.dY B'.symm B'.nondeg B'.dY T.symm T.nondeg T.d
      (Δ.epsilon : ℂ)⁻¹ T.measure hvalue hv hi
    have heps : Λ' a₀ = (Δ.epsilon : ℂ) := by simp only [Λ', hΛ, mul_one]
    rw [← heps] at hint
    have hcharts := tensorCharts (F := F.Carrier) Y Z Z' P₀ A.e B.e B'.e
      A.D.dim B.D.dim B'.D.dim M (by rw [← B.one]; exact B.e.map_source B.zero)
      (by rw [← B'.one]; exact B'.e.map_source B'.zero) (fun _ _ => rfl) hp hvalue hM
    obtain ⟨-, htrans⟩ := ht Y M f f₁ f₂ a₀ forms Λ' r₁ r₂ q₀ c hK hΔ hvol hint hd hd₁ hd₂
      hcharts hf hf₁ hf₂ hc hnorm hshift hSlices hs₁ hs₂
    let seq := fun i : ℕ => (c ^ 2) ^ i
    have havg := tensorAveraging X w' D U V N ψ A B B' T E J J' Y Z Z' P₀ seq Λ'
      he he₁ he₂ hvalue h₁ h₂ (htrans seq)
    refine tensorComparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t}
      X w' D U V N ψ plus minus A B B' T f₁ f₂ a₀ forms Λ' seq (LieMatches Y P₀) ho
      (ha a₀ _ _ ⟨hU, src⟩) (fun x => hb x _ _ ⟨hV x, pos (plus x)⟩)
      (fun x => hb' x _ _ ⟨hN x, neg (minus x)⟩) hf₁ hf₂ ?_ ?_ ?_ hK hΔ ?_ havg
    · obtain ⟨h, he, hβ, hact, hx⟩ := he
      exact orbitSymmetry A U.c E inferInstance h he hβ hact hx hr
    · obtain ⟨h, he, hβ, hact, hx⟩ := he₁
      exact orbitSymmetry B V.c J inferInstance h he hβ hact hx hr₁
    · obtain ⟨h, he, hβ, hact, hx⟩ := he₂
      exact orbitSymmetry B' N.c J' inferInstance h he hβ hact hx hr₂
    · simpa only [seq, Units.val_pow_eq_pow_val] using hc

end Langlands.Endoscopy.Generic
