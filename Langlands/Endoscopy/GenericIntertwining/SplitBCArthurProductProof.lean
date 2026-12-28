import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationProof
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Correspondence.HenniartUnramified.Extension

/-! # Proof of `SplitBCArthurProductStatement`

The first conjunct of `ClassicalModelProductStatement`, at `F₀ = F` and the representation
`π_{s₀}`, reduces the product law to its two same-Levi instances. The multiplicativity
instance is the hypothesis `Rπ.MultiplicativeOn` at `(std c₁).toLevi`, `r.pullback` and
`t.pullback`, which lie in `P(M₁)`. The conjugation instance is
`SplitBCNormalizedConjugationStatement` for the lift `r` at `r.pullback`, `t.pullback`,
`(std c₂).toLevi` and `s.pullback`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u v a y

/-- A standard parabolic decomposition lies in the set of parabolic decompositions with its
Levi factor (witness `g = 1`). -/
private theorem toLevi_mem_parabolicsWithLevi {G : Type*} [Group G] [TopologicalSpace G]
    {ι : Type*} (std : ι → Parabolic G) (i : ι) :
    (std i).toLevi ∈ parabolicsWithLevi std (std i).M := by
  refine ⟨i, 1, ?_, ?_, ?_⟩ <;> ext g <;> simp

/-- For a Weyl lift `x : Lift (std i) (std j)`, the decomposition `x̃⁻¹ (std j) x̃` lies in
the set of parabolic decompositions with Levi factor `(std i).M` (witness `g = x̃⁻¹`). -/
private theorem pullback_mem_parabolicsWithLevi {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {ι : Type*}
    (std : ι → Parabolic G) (i j : ι) (x : Lift (std i) (std j)) :
    x.pullback ∈ parabolicsWithLevi std (std i).M :=
  ⟨j, x.rep⁻¹, conjugateSubgroup_eq _ x.levi_iff, rfl, rfl⟩

/-- A signed permutation relating two Levi data carries the split central cocharacters of
the first onto those of the second. -/
private theorem act_mem_splitCenter_iff {k : Kind} {n : ℕ} {L M : Levi k n} {w : Signed n}
    (h : L.Relative M w) (x : Lattice n) : w.act x ∈ M.splitCenter ↔ x ∈ L.splitCenter := by
  constructor
  · rintro ⟨he, hp⟩
    refine ⟨Coroot.act_injective w (by rw [h.2.1, he]), fun z hz => ?_⟩
    rw [← w.dotProduct_act z x]
    exact hp _ (h.2.2 ▸ Finset.mem_image_of_mem w.act hz)
  · rintro ⟨he, hp⟩
    refine ⟨by rw [← h.2.1, he], fun z hz => ?_⟩
    rw [← h.2.2] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [Signed.dotProduct_act, hp _ hy]

/-- `ClassicalModelProductStatement` and `SplitBCNormalizedConjugationStatement` imply
`SplitBCArthurProductStatement`. -/
theorem splitBCArthurProduct_of
    (model : ClassicalModelProductStatement.{u,v,a,u,u,y})
    (conj : SplitBCNormalizedConjugationStatement.{u,v,y}) :
    SplitBCArthurProductStatement.{u,v,a,y} := by
  intro p _ F ψ C ψF μF N b n c₁ c₂ c₃ wt pair cont K
  let _ := PadicClassical.baseAlgebra F F.Carrier
  intro hform w w' hAw hAw' hrel hrel' P x c A R hW hFold S hS m φ hφ ρ ξ τ Mo hst J
    hJp hJpin hJs hJt r s t hr hs ht pr V _ _ π Jπ Jπ' s₀ hK hKo hrK hIw hadm hirr hocc
    hM₁ hR₁ hM₂ hR₂ Rπ Rπ' hmult B
  have hirr' : (unramifiedTwist π (splitBCBlockValuation F b c₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀).IsIrreducible :=
    Langlands.FiniteRepresentation.SplitDegree.isIrreducible_twist _ π hirr
  have hD := toLevi_mem_parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d) c₁
  have hr' := pullback_mem_parabolicsWithLevi
    (fun d => SplitBC.standardParabolic (b := b) F d) c₁ c₂ r
  have ht' := pullback_mem_parabolicsWithLevi
    (fun d => SplitBC.standardParabolic (b := b) F d) c₁ c₃ t
  have hmul := hmult _ hD _ hr' _ ht'
  have hconj := conj F b n c₁ c₂ μF N wt pair cont w r K π Jπ Jπ' s₀ hr.1
    (act_mem_splitCenter_iff hrel) hK hKo hrK hIw hadm hirr hM₁ hR₁ hM₂ hR₂
    r.pullback t.pullback (SplitBC.standardParabolic (b := b) F c₂).toLevi s.pullback
    r.transports_pullback pr.transports_pullback
  exact (model F (baseExtension F) ψ C).1 F b n c₁ c₂ c₃ hform w w' hAw hAw' hrel hrel'
    P x c A R hW hFold S hS φ hφ ρ ξ τ Mo hst J hJp hJpin hJs hJt r s t hr hs ht pr
    _ hirr' hocc Rπ Rπ' hmul hconj

/-- AGIKMS, Proposition 1.7.2 for the split symplectic and odd special orthogonal
groups, assuming multiplicativity of Arthur's normalized same-Levi operators. -/
theorem splitBCArthurProduct : SplitBCArthurProductStatement.{u,v,a,y} :=
  splitBCArthurProduct_of classicalModelProduct.{u,v,a,u,u,y} splitBCNormalizedConjugation.{u,v,y}

end Langlands.Endoscopy.GenericIntertwining
