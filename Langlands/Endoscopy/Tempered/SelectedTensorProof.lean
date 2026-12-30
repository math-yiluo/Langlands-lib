import Langlands.Endoscopy.Tempered.SelectedTensorStatement
import Langlands.Endoscopy.Tempered.InducedOrbitProof
import Langlands.Endoscopy.Generic.TensorRegularProof
import Langlands.Endoscopy.Generic.TensorTransferProof

/-! # Regular test on the selected induction and a pair of packets -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open Langlands.Endoscopy.Generic Induction MulAction Set HarmonicAnalysis.Distribution

universe u v w i g r o a j x k s t h j' b' v' e' p q m d l l' n n₁ n₂ z

private theorem orbit_data
    {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y]
    {b : ℕ} {f : A.Y → Fin b → F} (hf : A.OrbitFiber f) :
    A.D.InvariantFiber (G := G) f ∧
    ∀ a U χ, GermModel.Lattices.{g,i,v,o,k,r} A a U χ →
      GermModel.AtOrbit.{g,i,v,o,k,r} A a U χ := by
  let := t2Space_of_finiteDimensional F A.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  let := A.totallyDisconnectedSpace
  obtain ⟨hc, hi, y, he, ho, hd, hs, hr, hl⟩ := hf
  let N := f ⁻¹' {f 0}
  have hN : IsClosed N := isClosed_singleton.preimage hc
  have h₁ (a) : orbit G (A.x a) ⊆ N := by
    rw [show N = _ from he]
    exact (subset_iUnion (fun i => orbit G (A.x i)) a).trans subset_union_left
  have h₂ (j) : orbit G (y j) ⊆ N := by
    rw [show N = _ from he]
    exact (subset_iUnion (fun i => orbit G (y i)) j).trans subset_union_right
  obtain ⟨_, _, hreg, hlow, avoid⟩ := quotientOrbits A y N hN h₁ h₂ ho hd hs hr hl
  refine ⟨⟨hc, hi, ⟨hN, ?_⟩, A.reg, A.lower⟩, fun a _ _ h => ⟨(avoid a).1, (avoid a).2, h⟩⟩
  -- Lower indices can repeat a representative. Choose a distribution per point.
  let S := range A.x ∪ range y
  have fin : S.Finite := (finite_range _).union (finite_range _)
  have pick (x) (hx : x ∈ S) : ∃ L : Distribution A.Y,
      L ∈ range A.D.regular ∪ range A.D.lower ∧ OrbitSupport G x L := by
    rcases hx with (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl ⟨a, rfl⟩, hreg a⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, hlow j⟩
  choose! L hL using pick
  refine ⟨fin.toFinset, L, ?_, ?_⟩
  · ext x
    rw [he]
    simp only [mem_union, mem_iUnion, fin.mem_toFinset]
    constructor
    · rintro (⟨a, h⟩ | ⟨j, h⟩)
      · exact ⟨_, Or.inl ⟨a, rfl⟩, h⟩
      · exact ⟨_, Or.inr ⟨j, rfl⟩, h⟩
    · rintro ⟨w, (⟨a, rfl⟩ | ⟨j, rfl⟩), h⟩
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨j, h⟩
  · intro x hx
    obtain ⟨hm, heq, hinv⟩ := hL x (fin.mem_toFinset.mp hx)
    exact ⟨hm, (support_subset_iff_mem_supportedOn isClosed_closure _).mp heq.subset,
      subset_closure.trans heq.symm.subset, hinv⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem scaled_match
    {P : TablePlace.{u,v,w,i,g,r,o,a}} [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H] [SigmaCompactSpace P.H] [P.haar.Regular] [P.haar.IsMulRightInvariant]
    (X : P.TensorPackets.{u,v,w,i,g,r,o,a,h,j',b',v',e',p,q})
    [X.left.μ.IsMulRightInvariant] [X.right.μ.IsMulRightInvariant]
    [NonarchimedeanGroup (X.left.G × X.right.G)]
    (Y : P.SelectedSource.{u,v,w,i,g,r,o,a,j,x,t})
    (D : ∀ b, Splitting.{g,max g x,s,k} (Y.Y b))
    (ψ : UnitaryAdditiveCharacter X.F) {O : Type m} [Fintype O]
    (A : GermModel.{g,max j k,s,m,d} ψ P.haar (occurrenceFamily D) O)
    (B : GermModel.{h,j',v',p,l} ψ X.left.μ X.left.Q.characters X.R)
    (C : GermModel.{h,j',v',q,l'} ψ X.right.μ X.right.Q.characters X.S)
    (T : TensorExpansion X.product.adm X.product.irr B C)
    [ContinuousSMul P.H A.Y] [SMulCommClass P.H X.F A.Y]
    [ContinuousSMul X.left.G B.Y] [SMulCommClass X.left.G X.F B.Y]
    [ContinuousSMul X.right.G C.Y] [SMulCommClass X.right.G X.F C.Y]
    {b b₁ b₂ : ℕ} (f : A.Y → Fin b → X.F) (f₁ : B.Y → Fin b₁ → X.F) (f₂ : C.Y → Fin b₂ → X.F)
    (a₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ)
    (invA : A.D.InvariantFiber (G := P.H) f) (invB : B.D.InvariantFiber (G := X.left.G) f₁)
    (invC : C.D.InvariantFiber (G := X.right.G) f₂) (kot : forms.Kottwitz)
    (norm : Δ a₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1)
    (rows : TablePlace.TensorRows.{u,v,w,i,g,r,o,a,j,x,k,s,t,h,j',b',v',e',p,q,m,d,l,l',z}
      X Y D A B C T a₀ Δ) :
    fourierTransferFactor ψ A.β T.model.β * Δ a₀ = 1 ∧
      ∃ (t : ℕ → X.Fˣ) (L : SchwartzBruhat A.Y → SchwartzBruhat T.model.Y → Prop),
        Tendsto (fun n => (t n : X.F)) atTop (𝓝 0) ∧ A.TransfersTo T.model t X.target.matchTest L Δ := by
  refine rows.elim fun Q hQ => hQ.elim fun J hJ => hJ.elim fun K hK => hK.elim fun L hL =>
    hL.elim fun M hM => hM.elim fun r₁ h₁ => h₁.elim fun r₂ h₂ => h₂.elim fun q₀ hq =>
      hq.elim fun c h => ?_
  -- Use the specified product rows M, since the coset comparisons refer to them.
  have tr := (tensorTransfer ψ P.haar X.left.μ X.right.μ (occurrenceFamily D)
    X.left.Q.characters X.right.Q.characters X.product.adm X.product.irr A B C T K L).2 M h.1
  have dim := h.2.2.2
  have matchData := dim.2.2.2
  have slices := matchData.2.2.2.2
  have rel := tr.2 J X.target.matchTest f f₁ f₂ a₀ forms Δ r₁ r₂ q₀ c
    kot norm h.2.1 h.2.2.1 dim.1 dim.2.1 dim.2.2.1 matchData.1 invA invB invC
    matchData.2.1 matchData.2.2.1 matchData.2.2.2.1 slices.1 slices.2.1 slices.2.2
  let t : ℕ → X.Fˣ := fun n => (c ^ 2) ^ n
  have htend : Tendsto (fun n => (t n : X.F)) atTop (𝓝 0) := by
    simpa only [t, Units.val_pow_eq_pow_val] using matchData.2.1
  exact ⟨rel.1, t, LieMatches J M, htend, rel.2 t⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 3000 in
theorem selectedTensor :
    SelectedTensorStatement.{u,v,w,i,g,r,o,a,j,x,k,s,t,h,j',b',v',e',p,q,m,d,l,l',n,n₁,n₂,z} := by
  intro P _ _ _ _ _ _ X _ _ _ Y D ψ O _ A B C T _ _ _ _ _ _ b b₁ b₂ f f₁ f₂ a₀ forms Δ
    cells smooth mult hA hB hC lat latB latC symm symmB symmC kot norm rows
  have ha := inducedOrbit ψ P.haar Y.par.P Y.par.split.projection Y.par.half
    Y.U Y.χ Y.M Y.ξ cells Y.ρ Y.lift.levi.toMulEquiv smooth mult D A f a₀ hA lat
  have invA := (orbit_data.{s,max j k,g,n,m,d} A hA).1
  have hb := orbit_data.{v',j',h,n₁,p,l} B hB
  have hc := orbit_data.{v',j',h,n₂,q,l'} C hC
  have result := scaled_match X Y D ψ A B C T f f₁ f₂ a₀ forms Δ invA hb.1 hc.1 kot norm rows
  refine ⟨result.1, D, ?_⟩
  refine result.2.elim fun t h => h.elim fun L hl => ?_
  exact tensorRegular ψ P.haar X.left.μ X.right.μ (occurrenceFamily D)
    X.left.Q.characters X.right.Q.characters X.product.adm X.product.irr X.target.matchTest Y.U Y.χ
    (fun i => (X.plus i).U) (fun i => (X.plus i).χ)
    (fun i => (X.minus i).U) (fun i => (X.minus i).χ)
    A B C T f₁ f₂ P.c X.first.c X.second.c a₀ forms Δ t L
    ha.1 ha.2.2 (fun i => hb.2 i _ _ (latB i)) (fun i => hc.2 i _ _ (latC i))
    hb.1 hc.1 symm symmB symmC kot norm hl.1 hl.2

end Langlands.Endoscopy.Tempered
