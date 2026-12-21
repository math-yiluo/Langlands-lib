import Langlands.Endoscopy.Classification.LocalAubertStandard
import Langlands.Endoscopy.TwistedAubert.WeylTrace

/-! # The terminal comparison from individual geometric quotients -/

noncomputable section
namespace Langlands.Endoscopy
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep MeasureTheory HarmonicAnalysis
universe u v w i g r o a l b d z

namespace TwistedAubert.GLComplex
open Geometric CuspidalSupport Parabolic
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData} {n m : ℕ}
    {X Y Z : GLComplex.{b,d} H n}

/-- Geometric data for the given ordered induction. Both the action on
columns and the Weyl quotients refer to its actual inducing shape. -/
structure Columns.WeylData (L : Y.Columns) (m : ℕ) where
  sizes : PairSizes n m
  σ : Equiv.Perm (Fin L.shape.length)
  pairs : ColumnOrbits L.shape σ sizes
  u₀ : Equiv.Perm (Fin n)
  blocks : ∀ a, blockIndex L.shape (u₀ a) = σ (blockIndex L.shape a)
  flags : Y.WeylFlags L.shape u₀

namespace Columns.WeylData
variable {L : Y.Columns} (D : L.WeylData m)
  (ψ : @UnitaryAdditiveCharacter E.Carrier _ H.topology)

set_option maxHeartbeats 1400000 in
include D ψ in
theorem terminalComparison (hn : 0 < n) (s : Sequence X Y Z)
    (hX : letI := H.topology; X.A.representation.IsIrreducible)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GeneralLinear n E.Carrier) V} (hπ : π.IsIrreducible)
    (q : (action H Y.A).IntertwiningMap π) (hq : Function.Surjective q)
    (A : V ≃ₗ[ℂ] V) (hA : ∀ y, q (Y.T y) = A (q y)) :
    letI := H.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure],
    Function.Involutive X.θ → X.TerminalComparison π A ((-1 : ℂ)^m) := by
  let := H.topology
  intro _ _ _ _ _ _ μ _ hθ
  let P := quotient Y.A q.ker
  let e : P.representation.Equiv π := Representation.Equiv.mk
    (q.toLinearMap.quotKerEquivOfSurjective hq) fun g => by
      apply Submodule.linearMap_qext
      ext y
      exact Representation.IntertwiningMap.isIntertwining _ _ q g y
  have hP : P.IsIrreducible := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr hπ
  let f := e.symm.toIntertwiningMap.comp q
  have hf : Function.Surjective f := e.symm.surjective.comp hq
  let B := (e.toLinearEquiv.trans A).trans e.toLinearEquiv.symm
  have he (y : P) : e (B y) = A (e y) := e.apply_symm_apply _
  have heq (y : Y.A) : e (f y) = q y := e.apply_symm_apply _
  have hB (y : Y.A) : f (Y.T y) = B (f y) := by
    apply e.injective
    change e (f (Y.T y)) = e (B (f y))
    rw [he,heq,heq,hA]
  have hi := L.induced hn
  obtain ⟨hx,hz⟩ := s.supported hi.supported
  obtain ⟨t⟩ := X.last_equiv L.shape hx P hP (L.ordinaryImage ψ f s hX hP hf)
  let k := L.shape.length - 1
  let J : SimpleHead ⟨Y.A,Y.finite⟩ P := ⟨f,hf,hP,L.once ψ f s hX hP hf⟩
  have ht : t.toIntertwiningMap ≠ 0 := by
    let : P.representation.IsIrreducible := hP
    let : Nontrivial P := IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (GeneralLinear n E.Carrier)) P.representation.asModule
    obtain ⟨w,hw⟩ := exists_ne (0 : P)
    obtain ⟨x,rfl⟩ := t.surjective w
    intro h
    exact hw (congrArg (fun d => (d : (X.last k).val.representation.IntertwiningMap
      P.representation) x) h)
  have hp := X.resolves_comp L.shape hx hX hP t.toIntertwiningMap ht
  have ha := glFiniteLengthAdmissibility E H n P (hasFiniteLength_of_isIrreducible hP)
  have hb := glFiniteLengthAdmissibility E H n (Y.last k).val (Y.last k).property
  have hc := glFiniteLengthAdmissibility E H n (Z.last k).val (Z.last k).property
  have hy := glFiniteLengthAdmissibility E H n Y.A Y.finite
  have hk := glFiniteLengthAdmissibility E H n J.ker.val J.ker.property
  have htw (g) (v : P) :
      B (P.representation g v) = P.representation (X.θ g) (B v) := by
    obtain ⟨y,rfl⟩ := hf v
    have hq' (g) (w : Y.A) : f (action H Y.A g w) = P.representation g (f w) :=
      Representation.IntertwiningMap.isIntertwining _ _ f g w
    rw [← hq',← hB,← hB,s.left,Y.ht,hq']
  obtain ⟨v,hv,hop⟩ := (J.quotient Y.T.toLinearMap B.toLinearMap hB).detects μ
    hP ha hb hc hy hk s.exact hp (Y.resolves L.shape hi.supported) (Z.resolves L.shape hz)
    (X.degreeMap_op Y s.i s.left s.sub k) (Y.degreeMap_op Z s.q s.right s.quot k)
    (s.absent hi J t.toIntertwiningMap hp) (Y.weyl_sign hi.supported D.pairs D.blocks D.flags μ hy)
    X.θ.toMulEquiv X.θ.continuous hθ (X.equivariant k) htw
  refine ⟨L.shape,e.toIntertwiningMap.comp t.toIntertwiningMap,hx,v,?_,?_⟩
  · exact fun h => hv (e.injective (h.trans (map_zero e).symm))
  · have h := congrArg e hop
    rw [map_smul] at h
    exact h.trans (congrArg (fun y => _ • y) (he _))

end Columns.WeylData
end TwistedAubert.GLComplex

namespace Classification.PacketTable.GLComparison
open TwistedAubert AubertFamily Parameter.DualPairs
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

set_option maxHeartbeats 1400000 in
theorem normalized_of_weyl {N : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} N)
    {F : Type z} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hc : letI := H.topology; Continuous σ)
    (hp : letI := H.topology; Y.X.θ.toMulEquiv = glTwist σ x.G.degree hσ)
    (ψ : @UnitaryAdditiveCharacter E.Carrier _ H.topology)
    (hn : 0 < x.G.degree) {I : GLComplex.{b,d} H x.G.degree}
    (j : Y.X.Embedding I) (L : I.Columns)
    (q : letI := H.topology; (action H I.A).IntertwiningMap (glRep D x Y.target))
    (hq : Function.Surjective q)
    (hA : ∀ y, (D.gl x).extension (q y) = q (I.T y))
    {P S : Multiset U.R.Class}
    (hl : Labeling U.R.dual ((B.P x).blocks.bind U.R.classes) P S)
    (geo : L.WeylData P.card) :
    U.Normalized D x Y.cuts := by
  let := H.topology
  let := H.generalLinearTopologicalGroup x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := Y.disconnected
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  have hirr : (glRep D x Y.target).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ Y.target).mpr
      (D.gl x).rep.val.exists_eq.choose_spec.choose
  obtain ⟨Z,⟨seq⟩⟩ := j.sequence σ hσ hc hp
  have hi : Function.Involutive Y.X.θ := by
    change Function.Involutive Y.X.θ.toMulEquiv
    rw [hp]
    exact glTwist_involutive σ x.G.degree hσ
  obtain ⟨C,t,hs,ht⟩ := geo.terminalComparison ψ hn seq Y.irreducible_input hirr q hq
    (D.gl x).extension (fun y => (hA y).symm) ((D.gl x).glGroup.haar.map Y.target.symm) hi
  apply Y.normalized U
  rw [InfinitesimalData.beta, hl.pairCount_eq U.R.invol]
  unfold Detects
  rw [GLComplex.degree_eq Y.supported hs Y.irreducible_input]
  exact ⟨t,ht⟩

end Classification.PacketTable.GLComparison
end Langlands.Endoscopy
