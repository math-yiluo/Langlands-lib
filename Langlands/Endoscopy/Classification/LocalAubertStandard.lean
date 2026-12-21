import Langlands.Endoscopy.Classification.LocalAubertGL
import Langlands.Endoscopy.TwistedAubert.StandardColumns
import Langlands.Representation.Smooth.FiniteExactEuler

/-! # The packet operator from an ordered cuspidal induction -/

noncomputable section
namespace Langlands.Endoscopy
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep MeasureTheory HarmonicAnalysis
universe u v w i g r o a l b d z

namespace TwistedAubert.GLComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData} {n : ℕ}
    {X Y : GLComplex.{b,d} H n}

/-- A twisted injection of the input representation into the inducing model. -/
structure Embedding (X Y : GLComplex.{b,d} H n) where
  i : (action H X.A).IntertwiningMap (action H Y.A)
  inj : Function.Injective i
  twist : X.θ = Y.θ
  comm : ∀ x, i (X.T x) = Y.T (i x)

namespace Embedding
variable (j : X.Embedding Y)

theorem stable : j.i.toLinearMap.range.map Y.T.toLinearMap = j.i.toLinearMap.range := by
  ext v
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨X.T x,j.comm x⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := X.T.surjective x
    exact ⟨j.i x,⟨x,rfl⟩,(j.comm x).symm⟩

variable {F : Type z} [Field F] [Algebra F E.Carrier]
  (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
  (hc : letI := H.topology; Continuous σ)
  (hp : letI := H.topology; X.θ.toMulEquiv = glTwist σ n hσ)

set_option maxHeartbeats 1000000 in
include j hc hp in
/-- The signed complex on the actual cokernel supplies the third term. -/
theorem sequence : ∃ Z, Nonempty (Sequence X Y Z) := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let Q := quotient Y.A j.i.range
  let q := hom (mkQ Y.A j.i.range)
  have hq : Function.Surjective q := mkQ_surjective _ _
  have hf : Q.HasFiniteLength := FiniteExactEuler.quotient_hasFiniteLength Y.finite _
  let A : Q ≃ₗ[ℂ] Q := Submodule.Quotient.equiv _ _ Y.T j.stable
  have hA (y : Y.A) : q (Y.T y) = A (q y) := rfl
  have he : Y.θ = glTwistContinuous σ n hσ hc := by
    rw [← j.twist]
    ext g : 1
    exact DFunLike.congr_fun hp g
  have ht (g) (v : Q) : A (Q.representation g v) =
      Q.representation (glTwistContinuous σ n hσ hc g) (A v) := by
    obtain ⟨y,rfl⟩ := hq v
    have hqg (g) (y : Y.A) : q (Y.A.representation g y) = Q.representation g (q y) :=
      Representation.IntertwiningMap.isIntertwining _ _ q g y
    rw [← he, ← hqg, ← hA, ← hA, Y.ht, hqg]
  let Z := GLComplex.pinned.{z,b,d} H σ hσ n hc Q hf A ht
  refine ⟨Z,⟨j.i,q,j.inj,?_,hq,j.twist,he,j.comm,hA⟩⟩
  exact (Submodule.ker_mkQ j.i.range.toSubmodule).symm

set_option maxHeartbeats 1400000 in
include j hc hp in
/-- The target of the standard projection can be on any coefficient space. -/
theorem detects {m : ℕ} {C : BlockShape n} (hn : 0 < n) (L : Y.Columns)
    (sizes : PairSizes n m) (geo : Y.Geometric sizes) (hs : X.Supported C)
    (hX : letI := H.topology; X.A.representation.IsIrreducible)
    (ψ : @UnitaryAdditiveCharacter E.Carrier _ H.topology)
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
    ∃ t : (X.last (C.length - 1)).val.representation.IntertwiningMap π,
      X.traceDiagram.Detects (C.length - 1) (t.comp (X.projection _)) A.toLinearMap
        ((-1 : ℂ)^m) := by
  let := H.topology
  intro _ _ _ _ _ _ μ _
  obtain ⟨Z,⟨s⟩⟩ := j.sequence σ hσ hc hp
  let P := quotient Y.A q.ker
  let e : P.representation.Equiv π := Representation.Equiv.mk
    (q.toLinearMap.quotKerEquivOfSurjective hq) fun g => by
      apply Submodule.linearMap_qext
      ext y
      exact Representation.IntertwiningMap.isIntertwining _ _ q g y
  have hP : P.IsIrreducible := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr hπ
  let f := e.symm.toIntertwiningMap.comp q
  let B := (e.toLinearEquiv.trans A).trans e.toLinearEquiv.symm
  have he (y : P) : e (B y) = A (e y) := e.apply_symm_apply _
  have hf (y : Y.A) : e (f y) = q y := e.apply_symm_apply _
  have hB (y : Y.A) : f (Y.T y) = B (f y) := by
    apply e.injective
    change e (f (Y.T y)) = e (B (f y))
    rw [he, hf, hf, hA]
  have hi : Function.Involutive X.θ := by
    change Function.Involutive X.θ.toMulEquiv
    rw [hp]
    exact glTwist_involutive σ n hσ
  obtain ⟨t,v,hv,hop⟩ := L.detects ψ f hn s sizes geo hs hX hP
    (e.symm.surjective.comp hq) μ hi B hB
  refine ⟨e.toIntertwiningMap.comp t,v,?_,?_⟩
  · exact fun h => hv (e.injective (h.trans (map_zero e).symm))
  · have h := congrArg e hop
    rw [map_smul] at h
    exact h.trans (congrArg (fun y => _ • y) (he _))

end Embedding
end TwistedAubert.GLComplex

namespace Classification.PacketTable.GLComparison
open TwistedAubert AubertFamily Parameter.DualPairs
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

set_option maxHeartbeats 1400000 in
/-- The comparison for the two prescribed extensions on an actual standard
module. The geometric pairs are indexed by the paired infinitesimal classes. -/
theorem normalized_of_columns {N : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} N)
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
    (sizes : PairSizes x.G.degree P.card) (geo : I.Geometric sizes) :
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
  apply Y.normalized U
  rw [InfinitesimalData.beta, hl.pairCount_eq U.R.invol]
  exact j.detects σ hσ hc hp hn L sizes geo Y.supported Y.irreducible_input ψ
    hirr q hq (D.gl x).extension (fun y => (hA y).symm) ((D.gl x).glGroup.haar.map Y.target.symm)

end Classification.PacketTable.GLComparison
end Langlands.Endoscopy
