import Langlands.Endoscopy.CoTempered.MixedBlockLabel
import Langlands.Algebra.MultisetOfFn
import Langlands.WeilDeligne.DirectSumReindex

/-! # Addition of block labels for finite families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.BlockLabel
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind Langlands.Weil.Local
open Langlands.Correspondence Langlands.Classification.SegmentProductCuspidalEmbedding
open WeilDeligneRepresentation
universe u t l
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {k : ℕ}

/-- Reassociate a direct sum indexed by a family of finite block lists. -/
def sigmaEquiv {r : Fin k → ℕ} (A : ∀ i, Fin (r i) → LocalWeilDeligneRepresentation.{u,t} K) :
    WeilDeligneRepresentation.Equiv
      (directSum fun x : Σ i, Fin (r i) => A x.1 x.2) (directSum fun i => directSum (A i)) where
  representationEquiv := Representation.Equiv.mk
    (DirectSum.sigmaLcurryEquiv (δ := fun i j => (A i j : Type t)) ℂ) (fun _ => by
      apply LinearMap.ext
      intro x
      apply DirectSum.ext
      intro i
      apply DirectSum.ext
      intro j
      rfl)
  comm_monodromy := by
    apply LinearMap.ext
    intro x
    apply DirectSum.ext
    intro i
    apply DirectSum.ext
    intro j
    rfl

variable {c₀ : SupercuspidalMap.{u,t,max u l} K}
    {M : Fin k → K.canonicalTopologicalData.Multisegment.{max u l,u}}

/-- Concatenate the decompositions of all summands and keep each occurrence. -/
theorem sum {a : Fin k → ℕ+} {n : ℕ+} {D : ∀ i, WeilDeligneClass.{u,t} K (a i)}
    {Y : WeilDeligneClass.{u,t} K n} (h : ∀ i, BlockLabel c₀ (D i) (M i))
    (hs : directSumClass (fun i => parameterForget K (D i)) = parameterForget K Y) :
    BlockLabel c₀ Y (∑ i, M i) := by
  choose r d m σ hB hM using h
  choose B A hσ hA he using hB
  let I := Σ i, Fin (r i)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let X := fun i j => block (localNormCharacter K).toMonoidHom (B i j) (m i j + 1)
  refine ⟨Fintype.card I,fun j => d (e j).1 (e j).2,fun j => m (e j).1 (e j).2,
    fun j => σ (e j).1 (e j).2,?_,?_⟩
  · refine ⟨fun j => B (e j).1 (e j).2,directSum A,fun j => hσ (e j).1 (e j).2,?_,?_⟩
    · rw [← hs,← directSumClass_classOf,funext hA]
    · exact ⟨((directSumReindexEquiv e (fun x : I => X x.1 x.2)).symm.trans
        (sigmaEquiv X)).trans (directSumEquiv fun i => (he i).some)⟩
  · let f := fun x : I => ({segmentOf K c₀ (σ x.1 x.2) (m x.1 x.2)} :
        K.canonicalTopologicalData.Multisegment.{max u l,u})
    rw [multisegmentOf,ofFn_multiset_eq_sum]
    change ∑ j, f (e j) = _
    rw [Equiv.sum_comp e,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← hM i,multisegmentOf,ofFn_multiset_eq_sum]

/-- The Artin convention uses the dual of the geometric pair. Duality commutes
with the finite sum, so it suffices to compare geometric pairs. -/
theorem artinSum {a : Fin k → ℕ} {n : ℕ} (ha : ∀ i, 0 < a i) (hn : 0 < n)
    (X : ∀ i, LRep nonarchimedean (localWeilGroup K) (a i))
    (φ : LRep nonarchimedean (localWeilGroup K) n)
    (h : ∀ i, BlockLabel c₀ (artinWD K (ha i) (X i)) (M i))
    (e : WeilDeligneRepresentation.Equiv (directSum fun i => localWDPair.{u,t} K (X i))
      (localWDPair.{u,t} K φ)) : BlockLabel c₀ (artinWD K hn φ) (∑ i, M i) := by
  refine sum h ?_
  have hu : ∀ {b : ℕ} (hb : 0 < b) (ψ : LRep nonarchimedean (localWeilGroup K) b),
      parameterForget K (artinWD.{u,t} K hb ψ) = classOf (dual (localWDPair.{u,t} K ψ)) :=
    fun {_} hb ψ => GLNormalization.parameterForget_dual K
      (localWDClass.{u,t} K ⟨_,hb⟩ (lClassOf ψ))
  refine (congrArg directSumClass (funext fun i => hu (ha i) (X i))).trans
    (Eq.trans ?_ (hu hn φ).symm)
  rw [directSumClass_classOf]
  exact (classOf_eq_iff _ _).mpr
    ⟨(AssemblyDual.dualDirectSumEquiv _).symm.trans (WeilDeligneRepresentation.dualEquiv e).symm⟩

end Langlands.Endoscopy.CoTempered.MixedOperators.BlockLabel
