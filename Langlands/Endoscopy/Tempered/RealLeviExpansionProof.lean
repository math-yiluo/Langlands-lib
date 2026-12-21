import Langlands.Endoscopy.Tempered.RealLeviExpansionStatement
import Langlands.Endoscopy.Tempered.RealLeviSeparationProof
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Computing the real block trace by its induction occurrences -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open Signs Simultaneous Langlands.RealReductive Langlands.Analysis.OperatorIdeals
open private hasGlobalTrace_iff from Langlands.Representation.RealReductive.GlobalCharacterProof

universe i s l j a g h c d u x z v r q p y

namespace RealInduction

private theorem finite_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (A : E →L[ℂ] E) (w : Fin n → E) (φ : Fin n → E →L[ℂ] ℂ)
    (hA : ∀ y, A y = ∑ j, φ j y • w j) : operatorTrace A = ∑ j, φ j (w j) := by
  let B : EuclideanSpace ℂ (Fin n) →L[ℂ] E :=
    ∑ j, (EuclideanSpace.proj j).smulRight (w j)
  let C := (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi φ)
  have hB (z : EuclideanSpace ℂ (Fin n)) : B z = ∑ j, z j • w j := by
    simp [B]
  have hBC : A = B.comp C := by
    apply ContinuousLinearMap.ext
    intro y
    rw [hA, ContinuousLinearMap.comp_apply, hB]
    rfl
  rw [hBC, (operatorTrace_finite_compression B C).2,
    operatorTrace_eq_sum_diagonal (EuclideanSpace.basisFun (Fin n) ℂ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul, ContinuousLinearMap.comp_apply, hB]
  simp only [EuclideanSpace.single, PiLp.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

variable {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}
  {P : RealPacket.{i,s,l,j} M} {K : RealInduction.{i,s,l,j,a,g,h,c,d,u} P}
  {F : Type r} {H : Space.{q,r} F} {W : Model.{q,p,r} H}
  {ψ : K.D.allowed → F} {b : K.U}

private theorem occurrence (D : K.Splitting W ψ b) (t : K.D.allowed)
    (m : P.members) (k : K.fibres.J m) :
    ∑ j, W.dual (ψ t) j (W.R (W.action (ψ t)
      (D.inc m k (D.proj m k (W.basis (ψ t) j))))) =
    (K.scalar m * K.pairing (K.fibres.slot m k) b) *
      K.S.rawTrace (K.fibres.slot m k) t.val := by
  let i := K.fibres.slot m k
  let T := K.D.act (K.S.π i) (K.D.full t.val)
  let value := K.scalar m * K.pairing i b
  let w (j) := D.proj m k (W.basis (ψ t) j)
  let φ (j) : K.space m k →L[ℂ] ℂ :=
    ⟨(W.dual (ψ t) j).comp (W.R.comp ((W.action (ψ t)).comp (D.inc m k))), D.continuous t j m k⟩
  have hT : IsTraceClass T ∧ operatorTrace T = K.S.rawTrace i t.val :=
    (hasGlobalTrace_iff K.D.R (K.S.π i) K.D.μ (K.D.full t.val) _).mp
      ((K.regular.characters i).2.1 _)
  have ha (x : K.space m k) : (value • T) x = ∑ j, φ j x • w j := by
    have hp := congrArg (D.proj m k) (W.image (ψ t) (D.inc m k x))
    rw [map_sum] at hp
    simp only [map_smul] at hp
    refine Eq.trans ?_ hp
    rw [D.integrated, D.normalized, map_smul, D.left]
    rfl
  exact (finite_trace (value • T) w φ ha).symm.trans
    ((operatorTrace_smul value T hT.1).trans (congrArg (value * ·) hT.2))

private theorem block_trace (D : K.Splitting W ψ b) (t : K.D.allowed) :
    (W.block (ψ t)).matrix.trace = ∑ m, ∑ k,
      (K.scalar m * K.pairing (K.fibres.slot m k) b) *
        K.S.rawTrace (K.fibres.slot m k) t.val := by
  let L (j : Fin (W.size (ψ t))) := (W.dual (ψ t) j).comp (W.R.comp (W.action (ψ t)))
  calc
    _ = ∑ j, L j (W.basis (ψ t) j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (W.integrated (ψ t) j (W.basis (ψ t) j)).symm
    _ = ∑ j, ∑ m, ∑ k, L j (D.inc m k (D.proj m k (W.basis (ψ t) j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa only [map_sum] using congrArg (L j) (D.total (W.basis (ψ t) j)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => occurrence D t m k

private theorem expansion {X : Type x} {L : Lifts.{x,z} X} {e : X ↪ M.S}
    {Q : Place.{x,z,q,p,r,y} L F} (D : K.Localizes e Q ψ) (b : X) (t : K.D.allowed) :
    (Q.block b (ψ t)).matrix.trace = ∑ m, K.scalar m *
      Packet.parityCharacter (P.label m (P.restrict (e b))) * K.fibres.trace K.weight m t := by
  refine (block_trace (D.split b) t).trans ?_
  rw [Q.loc.operatorSquare, L.operatorClass, D.based]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RealPlace.Spectrum.Fibres.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddChar.map_add_eq_mul, K.restrict, weight]
  ring

end RealInduction

theorem realLeviExpansion : RealLeviExpansionStatement.{i,s,l,j,a,g,h,c,d,u,x,z,v,r,q,p,y} := by
  intro I _ B M V _ A R X L e F Q ψ hloc
  refine ⟨fun v => ⟨(0 : (R v).D.allowed)⟩, ?_, ?_⟩
  · intro v
    exact (realLeviSeparation (R v).S (R v).regular).2 (R v).fibres (R v).weight
      (fun i => ((R v).pairing i |>.val_isUnit (R v).origin).ne_zero)
      (fun i => congrArg (fun χ => χ (R v).origin) ((R v).invariant i))
  · intro v b t
    exact RealInduction.expansion (hloc v).some b t

universe f n w o k t m b

/-- With the coverage and isolation steps, the same archimedean tuple realizes
the Levi tests in the simultaneous comparison for all components. -/
example {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}
    {X : Type x} [Fintype X] {L : Lifts.{x,z} X} (e : X ↪ M.S)
    {F : Type f} (D : Family.{x,z,q,p,f,n,w,v,o,k,t,r,y,m,b} L F)
    {A : D.A → RealPacket.{i,s,l,j} M}
    (R : ∀ v, RealInduction.{i,s,l,j,a,g,h,c,d,u} (A v))
    (ψ : ∀ v, (R v).D.allowed → D.archTest v)
    (hloc : ∀ v, Nonempty ((R v).Localizes e (D.arch v) (ψ v)))
    (covers : Signs.Covers A)
    (weak : WeakLeviTestsStatement.{i,s,v,l,j,x,g,f,n,w,k,t,max v r,max x f n w k t v r y o m b})
    (isolate : LeviIsolationStatement.{x,v,g,j,s}) :
    let T := (RealInduction.traces R).tests e
    LinearIndependent ℂ T.value ∧ D.comparison.RealizesLevi T ∧
      (D.comparison.Factors → LeviFactors D.comparison T) := by
  obtain ⟨hne, hi, he⟩ := realLeviExpansion R e D.arch ψ hloc
  obtain ⟨hinj, hcov, hreal⟩ := weak A covers e (RealInduction.traces R)
  let _ : ∀ v, Nonempty (((RealInduction.traces R).tests e).Y v) := hne
  refine ⟨isolate _ _ hinj hcov hi, hreal D.comparison _ he ?_⟩
  exact fun t => ⟨fun v => ψ v (t v), fun _ => rfl⟩

end Langlands.Endoscopy.Tempered.WeakGlobalization
