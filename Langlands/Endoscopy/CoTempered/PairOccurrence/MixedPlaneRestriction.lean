import Langlands.Endoscopy.CoTempered.MixedPlaneRestriction
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedSelectionTable

/-! # Selection at a split plane with a full pair occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairOccurrence.MixedPlane
open Langlands.Endoscopy.Classification Parameter MixedTableScope MixedProjection
open Langlands.Endoscopy.CoTempered.MixedSelectionTable (Diagrams Result)
open Langlands.Endoscopy.CoTempered.MixedPlane (InnerKeys TableModel)
open private within_up from
  Langlands.Endoscopy.CoTempered.MixedPlaneRestriction
open scoped Classical
universe u g r i o w t v k a l h f s
set_option maxHeartbeats 3900000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type f} [Field E] [TopologicalSpace E] {T : JacquetTable B W}
    {H : TableJacquetData B E W} {A : MixedTail.Scope T.spectrum} {G : Index (Quadratic V)}
    {I : Module.End ℕ (TableIrr B →₀ ℕ)}

/-- Data at the bottom of a chain of length one. There is no commutation
or cuspidal derivative hypothesis at higher exponents. -/
structure Bottom (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (σ : TableOcc B)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) where
  Y : InitialBounded.Segment A.spectrum C.ρ C.d
  simple : ∀ b, Y.weight (A.spectrum.param b + JacquetBlocks.added C.ρ C.d 2) ≤ Y.cap →
    ∀ z, Y.B (MixedEndpoint.atom (A.spectrum.code b)) z ≤ 1
  /-- The two singleton powers require a model only for an occurrence of
  the two-copy member in `Y.A` applied to the stripped member. -/
  models : PairOccurrence.MixedBounded.Models T H A C σ I Y

def Bottom.segment {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} {C : StarChain φ p}
    {σ : TableOcc B} (Z : Bottom H A C σ I) (eq : C.t = C.d) : PairOccurrence.MixedSelectionTable.Segment T H A C σ I :=
  ⟨Z.Y,Z.simple,Z.models,fun _ lt le => False.elim ((not_lt.mpr (le.trans eq.le)) lt)⟩

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {M : P.q.Counts}
    (L : MixedPlane R P.p N P.q M D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (Q : Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h} T G c C dual hρ hg P.p.residual P.q.residual D.base L.d I)
    (U : MixedPairing.Comparison J P.y P.x)

/-- Extend the residual diagrams by the ambient comparison and the standard
character on the plane, before restricting the positive induction. -/
structure ExtensionData (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum) where
  quotient : Q.F.quotient = L.F.quotient
  residual : ∀ v, Q.P.dual (L.J.residual v) = v
  ambient : ∀ v, U.dual (L.J.ambient v) = v
  duality : ∀ v, HEq (U.dual v) (Q.swap.dual.dual _ v)
  amb : JacquetAmbient c T Q.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  label : ∀ b, (B.P D.z).block b = names.block (c.X.block,c.X.D.factors.b,1) →
    T.L.label D.z b = (c.X.block,c.X.D.b)
  standard : ∀ F : MixedTable.Fiber T.L D.z, Agrees (T := T) F L.V I
  enlarged : ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (T.system.cotValue (amb.dual c.y.2)),
    C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
    Nonempty (Bottom H A C' (amb.dual c.y.2) I)

variable {D L Q U}

/-- Selection itself only uses a bottom model on the first row. -/
theorem selectBottom (selection : MixedSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s})
    (bounded : MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s})
    (projection : MixedProjectionStatement.{t,v,k,i,g,r,o,w,f})
    (system : MixedSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G)
    (hc : C.CaseC) (eq : C.t = C.d) (bottom : Bottom H A C Q.swap.occ I) :
    Nonempty (Result A Q) :=
  (selection bounded projection T H A G I system).2 Q hc (bottom.segment eq)

/-- The plane and the ambient row stay in the family. Hence the projected
operator still reads the plane character, and the same bounded comparison
gives the predecessor on the enlarged row. -/
def ExtensionData.table (X : ExtensionData D L Q U H A)
    (selection : MixedSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s})
    (bounded : MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s})
    (projection : MixedProjectionStatement.{t,v,k,i,g,r,o,w,f})
    (system : MixedSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G)
    (eq : C.t = C.d) (Z : Result A Q) : TableModel D L Z.input U := by
  refine ⟨X.quotient,?_,?_,X.duality,X.amb,X.inputs,X.label,?_,?_,Z.support,?_⟩
  · intro v
    apply Q.run.U.symm.injective
    refine (Q.run.U.symm_apply_apply ⟨(B.P P.p.residual).group,v⟩).trans ?_
    rw [Z.inverse,X.residual]
  · intro v
    apply Q.run.U.symm.injective
    refine (Q.run.U.symm_apply_apply ⟨(B.P P.x).group,v⟩).trans ?_
    rw [Q.source]
    exact Sigma.ext (B.unique ((B.group_eq P.x).trans (P.group.symm.trans (B.group_eq P.y).symm)))
      ((heq_of_eq (X.ambient v).symm).trans (X.duality _))
  · change Reads (T := T) Z.tail.scope
    rw [Z.sameScope]
    exact system.reads
  · intro F k
    have inside : keep G (F.occ k).code := by
      change Within G (B.index (B.P D.z).group)
      rw [B.group_eq]
      exact within_up Q.base D.restore.residual
    refine Eq.trans ?_ (X.standard F k)
    exact congrArg (fun z : TableIrr B →₀ ℕ => z.mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero)
      ((Z.laws C.d).inside I _ inside)
  · intro C' hρ' hd ht hm hc
    obtain ⟨Y⟩ := X.enlarged C' hρ' hd ht hm hc
    have mem : A.mem (X.amb.dual c.y.2) := (system.family _).mpr
      (within_up (X := c.pres.residual.G) (Y := c.key.G) Q.start ⟨c.pres.same,_,c.pres.balance⟩)
    exact (selection bounded projection T H A G I system).1 C' _ mem
      ((jacquetAmbient X.amb).param c.y.2) hc (Y.segment (ht.trans (eq.trans hd.symm)))

end Langlands.Endoscopy.CoTempered.PairOccurrence.MixedPlane
