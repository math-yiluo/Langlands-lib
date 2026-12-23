import Langlands.Endoscopy.CoTempered.MixedBounded
import Langlands.Endoscopy.CoTempered.MixedProjection
import Langlands.Endoscopy.CoTempered.MixedSelectFamily

/-! # The Jacquet table used for mixed selection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection
open scoped Classical
universe u g r i o w t v k a l h f s
namespace MixedSelectionTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type f} [Field E] [TopologicalSpace E]
    (T : JacquetTable B W) (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    (G : Index (Quadratic V))

/-- Table comparisons common to the original and enlarged rows. -/
structure System : Prop where
  actual : H.Actual T.jac
  step : ∀ M m M', H.levi M m M' ≠ none → Within (B.index M) (B.index M')
  missing : ∀ ξ, TableJacquetData.AbsentTransfer.{t,v,k,i,g,r,o,w,s} T.L ξ T.jac
  family : ∀ ξ : TableOcc B, A.mem ξ ↔ Within G ξ.key.G
  sep : ∀ ψ, SeparatesAt A.spectrum.system ψ
  reads : Reads (T := T) A
  tempered : ∀ ξ : TableOcc B, MixedTable.temp ξ.code
  keys : ∀ x y : Key K, x.G.Tempered x.ψ → y.G.Tempered y.ψ →
    (B.P x).bad = 0 → (B.P y).bad = 0 → x.G.SameFamily y.G →
    Finset.univ.val.map (T.L.label x) = Finset.univ.val.map (T.L.label y) → x = y

/-- The bounded lines for a given source parameter, with a common full
positive induction `I` before restriction of the table inputs. -/
structure Segment {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (σ : TableOcc B) (I : Module.End ℕ (TableIrr B →₀ ℕ)) where
  Y : InitialBounded.Segment A.spectrum C.ρ C.d
  simple : ∀ b, Y.weight (A.spectrum.param b + JacquetBlocks.added C.ρ C.d 2) ≤ Y.cap →
    ∀ z, Y.B (atom (A.spectrum.code b)) z ≤ 1
  models : MixedBounded.Models T H A C σ I Y
  higher : ∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
    (∃ J, CuspidalDerivative (T.jac C.ρ e) J) ∧ ∀ v, T.jac C.ρ e (I v) = I (T.jac C.ρ e v)

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀)
    (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual c.X.block = c.X.block)
    (x y z d : Key K) (I : Module.End ℕ (TableIrr B →₀ ℕ))

/-- The two comparison diagrams, the tempered key and the raw standard
character. The information on the key does not specify an occurrence. -/
structure Diagrams where
  swap : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L
  run : JacquetRun T C.ρ
  source : JacquetHead.Action swap.dual run.U
  P : MixedPairing.Comparison J y x
  same : y.G = x.G
  duality : ∀ v, HEq (P.dual v) (swap.dual.dual _ v)
  F : MixedHead.Family B z y
  Q : MixedHead.Comparison z y d J (MixedShift.replacement c.X C dual hρ hg).blocks F
  fiber : MixedTable.Fiber T.L z
  keepOld : (B.P z).I → (B.P y).I
  mixed : (B.P y).I
  old : ∀ j, Q.erase (e (keepOld j)) = e j
  drop : Q.erase (e mixed) = 0
  standard : Agrees (T := T) fiber F I
  start : Within G swap.occ.key.G
  base : Within G z.G
  blocks : Finset.univ.val.map (T.L.label z) =
    natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base

variable {T G c C dual hρ hg x y z d I} (D : Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h} T G c C dual hρ hg x y z d I)

/-- The calculated data, with the Jacquet table and the comparison diagrams
kept fixed, and the positive operator cut to the indicated family. -/
structure Result where
  tail : MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
    T.spectrum C D.swap.occ (cut (keep (B := B) G) I)
  higher : MixedString.FamilyData T.spectrum C D.swap.occ (cut (keep (B := B) G) I) tail
  sameScope : tail.scope = A
  inverse : ∀ v, D.run.U.symm ⟨(B.P y).group,v⟩ = ⟨(B.P x).group,D.P.dual v⟩
  covers : ∀ τ : TableOcc B, tail.scope.mem τ →
    τ.param T.L = natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base →
    ∃ j, τ = D.fiber.occ j
  standard : Agrees (T := T) D.fiber D.F (cut (keep (B := B) G) I)
  factors : ∀ j (v : B.S.Irr (B.P y).group), (D.F.standard j).factors v.val ≠ 0 →
    cut (keep (B := B) G) I (atom (D.fiber.occ j).code) ⟨(B.P y).group,v⟩ ≠ 0
  tempered : ∀ τ : TableOcc B, MixedTable.temp τ.code
  mem : ∀ τ : TableOcc B, tail.scope.mem τ ↔ keep G τ.code
  support : ∀ (τ : TableOcc B) u, cut (keep (B := B) G) I (atom τ.code) u ≠ 0 → tail.scope.mem τ
  outside : ∀ τ, JacquetOccurrence.Outside T C.ρ τ
  laws : ∀ e, Laws (keep (B := B) G) (T.jac C.ρ e)

variable {A D}

/-- The exact input for `MixedSelectFamilyStatement`. -/
def Result.input (Z : Result A D) : MixedSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d :=
  ⟨T,D.swap,D.run,D.source,D.P,Z.inverse,D.F,D.Q,D.fiber,D.keepOld,D.mixed,D.old,D.drop,
    cut (keep (B := B) G) I,Z.tail,Z.higher,Z.covers,Z.factors,Z.tempered⟩

end MixedSelectionTable
open MixedSelectionTable

set_option maxHeartbeats 1800000 in
/-- Construct the selection input. The same segment comparison supplies the
enlarged predecessor on any other indicated source in this family. -/
def MixedSelectionTableStatement : Prop :=
  MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s} → MixedProjectionStatement.{t,v,k,i,g,r,o,w,f} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type f} [Field E] [TopologicalSpace E]
    (T : JacquetTable B W) (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    (G : Index (Quadratic V)) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
    MixedSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G →
    (∀ {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (σ : TableOcc B),
      A.mem σ → σ.param T.L = φ → C.CaseC → Segment T H A C σ I →
      Nonempty (MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
        T.spectrum C σ (cut (keep (B := B) G) I))) ∧
    ∀ {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
      {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
      {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
      {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
      {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
      (D : Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h} T G c C dual hρ hg x y z d I),
      C.CaseC → Segment T H A C D.swap.occ I → Nonempty (Result A D)

#check MixedSelectionTableStatement
end Langlands.Endoscopy.CoTempered
