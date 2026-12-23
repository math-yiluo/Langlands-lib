import Langlands.Endoscopy.CoTempered.MixedPredecessor
import Langlands.Endoscopy.CoTempered.MixedStringFamily
import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.CoTempered.TableCuspidal
import Langlands.Endoscopy.CoTempered.JacquetLimits

/-! # The even Jacquet string on a bounded packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint Multiset
open scoped Classical
universe t v k i g r o w u a
namespace MixedBounded
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (T : JacquetTable B W) (H : TableJacquetData B E W)
    (A : MixedTail.Scope T.spectrum) (C : StarChain φ p) (σ : TableOcc B)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (Y : InitialBounded.Segment A.spectrum C.ρ C.d)

/-- The standard module for each possible tail, together with the negative
realization at the two-copy member `s` and the reordering at the shortened
member `τ`. The routes specify the groups of the two Jacquet modules. -/
structure Model (l : ℕ) (s τ : A.spectrum.Rep) (hτ : τ.val.param T.L = C.afterEven) where
  small : B.C.G
  G : B.C.G
  source : ∀ M, H.Reaches C.ρ s.val.code.1 1 M → M = small
  target : ∀ M, H.Reaches C.ρ σ.code.1 (C.m - 1) M → M = G
  P : ∀ π : A.spectrum.Rep, π.val.param T.L = C.afterEven → StandardModule.{g,r} (B.Y.group G).X
  N₀ : SmoothRep.{0,g,r} ℂ (B.Y.group small).X
  N : ∀ π : A.spectrum.Rep, π.val.param T.L = C.afterEven → SmoothRep.{0,g,r} ℂ (B.Y.group G).X
  induce : SmoothRep.{0,g,r} ℂ (B.Y.group small).X → SmoothRep.{0,g,r} ℂ (B.Y.group G).X
  reciprocity : ∀ q, T.jac C.ρ C.d (atom s.val.code) = atom (tableFiber B small q) →
    ∃ j : ((B.Y.group small).model q).representation.IntertwiningMap N₀.representation, j ≠ 0
  transport : ∀ {U U' : SmoothRep.{0,g,r} ℂ (B.Y.group small).X}
    (j : U.representation.IntertwiningMap U'.representation), Function.Injective j →
    ∃ f : (induce U).representation.IntertwiningMap (induce U').representation, Function.Injective f
  realize : ∀ q z, (Y.B ^ l) (atom (tableFiber B small q)) = atom (tableFiber B G z) →
    Nonempty (((B.Y.group G).model z).representation.Equiv
      (induce ((B.Y.group small).model q)).representation)
  reorder : Nonempty ((induce N₀).representation.Equiv (N τ hτ).representation)
  θ : (B.Y.group G).X ≃ₜ* (B.Y.group G).X
  mvw : ∀ π h, MVWExchange θ (N π h) (P π h)
  negative : ∀ π h (z : B.S.Irr G), (B.Y.group G).Tempered z →
    ∀ j : ((B.Y.group G).model z).representation.IntertwiningMap (N π h).representation, j = 0
  column : ∀ π h, ∃ (z : B.S.Irr G) (v : TableIrr B →₀ ℕ), z.val = (P π h).label ∧
    I (atom π.val.code) = atom (tableFiber B G z) + v ∧
    Pure (fun u => ∃ ξ : TableOcc B, ξ.code = u ∧ ξ.param T.L =
      C.afterEven + {(C.ρ,C.d)} + JacquetBlocks.added C.ρ C.d 1) v

/-- The local comparison hypotheses are needed only for the induction powers
that give the original member and a shortened tempered singleton. -/
def Models : Prop :=
  ∀ (l : ℕ) (s b τ : A.spectrum.Rep), C.m = 2 + 2*l → (s.val.param T.L).count (C.ρ,C.d) = 2 →
    φ = b.val.param T.L + replicate C.m (C.ρ,C.d) →
    (Y.A ^ l) (atom s.val.code) = atom σ.code →
    (Y.B ^ l) (atom b.val.code) = atom τ.val.code →
    ∀ hτ : τ.val.param T.L = C.afterEven, Nonempty (Model T H A C σ I Y l s τ hτ)

end MixedBounded
open MixedBounded

/-- The family inputs of the even tail and the higher string, with vanishing
at missing blocks on the full table. -/
def MixedBoundedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (T : JacquetTable B W) (H : TableJacquetData B E W)
    (A : MixedTail.Scope T.spectrum) (C : StarChain φ p) (σ : TableOcc B)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (Y : InitialBounded.Segment A.spectrum C.ρ C.d),
    H.Actual T.jac → (∀ ξ, TableJacquetData.AbsentTransfer.{t,v,k,i,g,r,o,w,a} T.L ξ T.jac) →
    A.mem σ → σ.param T.L = φ → C.CaseC → (∀ ψ, SeparatesAt A.spectrum.system ψ) →
    (∀ b, Y.weight (A.spectrum.param b + JacquetBlocks.added C.ρ C.d 2) ≤ Y.cap →
      ∀ z, Y.B (atom (A.spectrum.code b)) z ≤ 1) →
    Models T H A C σ I Y →
    (∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
      (∃ G, CuspidalDerivative (T.jac C.ρ e) G) ∧ ∀ v, T.jac C.ρ e (I v) = I (T.jac C.ρ e v)) →
    (∀ ξ, JacquetOccurrence.Outside T C.ρ ξ) ∧
    ∃ D : MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r} T.spectrum C σ I,
      D.scope = A ∧ MixedString.FamilyData T.spectrum C σ I D

#check MixedBoundedStatement
end Langlands.Endoscopy.CoTempered
