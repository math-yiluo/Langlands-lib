import Langlands.Endoscopy.Weighted.DiagramPairBlocks
import Langlands.Endoscopy.Weighted.DiagramSectionFactors

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry Principal DiagramAmbient Matrix FoldedLift
open scoped Classical MatrixGroups
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace AbsoluteWord.Projected
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {J M : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M]
  {I : Type} [Fintype I] {n : Λ → J} {j : M →* J} {u : AbsoluteWord I n}
  {y : a.Pos → M} {h : Λ} {i : a.Pos} {O S : Type*} [Fintype O] [Group S]

/-- One simple representative for every member of the inversion fibre. -/
structure Singles (d : u.Projected a j y) (w : a.AdjacentChamber h i) (g : J)
    (φ : O → S →* J) (v : O → S) where
  norm : d.Normalized w
  fixed : h • g = g
  b : O → u.L
  x : O → u.o.pos
  simple : ∀ k, u.o.signs.SimpleLift u.G (b k) (x k)
  unique : Function.Injective x
  orth : ∀ k l, k ≠ l → u.o.signs.back (b k) (x l) = x l
  lift : ∀ k, d.carry w g (u.word (b k)) = φ k (v k)
  covers : ∀ e, d.p.positiveIndex (u.o.signs.back (d.lift w).l e) = i ↔ ∃ k, e = x k

/-- Each pair of simple representatives accounts for three inversions. -/
structure Pairs (d : u.Projected a j y) (w : a.AdjacentChamber h i) (g : J)
    (φ : O → S →* J) (v v' : O → S) where
  norm : d.Normalized w
  fixed : h • g = g
  r : O → u.o.signs.AdjacentLifts u.G
  orth : ∀ k l, k ≠ l → ∀ e, (r l).member e →
    u.o.signs.back (r k).a e = e ∧ u.o.signs.back (r k).b e = e
  left : ∀ k, d.carry w g (u.word (r k).a) = φ k (v k)
  right : ∀ k, d.carry w g (u.word (r k).b) = φ k (v' k)
  covers : ∀ e, d.p.positiveIndex (u.o.signs.back (d.lift w).l e) = i ↔ ∃ k, (r k).member e

variable {d : u.Projected a j y} {w : a.AdjacentChamber h i} {g : J}
  {φ : O → S →* J} {v v' : O → S} (comm : Pairwise fun k l => ∀ x y, Commute (φ k x) (φ l y))

theorem Singles.product (s : d.Singles w g φ v) :
    g * d.value w * (h • g)⁻¹ = MonoidHom.noncommPiCoprod φ comm v :=
  s.norm.simple s.fixed φ comm s.b s.x v s.simple s.unique s.orth s.lift s.covers

theorem Pairs.product (s : d.Pairs w g φ v v') :
    g * d.value w * (h • g)⁻¹ = MonoidHom.noncommPiCoprod φ comm (fun k => v k * v' k * v k) :=
  s.norm.adjacent s.fixed φ comm s.r v v' s.orth s.left s.right s.covers

end AbsoluteWord.Projected

namespace WeylCup.SignedAction.Words.Sections
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  {w : a.AdjacentChamber h i} {p : C.WallPairs i.val}
  {J M N : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N]
  {Z : TorusComplex Λ M N} {K : Type} [Field K] {δ : Λ →* MulAut Kˣ}
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}
  {U : AbsoluteTorus Q Z Kˣ} {q : U.Cover} {d : p.InDatum Q}
  {n m : Λ → J} {j : M →* J} {r : a.orientation.signs.Coordinates δ Z}
  {L : SignedAction Γ a.orientation.signs} {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ}
  {x : L.Words r j n m g v A₀ B₀} {I I' : Type} [Fintype I] [Fintype I']
  {s : x.Sections I I'} {V : Type*} [AddCommGroup V] [DistribMulAction J V] [DistribMulAction Λ V]

/-- One homomorphism per adjacent pair. The two simple coroot relations
and the two outer simple representatives are specified separately. -/
structure PairRepresentatives (s : x.Sections I I') (w : a.AdjacentChamber h i)
    (U : AbsoluteTorus Q Z Kˣ) (p : C.WallPairs i.val) where
  φ : C.highestLifts i.val → SL(3,K) →* J
  comm : Pairwise fun k l => ∀ x y, Commute (φ k x) (φ l y)
  left : ∀ k t, φ k (firstCoroot t) = j (U.coroot (p.leg k false) t)
  right : ∀ k t, φ k (secondCoroot t) = j (U.coroot (p.leg k true) t)
  outer : s.p.Pairs w 1 φ (fun _ => FoldedLift.first K) (fun _ => FoldedLift.second K)

namespace PairRepresentatives
variable (R : PairRepresentatives s w U p)

def product := MonoidHom.noncommPiCoprod R.φ R.comm

theorem matrices (q : U.Cover) (d : p.InDatum Q) : (d.sc q).Matrices j R.product where
  first t := AbsoluteWord.Projected.diagonal R.φ R.comm j _ _ (fun k => R.left k (t k))
  second t := AbsoluteWord.Projected.diagonal R.φ R.comm j _ _ (fun k => R.right k (t k))

theorem longest_eq : (s.words w).first h = R.product (fun _ => longest K) := by
  have e := R.outer.product R.comm
  rw [smul_one,inv_one,one_mul,mul_one] at e
  exact e

/-- The negative sign uses the highest-root copy of the rank one group. -/
def cornerLift (q : U.Cover) (d : p.InDatum Q) (c : C.highestLifts i.val → Kˣ)
    (inner : s.q.Singles w g R.φ (fun k => corner (rescale ![c k,1] (reflection K)))) :
    CornerLift s w q d where
  φ := R.product
  matrix := R.matrices q d
  c := c
  outer := R.longest_eq
  inner := inner.product R.comm

/-- The positive sign uses the pinned rank one homomorphism and the
coefficients on the two legs of each vector. -/
def matrixLift [CharZero K] (F : PairPinning w q s V) (d : p.InDatum Q)
    (inner : s.q.Singles w g R.φ (fun k => rescale
      ![F.c (p.leg k false) * F.c (p.leg k true),F.c (p.leg k true),1] (pinned K (reflection K)))) :
    F.MatrixLift d where
  φ := R.product
  matrix := R.matrices q d
  outer := R.longest_eq
  inner := inner.product R.comm

end PairRepresentatives
end WeylCup.SignedAction.Words.Sections
end Langlands.Endoscopy.Weighted
