import Langlands.Endoscopy.Classification.LocalAubertFactor

/-! # The co-tempered negative side of a mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet Parameter Parameter.LocalKind Parameter.DualPairs CoTempered
open Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o a l t

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- The hypotheses on the negative factors alone, at two specified representatives.
The ambient parameters can be mixed. -/
structure Negative (R : InfinitesimalData.{u,v,w,l} B.C) (J : B.Duality)
    (y x : Key K) (s : A (B.P y).I) (z : A (B.P x).I) where
  row : B.AubertRow R (D.choice x z).neg.key
  align : (D.choice y s).neg.key = row.swap.original
  onto : Function.Surjective (J.dual (B.P (D.choice x z).neg.key).group)
  square : ∀ π, J.sign (B.P (D.choice x z).neg.key).group π ^ 2 = 1
  presents : B.Presents row.swap.original
  assigned : row.Assigned J
  star : row.Star J

namespace Negative
variable {D} {R : InfinitesimalData.{u,v,w,l} B.C} {J : B.Duality}
  {y x : Key K} {s : A (B.P y).I} {z : A (B.P x).I}

/-- Restrict the common Aubert family to the selected co-tempered side. -/
def ofFamily {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (h : (D.choice x z).neg.key.G.degree ≤ n)
    (c : (D.choice x z).neg.key.G.CoTempered (D.choice x z).neg.key.ψ)
    (align : (D.choice y s).neg.key = (U.source (D.choice x z).neg.key h c).swap.original)
    (onto : Function.Surjective (U.J.dual (B.P (D.choice x z).neg.key).group))
    (square : ∀ π, U.J.sign (B.P (D.choice x z).neg.key).group π ^ 2 = 1)
    (hp : B.Presents (D.choice y s).neg.key) (ha : U.Assigned) (hs : U.Star) :
    D.Negative U.R U.J y x s z where
  row := U.source _ h c
  align := align
  onto := onto
  square := square
  presents := align ▸ hp
  assigned := ha _ h c
  star := hs _ h c

/-- The negative field for the ordered pair of endoscopic data. -/
def factor (N : D.Negative R J y x s z) :
    MixedPairing.Factor (D.E y s).negPacket (D.E x z).negPacket :=
  (D.choice y s).neg.mixedFactor (D.choice x z).neg N.row J N.align N.onto N.square
    N.presents N.assigned N.star

theorem beta (N : D.Negative R J y x s z) :
    N.factor.beta = R.beta ((B.P x).minus z) :=
  Side.mixedFactor_beta _ _ N.row J N.align N.onto N.square N.presents N.assigned N.star

variable (T : MixedPairing.Comparison D y x)

theorem neg_zero (N : D.Negative R J y x 0 (T.move 0)) (h : T.neg 0 = N.factor) :
    (T.neg 0).beta = 1 := by
  rw [h,N.beta,map_zero]
  simp [ECR.Parameter.minus,InfinitesimalData.beta,pairCount]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {E : Extension F}

theorem neg_singleton (N : D.Negative R J y x s (T.move s)) (h : T.neg s = N.factor)
    (lift : Option (QuadraticWeilLift F E)) {m : ℕ}
    (gl : ARep nonarchimedean (weilSubgroup F E) m)
    (b : B.C.Block) (hb : (B.P x).minus (T.move s) = {b})
    (e : R.Class ≃ IrreducibleBasis.{t,0} (weilSubgroup F E))
    (he : ∀ c, (match lift with
      | none => dualBasisEquiv (e c)
      | some q => q.conjugateDual (e c)) = e (R.dual c))
    (hc : (R.classes b).map e = infinitesimalClasses (aClassOf gl)) :
    (T.neg s).beta = MixedCross.sign lift (d := fun _ : Fin 1 => m)
      (fun _ => swapRep gl) := by
  rw [h]
  exact Side.mixedFactor_singleton _ _ N.row J N.align N.onto N.square N.presents
    N.assigned N.star lift gl b hb e he hc (swapRep gl) rfl HEq.rfl

end Negative
end Langlands.Endoscopy.Classification.PacketTable.Transfers
