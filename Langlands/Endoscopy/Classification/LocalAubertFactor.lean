import Langlands.Endoscopy.Classification.LocalAubertDiagonal
import Langlands.Endoscopy.CoTempered.MixedPairing
import Langlands.Endoscopy.CoTempered.MixedCross
import Langlands.Endoscopy.Parameter.TwistPairs

/-! # A tempered source factor for the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Parameter Parameter.LocalKind Parameter.DualPairs CoTempered
open Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o l t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
  {R : InfinitesimalData.{u,v,w,l} B.C}

namespace Swap
variable (d : B.Swap x)

theorem original_arthur (hp : B.Presents d.original) : (B.P d.original).sArthur = 0 := by
  rw [ECR.Parameter.sArthur_eq]
  funext j
  have hj : (B.P d.original).block j ∈ (B.P d.original).blocks := by
    rw [ECR.Parameter.blocks,ECR.Catalog.expand]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
      ⟨j,Finset.mem_univ _,rfl⟩))))
  simp [arthurElement,hp.2.mp d.tempered _ hj]

theorem group_eq : (B.P d.original).group = (B.P x).group :=
  B.unique ((B.group_eq d.original).trans (B.group_eq x).symm)

/-- The identification of the groups used for the labels of `old`. -/
def labels : B.S.Irr (B.P d.original).group ≃ B.S.Irr (B.P x).group :=
  Equiv.cast (congrArg B.S.Irr d.group_eq)

theorem labels_apply (j : (B.packet d.original).Occ) :
    d.labels ((B.packet d.original).label j) = d.old.label j := by
  have h : ∀ {G H : B.C.G} (e : G = H) (a : B.S.Irr G),
      Equiv.cast (congrArg B.S.Irr e) a = (e ▸ a : B.S.Irr H) := by
    rintro G _ rfl a
    rfl
  exact h d.group_eq _

end Swap

namespace AubertRow
variable (X : B.AubertRow R x) (J : B.Duality)

private theorem beta_sq (M : Multiset B.C.Block) (R : InfinitesimalData B.C) :
    R.beta M ^ 2 = 1 := by
  rw [InfinitesimalData.beta, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

theorem pairing_arthur (hs : X.Star J) (j : X.swap.old.Occ) :
    (X.packet J).pairing j ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) =
      R.beta (B.P x).blocks * J.sign _ (X.swap.old.label j) := by
  rw [← hs j, ECR.Parameter.sArthur_eq]
  exact (B.P x).family.coTemperedPacket_arthurElement X.weights X.iso R.invol X.swap.old (J.dual _) j

variable (hb : Function.Surjective (J.dual (B.P x).group))
  (hj : ∀ π, J.sign (B.P x).group π ^ 2 = 1)
  (hp : B.Presents X.swap.original) (ha : X.Assigned J) (hs : X.Star J)

/-- The old group identification followed by the duality on the new group. -/
def factorDual : B.S.Irr (B.P X.swap.original).group ≃ B.S.Irr (B.P x).group :=
  X.swap.labels.trans (Equiv.ofBijective (J.dual _) ⟨J.injective _, hb⟩)

include hp ha hs in
theorem transformed : ∀ f : B.S.ConnectedTest (B.P x).group,
    MixedPairing.transformed (P := B.P X.swap.original) (Q := B.P x)
      (B.packet X.swap.original) (X.factorDual J hb) (J.sign _ ∘ X.swap.labels) f =
    R.beta (B.P x).blocks * B.S.connectedValue (B.P x) (B.packet x) f := by
  intro f
  obtain ⟨e,hl,he⟩ := ha
  rw [MixedPairing.transformed, X.swap.original_arthur hp, ECR.Spectrum.weightedValue,
    ECR.Spectrum.connectedValue, ECR.Spectrum.distribution, mul_left_comm]
  rw [congrArg B.C.kind X.swap.group_eq]
  congr 1
  rw [Finset.mul_sum, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  have hpair : (B.packet x).pairing (e j) ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) =
      R.beta (B.P x).blocks * J.sign _ (X.swap.old.label j) :=
    (he j _).trans (X.pairing_arthur J hs j)
  have hlabel : (B.packet x).label (e j) = J.dual _ (X.swap.old.label j) := hl j
  rw [zero_add, hpair, hlabel, map_zero, AddChar.map_zero_eq_one, one_mul,
    MixedPairing.image, ECR.Spectrum.realize_single]
  change J.sign _ (X.swap.labels _) * B.S.theta _ (J.dual _ (X.swap.labels _)) _ = _
  rw [X.swap.labels_apply, ← mul_assoc, ← mul_assoc, ← sq, beta_sq, one_mul]

/-- The signed comparison from the original tempered packet to the prescribed
co-tempered packet, with the sign of the whole target parameter. -/
def factor (hb : Function.Surjective (J.dual (B.P x).group))
    (hj : ∀ π, J.sign (B.P x).group π ^ 2 = 1) (hp : B.Presents X.swap.original)
    (ha : X.Assigned J) (hs : X.Star J) :
    MixedPairing.Factor (S := B.S) (P := B.P X.swap.original) (Q := B.P x)
      (B.packet X.swap.original) (B.packet x) where
  dual := X.factorDual J hb
  sign := J.sign _ ∘ X.swap.labels
  sign_sq := fun π => hj (X.swap.labels π)
  beta := R.beta (B.P x).blocks
  beta_sq := beta_sq _ _
  compare := X.transformed J hb hp ha hs

end AubertRow

namespace Side

private def transportFactor {P Q P' Q' : ECR.Parameter.{u,v,w,i} B.C}
    {L : B.S.PacketAt P} {N : B.S.PacketAt Q}
    (e : P = P') (e' : Q = Q') (T : MixedPairing.Factor L N) :
    MixedPairing.Factor (S := B.S) (P := P') (Q := Q') (e ▸ L) (e' ▸ N) := by
  cases e
  cases e'
  exact T

private theorem transportFactor_beta {P Q P' Q' : ECR.Parameter.{u,v,w,i} B.C}
    {L : B.S.PacketAt P} {N : B.S.PacketAt Q}
    (e : P = P') (e' : Q = Q') (T : MixedPairing.Factor L N) :
    (transportFactor (B := B) e e' T).beta = T.beta := by
  cases e
  cases e'
  rfl

variable {y : Key K} {L M : Multiset B.C.Block}
  (source : B.Side x L) (target : B.Side y M)
  (X : B.AubertRow R target.key) (J : B.Duality)
  (align : source.key = X.swap.original)
  (hb : Function.Surjective (J.dual (B.P target.key).group))
  (hj : ∀ π, J.sign (B.P target.key).group π ^ 2 = 1)
  (hp : B.Presents X.swap.original) (ha : X.Assigned J) (hs : X.Star J)

/-- Compare the two packets exactly as they occur in the ordered endoscopic data. -/
def mixedFactor (align : source.key = X.swap.original)
    (hb : Function.Surjective (J.dual (B.P target.key).group))
    (hj : ∀ π, J.sign (B.P target.key).group π ^ 2 = 1)
    (hp : B.Presents X.swap.original) (ha : X.Assigned J) (hs : X.Star J) :
    MixedPairing.Factor (S := B.S) (P := source.factor.param) (Q := target.factor.param)
      (source.eq ▸ B.packet source.key) (target.eq ▸ B.packet target.key) := by
  apply transportFactor (B := B) source.eq target.eq
  rw [align]
  exact X.factor J hb hj hp ha hs

theorem beta_untwisted (R : InfinitesimalData B.C) : R.beta (B.P target.key).blocks = R.beta M := by
  obtain ⟨e, he, hc⟩ := R.twist _ target.factor.isCharacter target.factor.selfDual
  have h : (M.map (B.C.twist target.factor.eta)).bind R.classes =
      (M.bind R.classes).map e := by
    simp only [Multiset.bind_map, Multiset.map_bind, hc]
  rw [target.eq, target.factor.twisted, InfinitesimalData.beta, h, pairCount_map e he]
  rfl

theorem mixedFactor_beta :
    (source.mixedFactor target X J align hb hj hp ha hs).beta = R.beta M := by
  unfold mixedFactor
  rw [transportFactor_beta, ← target.beta_untwisted R]
  obtain ⟨k, f, h⟩ := source
  change k = X.swap.original at align
  subst k
  rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {E : Extension F}
  (lift : Option (QuadraticWeilLift F E)) {m n : ℕ}
  (G : ARep nonarchimedean (weilSubgroup F E) m)

/-- The singleton on the tempered side has the same infinitesimal classes
as the co-tempered block. The comparison permits a change of Weil coordinates. -/
theorem mixedFactor_singleton (b : B.C.Block) (hM : M = {b})
    (e : R.Class ≃ IrreducibleBasis.{t,0} (weilSubgroup F E))
    (he : ∀ c, (match lift with
      | none => dualBasisEquiv (e c)
      | some s => s.conjugateDual (e c)) = e (R.dual c))
    (hc : (R.classes b).map e = infinitesimalClasses (aClassOf G))
    (Z : ARep nonarchimedean (weilSubgroup F E) n)
    (hd : n = m) (hz : HEq Z (swapRep G)) :
    (source.mixedFactor target X J align hb hj hp ha hs).beta =
      MixedCross.sign lift (d := fun _ : Fin 1 => n) (fun _ => Z) := by
  cases hd
  obtain rfl := eq_of_heq hz
  rw [mixedFactor_beta, hM, InfinitesimalData.beta, Multiset.singleton_bind,
    MixedCross.sign, Fintype.sum_unique]
  have h : infinitesimalClasses (aClassOf (swapRep G)) =
      infinitesimalClasses (aClassOf G) := infinitesimalClasses_swap (aClassOf G)
  rw [h, ← hc]
  congr 1
  exact (pairCount_map e he _).symm

end Side
end Langlands.Endoscopy.Classification.PacketTable
