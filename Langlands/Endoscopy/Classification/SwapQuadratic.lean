import Langlands.Endoscopy.Classification.SwapLabels
import Langlands.Endoscopy.Parameter.BaseSupport

/-! # Quadratic Weil labels for an Aubert family -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open CoTempered CoTempered.StarFieldModels Parameter Parameter.LocalKind Packet.JordanOrder
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u v w i g r o t
variable {W : Type u} [Group W] [TopologicalSpace W] {q : Quadratic W}
    {B : PacketTable.{u,v,w,i,g,r,o} (some q)} {P : StarPlace.{t,u} W}
    {s : QuadraticWeilLift P.F P.E} {R : ECR.WeilCatalog B.C s}
    {M : StarFieldModels P B} {n : ℕ}

/-- A common field realization for the bounded co-tempered rows. The Weil
blocks witnessing the decomposition need not use the chosen matrices. -/
structure QuadraticRows (n : ℕ) (R : ECR.WeilCatalog B.C s) (M : StarFieldModels P B) where
  J : B.Duality
  swap : ∀ x : Key (some q), x.G.degree ≤ n → x.G.CoTempered x.ψ → B.Swap x
  blocks : ∀ x : Key (some q), x.G.degree ≤ n → x.G.CoTempered x.ψ →
    ECR.WeilDecomposition R (B.P x)
  same : ∀ b, R.realize b = aClassOf (M.rep b)
  trivial : ∀ x : Key (some q), x.G.degree ≤ n → x.G.CoTempered x.ψ → M.TrivialDeligne x

namespace QuadraticRows
variable (H : QuadraticRows n R M)

def family : B.AubertFamily.{u,v,w,i,g,r,o,max t 1} n where
  R := .ofQuadratic R
  J := H.J
  source x h c := .ofQuadratic (H.swap x h c) (H.blocks x h c)

def bases : H.family.Bases := fun x h c =>
  AubertRow.quadraticBases (H.swap x h c) (H.blocks x h c)

/-- The quadratic catalog and the tensor coordinates give identical base
labels, even for even-length strings which have no middle term. -/
def labels : WeilLabels H.bases M where
  names := Function.Embedding.refl _
  trivial := H.trivial
  label x h c j := by
    change ((H.blocks x h c).good j).base = (weilBlock (H.trivial x h c) (good_mem x j)).base
    apply Multiset.singleton_inj.mp
    rw [← ((H.blocks x h c).good j).baseSupport_eq,
      ← (weilBlock (H.trivial x h c) (good_mem x j)).baseSupport_eq,
      ← (H.blocks x h c).realizes, H.same]
    rfl
  paired x h c b hb := by
    change (infinitesimalClasses (R.realize b)).map id = _
    rw [Multiset.map_id, H.same]

private theorem copies {m d : ℕ+} (X : WeilArthurBlock P.F P.E m d) :
    infinitesimalClasses (withoutArthurClass (aClassOf X.A)) = Multiset.replicate d X.base := by
  change matrixConstituents (diagonalWeil (withoutArthur X.A) (artinNorm P.F P.E)) = _
  rw [withoutArthur_tensor _ X.φ _ X.tensor, X.singleton, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Multiset.nsmul_singleton]

/-- Both the length and the conjugate-dual equivalence follow from the
multiset comparison on restriction away from the Arthur factor. -/
private theorem recover {m m' d d' : ℕ+} (X : WeilArthurBlock P.F P.E m d)
    (Y : WeilArthurBlock P.F P.E m' d')
    (h : infinitesimalClasses (withoutArthurClass (aClassOf Y.A)) =
      (infinitesimalClasses (withoutArthurClass (aClassOf X.A))).map s.conjugateDual) :
    d' = d ∧ Nonempty (FiniteRepresentation.Equiv Y.weil.val
      (dual (restrict s.action.toMonoidHom X.weil.val))) := by
  rw [copies Y, copies X, Multiset.map_replicate] at h
  have hd := congrArg Multiset.card h
  rw [Multiset.card_replicate, Multiset.card_replicate] at hd
  refine ⟨Subtype.ext hd,?_⟩
  have he : Y.base = s.conjugateDual X.base := by
    apply Multiset.eq_of_mem_replicate (n := d.val)
    rw [← h]
    exact Multiset.mem_replicate.mpr ⟨d'.ne_zero,rfl⟩
  have hc := congrArg (underlyingClass _) he
  rw [s.conjugateDual_class] at hc
  exact Quotient.exact hc

private theorem pair {m m' d d' : ℕ+} (X : WeilArthurBlock P.F P.E m d)
    (Y : WeilArthurBlock P.F P.E m' d') (hd : d' = d)
    (he : Nonempty (FiniteRepresentation.Equiv Y.weil.val
      (dual (restrict s.action.toMonoidHom X.weil.val)))) :
    ∃ (a a' l : ℕ+) (U : WeilArthurBlock P.F P.E a l) (V : WeilArthurBlock P.F P.E a' l),
      (⟨_,aClassOf X.A⟩ : ECR.SizedArthur P.F P.E) = ⟨_,aClassOf U.A⟩ ∧
      (⟨_,aClassOf Y.A⟩ : ECR.SizedArthur P.F P.E) = ⟨_,aClassOf V.A⟩ ∧
      Nonempty (FiniteRepresentation.Equiv V.weil.val
        (dual (restrict s.action.toMonoidHom U.weil.val))) := by
  subst d'
  exact ⟨_,_,_,X,Y,rfl,rfl,he⟩

/-- Construct the actual decompositions using the chosen field matrices.
Only the paired part needs a comparison with conjugate duality. -/
def ofFields (J : B.Duality)
    (swap : ∀ x : Key (some q), x.G.degree ≤ n → x.G.CoTempered x.ψ → B.Swap x)
    (same : ∀ b, R.realize b = aClassOf (M.rep b)) (lift : P.lift = some s)
    (trivial : ∀ x : Key (some q), x.G.degree ≤ n → x.G.CoTempered x.ψ → M.TrivialDeligne x)
    (paired : ∀ x : Key (some q), x.G.degree ≤ n → x.G.CoTempered x.ψ → ∀ b ∈ (B.P x).bad,
      infinitesimalClasses (withoutArthurClass (R.realize (B.C.dualConj b))) =
        (infinitesimalClasses (withoutArthurClass (R.realize b))).map s.conjugateDual) :
    QuadraticRows n R M where
  J := J
  swap := swap
  same := same
  trivial := trivial
  blocks x h c := {
    good := fun j => weilBlock (trivial x h c) (good_mem x j)
    realizes := fun j => same _
    pairing := by
      intro j
      have hp := weil_parity (trivial x h c) (good_mem x j) ((B.P x).good j)
      rw [lift] at hp
      obtain ⟨f,hf,_⟩ := hp.2
      exact ⟨f,hf⟩
    paired := by
      intro b hb
      have hx : b ∈ (B.P x).blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
      have hy : B.C.dualConj b ∈ (B.P x).blocks :=
        Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨b,hb,rfl⟩))
      let X := weilBlock (trivial x h c) hx
      let Y := weilBlock (trivial x h c) hy
      have ha := paired x h c b hb
      rw [same, same] at ha
      obtain ⟨hd,he⟩ := recover (s := s) X Y ha
      rw [same, same]
      exact pair (s := s) X Y hd he }

end QuadraticRows
end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
