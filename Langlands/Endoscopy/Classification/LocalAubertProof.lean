import Langlands.Endoscopy.Classification.LocalAubertStatement

/-! # Joint application of the Aubert calculations to one table packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable.AubertFamily
open scoped Classical

universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}

/-- Packets that agree up to reindexing of occurrences have the same distribution. -/
theorem distribution_of_matches {P : ECR.Parameter.{u,v,w,i} B.C} {p q : B.S.PacketAt P}
    (h : p.Matches q (Equiv.refl _) (AddEquiv.refl _)) (s : A P.I) (f : B.S.Test P.group) :
    B.S.distribution P q s f = B.S.distribution P p s f := by
  obtain ⟨e, hl, hp⟩ := h
  simp only [Equiv.refl_apply, AddEquiv.refl_apply] at hl hp
  unfold ECR.Spectrum.distribution
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hl, hp]

/-- A character of the component quotient takes the values `1` and `-1`
on every full representative, since the quotient has exponent two. -/
theorem character_sign {P : ECR.Parameter.{u,v,w,i} B.C} (χ : AddChar P.family.Full ℂ)
    (s : A P.I) :
    χ (P.family.centralRelations.mkQ s) = 1 ∨ χ (P.family.centralRelations.mkQ s) = -1 := by
  have h2 : s + s = 0 := funext fun j => CharTwo.add_self_eq_zero (s j)
  have h : χ (P.family.centralRelations.mkQ s) * χ (P.family.centralRelations.mkQ s) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← map_add, h2, map_zero, AddChar.map_zero_eq_one]
  exact mul_self_eq_one_iff.mp h

namespace AubertRow
variable {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K} (X : B.AubertRow R x)
    (J : B.Duality)

/-- Under the assignment, the distribution of the table packet at an allowed test is the
Aubert sum times the correction character and the sign of the whole parameter. -/
theorem distribution_eq (ha : X.Assigned J) (hs : X.Star J) (hv : X.Virtual J)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) s f) :
    B.S.distribution (B.P x) (B.packet x) s f =
      (X.data J hs hv).correction s * R.beta (B.P x).blocks * X.sum J s f := by
  rw [distribution_of_matches ha]
  exact (X.data J hs hv).distribution s f hf

/-- The connected value of the table packet is the sign of the parameter times the
virtual sum at the trivial representative. -/
theorem connectedValue_eq (ha : X.Assigned J) (hs : X.Star J) (hv : X.Virtual J)
    (t : B.S.ConnectedTest (B.P x).group) :
    B.S.connectedValue (B.P x) (B.packet x) t = R.beta (B.P x).blocks * X.sum J 0 t.val := by
  unfold ECR.Spectrum.connectedValue
  rw [distribution_of_matches ha]
  exact (X.data J hs hv).connectedValue t

/-- The correction character times the sign of the parameter is the product of the
signs of the two halves of the splitting at `s`. -/
theorem correction_mul (hs : X.Star J) (hv : X.Virtual J) (s : A (B.P x).I) :
    (X.data J hs hv).correction s * R.beta (B.P x).blocks =
      R.beta ((B.P x).plus s) * R.beta ((B.P x).minus s) :=
  (X.data J hs hv).correction_mul_blockSign R.classes X.good X.bad s

/-- The correction character takes values of square one. -/
theorem correction_mul_self (hs : X.Star J) (hv : X.Virtual J) (s : A (B.P x).I) :
    (X.data J hs hv).correction s * (X.data J hs hv).correction s = 1 :=
  (B.P x).family.overlapCharacter_sq _ _ _ _

/-- The sign of a twisted factor equals the sign of the multiset of blocks it twists. -/
theorem beta_factor (hs : X.Star J) (hv : X.Virtual J) {M : Multiset B.C.Block}
    (F : (B.P x).Factor M) : R.beta F.param.blocks = R.beta M := by
  obtain ⟨e, he, te⟩ := R.twist _ F.isCharacter F.selfDual
  exact (X.data J hs hv).blockSign_factor R.classes F e he (fun b _ => te b)

end AubertRow

namespace AubertFamily
variable {n : ℕ} (U : AubertFamily.{u,v,w,i,g,r,o,l} B n)

/-- The connected value of a packet transported along an identification of parameters. -/
theorem cast_connectedValue (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual) {y : Key K}
    (hy : y.G.degree ≤ n ∧ y.G.CoTempered y.ψ) {Q : ECR.Parameter.{u,v,w,i} B.C}
    (e : B.P y = Q) (t : B.S.ConnectedTest Q.group) :
    B.S.connectedValue Q (e ▸ B.packet y) t = U.R.beta (B.P y).blocks *
      (U.source y hy.1 hy.2).sum U.J 0
        ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group e.symm) ▸ t.val) := by
  subst e
  exact (U.source y hy.1 hy.2).connectedValue_eq U.J (ha y hy.1 hy.2) (hs y hy.1 hy.2)
    (hv y hy.1 hy.2) t

/-- The connected value of the packet supplied by the table to a side of a splitting. -/
theorem side_connectedValue (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual) {x : Key K}
    {M : Multiset B.C.Block} (d : B.Side x M)
    (hd : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)
    (t : B.S.ConnectedTest d.factor.param.group) :
    B.S.connectedValue d.factor.param (d.eq ▸ B.packet d.key) t =
      U.R.beta (B.P d.key).blocks * U.sideSum d hd t :=
  U.cast_connectedValue ha hs hv hd d.eq t

end AubertFamily
end PacketTable

/-- AGIKMS Theorem 5.4.1 in conditional form: the prescribed pairing, both
character relations and multiplicity freedom for the very same table packet. -/
theorem localAubert : LocalAubertStatement.{u,v,w,i,g,r,o,a,l} := by
  intro W _ _ L G ψ c B D x U T closed hti ha hs hv hp hn he
  have hax := ha x le_rfl c
  have hsx := hs x le_rfl c
  have hvx := hv x le_rfl c
  obtain ⟨e, hl, hpr⟩ := hax
  simp only [Equiv.refl_apply, AddEquiv.refl_apply] at hl hpr
  -- The prescribed pairing on every full representative.
  have hpre : (U.source x le_rfl c).Prescribed U.J := by
    refine ⟨e, hl, fun j s => ?_⟩
    have hne : U.R.beta ((B.P x).plus s) * U.R.beta ((B.P x).minus s) ≠ 0 := by
      unfold InfinitesimalData.beta
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    have h1 : B.sign x (e j) s = ((U.source x le_rfl c).data U.J hsx hvx).correction s *
        (U.source x le_rfl c).swap.old.pairing j ((B.P x).family.centralRelations.mkQ s) :=
      hpr j _
    refine h1.trans ?_
    congr 1
    rw [eq_div_iff hne, ← (U.source x le_rfl c).correction_mul U.J hsx hvx s, ← mul_assoc,
      (U.source x le_rfl c).correction_mul_self U.J hsx hvx s, one_mul]
  -- Both character relations for the table packet.
  have hchar : L.Character G ψ := by
    refine ⟨⟨L.presents _ x, fun j s => PacketTable.character_sign _ s⟩, ?_, ?_⟩
    · intro f t hm
      rw [(U.source x le_rfl c).connectedValue_eq U.J (ha x le_rfl c) hsx hvx t, hn f,
        hp f t hm]
    · intro s f hf t hm
      have h1 := U.side_connectedValue ha hs hv (D.choice x s).pos (closed s).1 t.1
      have h2 := U.side_connectedValue ha hs hv (D.choice x s).neg (closed s).2 t.2
      have hpos : U.R.beta (B.P (D.choice x s).pos.key).blocks = U.R.beta ((B.P x).plus s) := by
        rw [(D.choice x s).pos.eq]
        exact (U.source x le_rfl c).beta_factor U.J hsx hvx _
      have hneg : U.R.beta (B.P (D.choice x s).neg.key).blocks =
          U.R.beta ((B.P x).minus s) := by
        rw [(D.choice x s).neg.eq]
        exact (U.source x le_rfl c).beta_factor U.J hsx hvx _
      refine (congrArg₂ (· * ·) h1 h2).trans ?_
      rw [(U.source x le_rfl c).distribution_eq U.J (ha x le_rfl c) hsx hvx s f hf,
        he s f hf t hm, hpos, hneg, mul_mul_mul_comm,
        ← (U.source x le_rfl c).correction_mul U.J hsx hvx s]
  -- Multiplicity freedom from the tempered source.
  have hmf : (B.packet x).MultiplicityFree := by
    obtain ⟨-, -, hb, -⟩ := hti G le_rfl (U.source x le_rfl c).swap.φ
      (U.source x le_rfl c).swap.tempered
    have hcast : ∀ {G₁ G₂ : B.C.G} (h : G₁ = G₂) (u v : B.S.Irr G₁),
        (h ▸ u : B.S.Irr G₂) = h ▸ v → u = v := by
      intro _ _ h u v huv
      subst h
      exact huv
    intro j k hjk
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [hl, hl] at hjk
    have h1 := U.J.injective _ hjk
    have h2 := hcast _ _ _ h1
    exact congrArg e (hb.1 (Subtype.ext h2))
  exact ⟨hpre, hchar, hmf⟩

end Langlands.Endoscopy.Classification
