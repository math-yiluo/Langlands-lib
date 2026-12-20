import Langlands.Endoscopy.Classification.LocalAubertTranspose
import Langlands.Endoscopy.ECR.FormalCharacters

/-! # Aubert duality under principal twisted GL transfer and ordered endoscopic transfer -/

noncomputable section

namespace Langlands.Endoscopy.ECR.Spectrum
open Packet
universe u v w i g r o

variable {C : Catalog.{u,v,w}} (S : Spectrum.{u,v,w,g,r} C)

/-- The normalized packet sum at a representative as a formal combination of irreducibles. -/
def virtualPacket (P : Parameter.{u,v,w,i} C) (Q : S.PacketAt.{u,v,w,i,g,r,o} P) (s : A P.I) :
    S.Irr P.group →₀ ℂ :=
  ∑ j, Finsupp.single (Q.label j)
    ((↑(C.kind P.group).index : ℂ)⁻¹ * Q.pairing j (P.family.centralRelations.mkQ s))

theorem realize_virtualPacket (P : Parameter.{u,v,w,i} C) (Q : S.PacketAt.{u,v,w,i,g,r,o} P)
    (s : A P.I) (f : S.Test P.group) :
    S.realize P.group (S.virtualPacket P Q s) f = (↑(C.kind P.group).index : ℂ)⁻¹ *
      ∑ j, Q.pairing j (P.family.centralRelations.mkQ s) * S.theta P.group (Q.label j) f := by
  simp only [virtualPacket, map_sum, Finset.sum_apply, realize_single, Finset.mul_sum, mul_assoc]

theorem realize_virtualPacket_add (P : Parameter.{u,v,w,i} C)
    (Q : S.PacketAt.{u,v,w,i,g,r,o} P) (s : A P.I) (f : S.Test P.group) :
    S.realize P.group (S.virtualPacket P Q (s + P.sArthur)) f = S.distribution P Q s f := by
  rw [realize_virtualPacket]
  rfl

theorem theta_heq {G G' : C.G} (e : G = G') {π : S.Irr G} {π' : S.Irr G'}
    {f : S.Test G} {f' : S.Test G'} (hπ : HEq π π') (hf : HEq f f') :
    S.theta G π f = S.theta G' π' f' := by
  subst e
  rw [eq_of_heq hπ, eq_of_heq hf]

theorem connectedValue_heq {P P' : Parameter.{u,v,w,i} C} (e : P = P')
    {Q : S.PacketAt.{u,v,w,i,g,r,o} P} {Q' : S.PacketAt.{u,v,w,i,g,r,o} P'}
    {t : S.ConnectedTest P.group} {t' : S.ConnectedTest P'.group} (hQ : HEq Q Q')
    (ht : HEq t t') : S.connectedValue P Q t = S.connectedValue P' Q' t' := by
  subst e
  rw [eq_of_heq hQ, eq_of_heq ht]

theorem connected_cast_val {G G' : C.G} (e : G = G') (t : S.ConnectedTest G) :
    (cast (congrArg S.ConnectedTest e) t).val = cast (congrArg S.Test e) t.val := by
  subst e
  rfl

theorem connected_val_heq {G G' : C.G} (e : G = G') {t : S.ConnectedTest G}
    {t' : S.ConnectedTest G'} (h : HEq t t') : HEq t.val t'.val := by
  subst e
  rw [eq_of_heq h]

end Langlands.Endoscopy.ECR.Spectrum

namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
universe u v w i g r o a l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

namespace Duality
variable (J : B.Duality)

/-- Linear extension of the virtual characters at the component `s`. -/
def realize (P : ECR.Parameter.{u,v,w,i} B.C) (s : A P.I) :
    (B.S.Irr P.group →₀ ℂ) →ₗ[ℂ] (B.S.Test P.group → ℂ) :=
  Finsupp.linearCombination ℂ (J.virtual P s)

@[simp] theorem realize_single (P : ECR.Parameter.{u,v,w,i} B.C) (s : A P.I)
    (π : B.S.Irr P.group) (c : ℂ) (f : B.S.Test P.group) :
    J.realize P s (Finsupp.single π c) f = c * J.virtual P s π f := by
  simp [realize]

theorem realize_virtualPacket (P : ECR.Parameter.{u,v,w,i} B.C)
    (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) (s t : A P.I) (f : B.S.Test P.group) :
    J.realize P s (B.S.virtualPacket P Q t) f =
      (↑(B.C.kind P.group).index : ℂ)⁻¹ *
        ∑ j, Q.pairing j (P.family.centralRelations.mkQ t) * J.virtual P s (Q.label j) f := by
  simp only [ECR.Spectrum.virtualPacket, realize, map_sum, Finset.sum_apply,
    Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Duality

namespace AubertRow
variable {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K} (X : B.AubertRow R x) (J : B.Duality)

theorem sum_eq (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    X.sum J s f = J.realize (B.P x) s (B.S.virtualPacket (B.P x) X.swap.old s) f := by
  rw [J.realize_virtualPacket]
  rfl

end AubertRow

/-- At a tempered key presented by the table the Arthur element vanishes. -/
theorem sArthur_eq_zero {x : Key K} (hp : B.Presents x) (ht : x.G.Tempered x.ψ) :
    (B.P x).sArthur = 0 := by
  unfold ECR.Parameter.sArthur
  refine Finset.sum_eq_zero fun j hj => ?_
  exfalso
  have h1 : B.C.arthurDim ((B.P x).block j) = 1 := (hp.2.1 ht) _ (by
    simp [ECR.Parameter.blocks, ECR.Catalog.expand])
  have h2 := (Finset.mem_filter.1 hj).2
  rw [h1] at h2
  exact Nat.not_even_one h2

theorem realize_tempered {x : Key K} (hp : B.Presents x) (ht : x.G.Tempered x.ψ)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.realize (B.P x).group (B.S.virtualPacket (B.P x) (B.packet x) s) f =
      B.S.distribution (B.P x) (B.packet x) s f := by
  rw [← ECR.Spectrum.realize_virtualPacket_add, sArthur_eq_zero hp ht, add_zero]

theorem connectedValue_tempered {x : Key K} (hp : B.Presents x) (ht : x.G.Tempered x.ψ)
    (t : B.S.ConnectedTest (B.P x).group) :
    B.S.realize (B.P x).group (B.S.virtualPacket (B.P x) (B.packet x) 0) t.val =
      B.S.connectedValue (B.P x) (B.packet x) t :=
  realize_tempered hp ht 0 t.val

namespace Swap
variable {x : Key K} (d : B.Swap x)

theorem packetGroup_eq : (B.P d.original).group = (B.P x).group :=
  B.unique ((B.group_eq d.original).trans (B.group_eq x).symm)

/-- Full tests at the swapped key in the coordinates of the original key. -/
def test (f : B.S.Test (B.P x).group) : B.S.Test (B.P d.original).group :=
  cast (congrArg B.S.Test d.packetGroup_eq.symm) f

/-- Connected tests at the swapped key in the coordinates of the original key. -/
def connected (t : B.S.ConnectedTest (B.P x).group) :
    B.S.ConnectedTest (B.P d.original).group :=
  cast (congrArg B.S.ConnectedTest d.packetGroup_eq.symm) t

theorem connected_val (t : B.S.ConnectedTest (B.P x).group) :
    (d.connected t).val = d.test t.val :=
  B.S.connected_cast_val d.packetGroup_eq.symm t

/-- The old packet sum at the swapped key is the packet sum at the original key,
at the representative corresponding under the comparison of component quotients. -/
theorem realize_old (s : A (B.P x).I) (s' : A (B.P d.original).I)
    (hq : d.quotient ((B.P x).family.centralRelations.mkQ s) =
      (B.P d.original).family.centralRelations.mkQ s')
    (f : B.S.Test (B.P x).group) :
    B.S.realize (B.P x).group (B.S.virtualPacket (B.P x) d.old s) f =
      B.S.realize (B.P d.original).group
        (B.S.virtualPacket (B.P d.original) (B.packet d.original) s') (d.test f) := by
  rw [ECR.Spectrum.realize_virtualPacket, ECR.Spectrum.realize_virtualPacket]
  have hi : (B.C.kind (B.P x).group).index = (B.C.kind (B.P d.original).group).index := by
    rw [d.packetGroup_eq]
  rw [hi]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · show (B.packet d.original).pairing j (d.quotient _) = _
    rw [hq]
  · refine B.S.theta_heq d.packetGroup_eq.symm ?_ ?_
    · exact eqRec_heq _ _
    · exact (cast_heq _ _).symm

end Swap

namespace Transfers
variable (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (J : B.Duality)

/-- Twisted transfer commutes with Aubert duality for the given twisted distribution
`Θ` and its dual `T`: whenever `Θ` is the transfer of a finite virtual character,
`T` is the transfer of its dual. -/
def PrincipalAubert (Θ T : AubertFamily.Twisted D x) : Prop :=
  ∀ v : B.S.Irr (B.P x).group →₀ ℂ,
    (∀ f t, (D.L x).matching (D.L x).principal f t → Θ f = B.S.realize _ v t.val) →
    ∀ f t, (D.L x).matching (D.L x).principal f t → T f = J.realize (B.P x) 0 v t.val

/-- Ordinary or outer transfer from the ordered factors commutes with Aubert duality,
on the component of the full group given by `s`. -/
def EndoscopicAubert (s : A (B.P x).I) : Prop :=
  ∀ (v : B.S.Irr (B.P x).group →₀ ℂ)
    (vp : B.S.Irr (B.P (D.choice x s).pos.key).group →₀ ℂ)
    (vn : B.S.Irr (B.P (D.choice x s).neg.key).group →₀ ℂ),
    (∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
      B.S.realize _ v f = B.S.realize _ vp ((D.choice x s).pos.atKey rfl t.1).val *
        B.S.realize _ vn ((D.choice x s).neg.atKey rfl t.2).val) →
    ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
      J.realize (B.P x) s v f =
        J.realize (B.P (D.choice x s).pos.key) 0 vp ((D.choice x s).pos.atKey rfl t.1).val *
          J.realize (B.P (D.choice x s).neg.key) 0 vn ((D.choice x s).neg.atKey rfl t.2).val

end Transfers

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

theorem sideSum_eq {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (a : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)
    (t : B.S.ConnectedTest d.factor.param.group) :
    U.sideSum d a t = U.J.realize (B.P d.key) 0
      (B.S.virtualPacket (B.P d.key) (U.source d.key a.1 a.2).swap.old 0)
      (d.atKey rfl t).val := by
  rw [sideSum, AubertRow.sum_eq]
  refine congrArg _ (eq_of_heq ((eqRec_heq _ _).trans ?_))
  exact B.S.connected_val_heq (congrArg ECR.Parameter.group d.eq.symm) (eqRec_heq _ _).symm

variable (D : Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ)

/-- Change of key for the principal comparison: every matching pair at the swapped
key gives a matching pair at the original key with the same connected test, on which
`Θ` is the twisted character of the original key. -/
def PrincipalKeys (Θ : Twisted D x) : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t →
    ∃ f', (D.L (U.source x h c).swap.original).matching
        (D.L (U.source x h c).swap.original).principal f' ((U.source x h c).swap.connected t) ∧
      Θ f = (D.L (U.source x h c).swap.original).extendedTheta f'

theorem principal_of_aubert (Θ T : Twisted D x) (hA : D.PrincipalAubert x U.J Θ T)
    (hK : U.PrincipalKeys D x h c Θ) (h1 : D.ECR1 (U.source x h c).swap.original)
    (hp : B.Presents (U.source x h c).swap.original) : U.Principal D x h c T := by
  intro f t hm
  rw [AubertRow.sum_eq]
  refine hA _ ?_ f t hm
  intro f₀ t₀ hm₀
  obtain ⟨f', hm', hΘ⟩ := hK f₀ t₀ hm₀
  rw [hΘ, h1 f' _ hm', ECR.Spectrum.connectedValue,
    ← realize_tempered hp (U.source x h c).swap.tempered,
    (U.source x h c).swap.realize_old 0 0 (by simp) t₀.val, Swap.connected_val]

/-- Change of key for the endoscopic comparison at the aligned representative: the
full test is supported and matched at the original key, by a pair of connected tests
which are those of the swapped factors at the original keys of the factors. -/
def EndoscopicKeys (cl : Closed (n := n) D x) (s : A (B.P x).I)
    (m : U.Alignment D x h c cl s) : Prop :=
  ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
    B.S.Support (B.P (U.source x h c).swap.original) m.rep ((U.source x h c).swap.test f) ∧
    ∃ t' : (D.E (U.source x h c).swap.original m.rep).Tests,
      (D.E (U.source x h c).swap.original m.rep).Matches ((U.source x h c).swap.test f) t' ∧
      (D.choice (U.source x h c).swap.original m.rep).pos.atKey m.pos t'.1 =
        (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2).swap.connected
          ((D.choice x s).pos.atKey rfl t.1) ∧
      (D.choice (U.source x h c).swap.original m.rep).neg.atKey m.neg t'.2 =
        (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2).swap.connected
          ((D.choice x s).neg.atKey rfl t.2)

theorem endoscopic_of_aubert (cl : Closed (n := n) D x)
    (hA : ∀ s, D.EndoscopicAubert x U.J s)
    (hK : ∀ s, ∃ m : U.Alignment D x h c cl s, U.EndoscopicKeys D x h c cl s m)
    (h2 : D.ECR2 (U.source x h c).swap.original) (hp : ∀ y, B.Presents y) :
    U.Endoscopic D x h c cl := by
  intro s f hs t hm
  obtain ⟨m, hk⟩ := hK s
  rw [AubertRow.sum_eq]
  refine (hA s _ (B.S.virtualPacket _
      (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2).swap.old 0)
      (B.S.virtualPacket _
      (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2).swap.old 0) ?_ f hs t hm).trans
    (congrArg₂ (· * ·) (U.sideSum_eq _ _ t.1) (U.sideSum_eq _ _ t.2)).symm
  intro f₀ hs₀ t₀ hm₀
  obtain ⟨hs', t', hm', hpos, hneg⟩ := hk f₀ hs₀ t₀ hm₀
  rw [(U.source x h c).swap.realize_old s m.rep m.quotient f₀,
    (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2).swap.realize_old 0 0 (by simp),
    (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2).swap.realize_old 0 0 (by simp),
    ← Swap.connected_val, ← Swap.connected_val, ← hpos, ← hneg,
    realize_tempered (hp _) (U.source x h c).swap.tempered,
    connectedValue_tempered (hp _)
      (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2).swap.tempered,
    connectedValue_tempered (hp _)
      (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2).swap.tempered,
    ← h2 m.rep _ hs' t' hm']
  unfold ECR.Endoscopic.value
  refine congrArg₂ (· * ·) ?_ ?_
  · exact B.S.connectedValue_heq
      ((D.choice (U.source x h c).swap.original m.rep).pos.eq.symm.trans (congrArg B.P m.pos))
      ((eqRec_heq _ _).trans (congr_arg_heq B.packet m.pos)) (eqRec_heq _ _).symm
  · exact B.S.connectedValue_heq
      ((D.choice (U.source x h c).swap.original m.rep).neg.eq.symm.trans (congrArg B.P m.neg))
      ((eqRec_heq _ _).trans (congr_arg_heq B.packet m.neg)) (eqRec_heq _ _).symm

end AubertFamily

end Langlands.Endoscopy.Classification.PacketTable
