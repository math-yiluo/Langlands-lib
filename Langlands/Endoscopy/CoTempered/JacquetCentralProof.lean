import Langlands.Endoscopy.CoTempered.JacquetCentral

/-! # Character extension and central constituents at odd length -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open scoped Classical
universe u g r i o w t v k a l

namespace JacquetCentral

private theorem extend {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (F₀ : GoodFamily ι) (G : GoodFamily ν) (f : ι ⊕ κ ≃ ν)
    (compat : ∀ i i', G.iso.r (f (.inl i)) (f (.inl i')) → F₀.iso.r i i')
    (fresh : ∀ i j, ¬G.iso.r (f (.inl i)) (f (.inr j)))
    (even : Even (Fintype.card κ)) (χ : AddChar F₀.Full ℂ) (b : ZMod 2) :
    ∃ ψ : AddChar G.Full ℂ, (∀ i, ψ (G.gen (f (.inl i))) = χ (F₀.gen i)) ∧
      ∀ j, ψ (G.gen (f (.inr j))) = parityCharacter b := by
  let F : GoodFamily (ι ⊕ κ) :=
    { dim := G.dim ∘ f
      pos := fun j => G.pos (f j)
      iso := Setoid.comap f G.iso
      dim_eq := fun h => G.dim_eq h }
  have sum : ∑ _j : κ, b = 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ZMod.natCast_eq_zero_iff_even.mpr even, zero_mul]
  obtain ⟨ψ,h₀,h₁⟩ := GoodFamily.exists_extension F₀ F compat fresh χ (fun _ => b)
    (fun _ _ _ => rfl) sum
  let L := F.centralRelations.mkQ.comp (LinearMap.funLeft (ZMod 2) (ZMod 2) f)
  have he (j : ι ⊕ κ) : L (e (f j)) = F.gen j := by
    change F.centralRelations.mkQ (fun k => e (f j) (f k)) = F.centralRelations.mkQ (e j)
    apply congrArg F.centralRelations.mkQ
    funext k
    by_cases h : k = j <;> simp [e, f.injective.eq_iff, h]
  have hi (i j) (h : G.iso.r i j) : L (e i) = L (e j) := by
    obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    rw [he, he]
    exact F.gen_eq h
  have hz : L (z ν) = 0 := F.central_zero
  let M := G.centralRelations.liftQ L (G.descends L hi hz)
  refine ⟨ψ.compAddMonoidHom M.toAddMonoidHom, ?_, ?_⟩
  · intro i
    change ψ (L (e (f (.inl i)))) = _
    rw [he, h₀]
  · intro j
    change ψ (L (e (f (.inr j)))) = _
    rw [he, h₁]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    (Z : JacquetCentral c)

private theorem occurrence (empty : ∀ n, (c.X.block,n) ∉ c.X.φ₀) (b : ZMod 2) :
    ∃ s : Z.N.Summand ((B.packet Z.p.residual).label Z.d),
      B.sign c.T.τ (Z.N.matchOcc ⟨Z.d,s⟩) (e Z.place) = parityCharacter b := by
  have only (j : Fin Z.p.t) : j = Z.j := by
    have h := Z.one
    apply Fin.ext
    omega
  obtain ⟨ψ, old, new⟩ := extend (B.P Z.p.residual).family (B.P c.T.τ).family Z.p.places
    (by
      intro i j h
      exact (Z.p.keeps i).symm.trans (h.trans (Z.p.keeps j)))
    (by
      rintro i ⟨j,k⟩ h
      have e := (Z.p.keeps i).symm.trans (h.trans (Z.p.inserts j k))
      rw [only j.val] at e
      obtain ⟨n,hn⟩ := Z.support i e
      exact empty n hn)
    (by rw [Fintype.card_prod, Fintype.card_bool]; exact Even.mul_left even_two _)
    ((B.packet Z.p.residual).pairing Z.d) b
  obtain ⟨y,hy⟩ := Z.full.2 ψ
  obtain ⟨⟨d,s⟩,rfl⟩ := Z.N.matchOcc.surjective y
  have hd : d = Z.d := by
    apply Z.old
    apply GoodFamily.addChar_ext
    intro j
    have r := Z.realizes.2 ⟨d,s⟩ (e j)
    rw [BlockProjection.pad_e, PacketTable.sign, hy] at r
    exact r.symm.trans (old j)
  subst d
  refine ⟨s, ?_⟩
  rw [PacketTable.sign, hy]
  exact new _

set_option maxHeartbeats 800000 in
private theorem central (odd : ¬Even c.X.D.b)
    (s : Z.N.Summand ((B.packet Z.p.residual).label Z.d)) :
    S.HNTTempered c.mark.ρ c.X.D.factors.a c.X.D.factors.b c.mark.hnt.τ₀ (Z.N.label _ s) := by
  have temp := Z.tempered.1 _ (show (B.packet c.T.τ).label (Z.N.matchOcc ⟨Z.d,s⟩) ∈
    (B.packet c.T.τ).Support from ⟨_,rfl⟩)
  rw [Z.N.preserves] at temp
  obtain ⟨L,⟨e⟩⟩ := Z.model
  let split := Z.realizes.1.some ((B.packet Z.p.residual).toSupport Z.d)
  refine ⟨temp, fun h => (odd h).elim, fun _ =>
    ⟨L,e.toIntertwiningMap.comp (split.inc s),?_⟩⟩
  intro x y h
  exact Function.LeftInverse.injective (show Function.LeftInverse (split.proj s) (split.inc s)
    from split.retract s) (e.injective h)

private theorem inducing (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) :
    S.IsStandardModule ((B.packet c.pres.residual).label c.y.1) c.mark.hnt.m₀ c.mark.hnt.τ₀ := by
  have h := c.T.inducing
  rw [c.mark.inducing] at h
  exact (congrArg (fun P : StarMember.{g,r,i,o} =>
    S.IsStandardModule (P.packet.label P.occ) c.mark.hnt.m₀ c.mark.hnt.τ₀) h).mp
      c.mark.hnt.standard₀

private theorem realizesSign (odd : ¬Even c.X.D.b) (empty : ∀ n, (c.X.block,n) ∉ c.X.φ₀)
    (I : ExistenceInputs c.N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b) (b : ZMod 2) :
    Z.RealizesSign (parityCharacter b) := by
  obtain ⟨s,hs⟩ := Z.occurrence empty b
  have h := Z.central odd s
  have std := inducing c
  obtain ⟨r,hr⟩ := (I.tadic ((B.packet c.pres.residual).toSupport c.y.1)
    _ _ _ std _ _ h.1).2 h
  exact ⟨s,r,hs,h,I.ag _ _ _ _ (std.1.hnt _ _ _) h.1 hr⟩

end JacquetCentral

theorem jacquetCentral : JacquetCentralStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ K B J Λ S R W ok c Z odd empty I unique
  have hp : Z.RealizesSign 1 := by simpa [parityCharacter] using Z.realizesSign odd empty I 0
  have hn : Z.RealizesSign (-1) := by simpa [parityCharacter] using Z.realizesSign odd empty I 1
  refine ⟨hp,hn,?_⟩
  obtain ⟨s,r,hs,ht,hm⟩ := hp
  obtain ⟨s',r',hs',ht',hm'⟩ := hn
  refine ⟨r,r',?_,⟨_,_,ht,hm⟩,⟨_,_,ht',hm'⟩⟩
  rintro rfl
  have eq : Z.N.matchOcc ⟨Z.d,s⟩ = Z.N.matchOcc ⟨Z.d,s'⟩ := by
    apply Z.tempered.2.1.1
    apply Subtype.ext
    exact (Z.N.preserves ⟨Z.d,s⟩).trans
      ((unique _ _ _ _ hm hm').trans (Z.N.preserves ⟨Z.d,s'⟩).symm)
  rw [eq, hs'] at hs
  norm_num at hs

end Langlands.Endoscopy.CoTempered
