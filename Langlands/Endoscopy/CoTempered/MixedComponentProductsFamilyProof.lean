import Langlands.Endoscopy.CoTempered.MixedComponentProductsFamily

/-! # From ordinary negative embeddings to the two marked endpoint relations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.NegativePacking JacquetInsertion MixedStandard MixedMarked
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open SmoothRep
open scoped Classical
universe u g r i o w t v k a l h s y₁ z₁ f q j z₂

private theorem markProduct {U : Type w} {N J : ℕ → Module.End ℕ (U →₀ ℕ)}
    {X Y : StarMember.{g,r,i,o}} {I : SmoothRep.{0,g,s} ℂ X.group.X}
    {x y b c : U} {d m n : ℕ} (Z : JacquetProduct.{g,r,i,o,f,q,w,s} N x y d m n X Y I)
    (e : X.rep.representation.IntertwiningMap I.representation) (he : Function.Injective e)
    (A : Equiv.Perm U) (comm : ∀ j, d ≤ j → ECR.AubertDerivative A (N j) (J j))
    (hx : A.symm b = x) (hy : A.symm c = y) : Embeds.{f,w,q} J d m n b c := by
  let _ := Z.prime
  let _ := Z.ng
  refine ⟨Z.p,Z.prime,Z.F,Z.P,Z.ρ,Z.x,Z.G,Z.ng,Z.line,Z.bound,N,Z.off,Z.n,Z.D,
    Z.π,Z.start,Z.last,A,Z.offset,Z.fits,Z.finite,Z.reads,?_,fun j hj _ _ => comm j hj,?_,?_⟩
  · exact ⟨ofHom (Z.full.toIntertwiningMap.comp ((pullbackMap Z.large e).comp Z.first.toIntertwiningMap)),
      Z.full.injective.comp (he.comp Z.first.injective)⟩
  · rw [Z.source, ← hx, Equiv.apply_symm_apply]
  · rw [Z.target, ← hy, Equiv.apply_symm_apply]

set_option maxHeartbeats 1800000 in
theorem mixedComponentProductsFamily : MixedComponentProductsFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,f,q,j,z₂} := by
  intro standard insertion V group topology K B J Λ S R W dec ok c C hc dual hρ hg x y z d p N I
    A M X T b H factors residual line kept labels first amb tgt inverse second
  have comm := fun e (he : C.d ≤ e) => I.run.commute e (C.hd.trans he)
  constructor
  · obtain ⟨Z⟩ := first
    have source : I.run.U.symm (TableOcc.code I.swap.occ) = c.inducingClass := by
      unfold StarPacketCase.inducingClass
      rw [← c.mark.inducing]
      exact JacquetHead.preimage I.source I.swap.assigned c.T.inducingOcc
    have target : I.run.U.symm ⟨(B.P y).group,I.F.quotient A.j⟩ =
        ⟨(B.P p.residual).group,(B.packet p.residual).label A.occ⟩ := by
      rw [I.inverse, A.label]
    obtain ⟨e,ne⟩ := M.pack.embeds
    let _ : c.X.D.inducing.rep.representation.IsIrreducible :=
      (c.X.D.inducing.packet.label c.X.D.inducing.occ).val.exists_eq.choose_spec.choose
    exact markProduct Z e ((Representation.IsIrreducible.injective_or_eq_zero e).resolve_right ne)
      I.run.U comm source target
  · intro short
    obtain ⟨P,⟨Z⟩⟩ := second short
    have source : I.run.U.symm (TableOcc.code (amb.dual c.y.2)) = c.ambientClass := by
      have he : I.run.U.symm (TableOcc.code (amb.dual c.y.2)) =
          ⟨(B.P c.key).group,(B.packet c.key).label (c.N.matchOcc ⟨c.y.1,c.y.2⟩)⟩ :=
        JacquetHead.preimage I.source amb.assigned _
      rw [he,c.N.preserves]
      rfl
    have below : Below M.b C.d M.m := by
      have stop : count C (steps C+1) = 0 := by simp [count]
      obtain ⟨decr,e,he⟩ := M.pack.exchange.embedding stop M.pack.maximal M.pack.embeds
      have hr := M.pack.stop.reduced stop decr e he
      have ht := smallStarts M.pack.comp.opposite M.pack.comp.ordered M.pack.comp.embeds M.pack.comp.head hr
      intro j hj
      rw [← M.pack.tail] at hj
      exact ht j (Multiset.mem_coe.mp hj)
    have bound := below_hnt_of_short below c.X.D.factors.a c.X.D.factors.b
      (short.imp_left fun ne he => ne (labels he))
    have parts := (standard c C hc M.b _ _ _ _ M.pack M.φ M.ρ M.Δ M.coord).2.1
    have eq : c.mark.hnt.m₀ = M.m + JacquetSegments.removed M.b C.d (C.m-1) (steps C) := by
      rw [JacquetSegments.removed,Nat.sub_sub]
      exact parts
    have large := c.mark.hnt.isStandardModule
    rw [JacquetSegments.hnt eq] at large
    have small := H.hnt.isStandardModule
    rw [kept,line,factors,residual] at small
    obtain ⟨e,he⟩ := insertion _ _ _ _ _ _ _ _ bound large small P
    exact markProduct Z e he I.run.U comm source inverse

end Langlands.Endoscopy.CoTempered
