import Langlands.Endoscopy.CoTempered.MixedPlaneCoordinate
import Langlands.Endoscopy.CoTempered.MixedPlaneStep
import Langlands.Endoscopy.CoTempered.MixedTableScope

/-! # Family support at the split inner plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet Parameter MixedReplacement MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul
set_option maxHeartbeats 3500000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {W : Type w} [DecidableEq W] {Λ : Type l}
section
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (A : MixedPlane R P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual D.base A.d)
    (T : MixedPairing.Comparison J P.y P.x)

/-- Compatibility with the same duality on both ranks, the catalog on the
swapped GL block and the standard character on the plane. -/
structure TableModel where
  quotient : I.F.quotient = A.F.quotient
  residual : ∀ v, I.run.U ⟨(B.P P.p.residual).group,v⟩ = ⟨(B.P P.q.residual).group,A.J.residual v⟩
  ambient : ∀ v, I.run.U ⟨(B.P P.x).group,v⟩ = ⟨(B.P P.y).group,A.J.ambient v⟩
  duality : ∀ v, HEq (T.dual v) (I.swap.dual.dual _ v)
  amb : JacquetAmbient c I.T I.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  label : ∀ b, (B.P D.z).block b = names.block (c.X.block,c.X.D.factors.b,1) →
    I.T.L.label D.z b = (c.X.block,c.X.D.b)
  reads : MixedTableScope.Reads (T := I.T) I.base.scope
  standard : ∀ E : MixedTable.Fiber I.T.L D.z, MixedTableScope.Agrees (T := I.T) E A.V I.L
  support : ∀ (τ : TableOcc B) z, I.L (atom τ.code) z ≠ 0 → I.base.scope.mem τ
  enlarged : ∀ E : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (I.T.system.cotValue (amb.dual c.y.2)),
    E.ρ = C.ρ → E.d = C.d → E.t = C.t → E.m = C.m → E.CaseC →
    Nonempty (MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      I.T.spectrum E (amb.dual c.y.2) I.L)

variable {D A I T}

/-- At the selected summand the plane action produces an occurrence. Its
standard module contains its own head, so support puts this occurrence in
the derivative family where the table reads the entire fiber. -/
theorem TableModel.marked (M : TableModel D A I T) (range : StandardRange B)
    (pres : ∀ x, B.Presents x) (hd : B.C.dim (P.q.gl j) = 1)
    (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (sel : MixedSelect.FamilySelected I) (s : N.Summand ((B.packet P.p.residual).label sel.occ))
    (real : R.Realizes P.p N) (facts : StarMixedFacts R P.x) :
    Nonempty (FamilyMarked A I T) ∧ ∀ v, I.run.U.symm ⟨(B.P P.y).group,v⟩ =
      ⟨(B.P P.x).group,T.dual v⟩ := by
  let i : N.Occ := ⟨sel.occ,s⟩
  have inv₀ (v) : I.P.dual (A.J.residual v) = v := by
    have eq := I.inverse (A.J.residual v)
    rw [← M.residual, Equiv.symm_apply_apply] at eq
    exact (eq_of_heq (Sigma.mk.inj eq).2).symm
  have pull (v) : I.run.U.symm ⟨(B.P P.y).group,A.J.ambient v⟩ = ⟨(B.P P.x).group,v⟩ := by
    rw [← M.ambient, Equiv.symm_apply_apply]
  have read (v) : I.run.U.symm ⟨(B.P P.y).group,v⟩ = ⟨(B.P P.x).group,T.dual v⟩ := by
    have eq := pull ((B.packet P.x).label (N.matchOcc i))
    rw [I.source] at eq ⊢
    exact Sigma.ext (Sigma.mk.inj eq).1 (M.duality v).symm
  have inv (v) : T.dual (A.J.ambient v) = v :=
    eq_of_heq (Sigma.mk.inj ((read _).symm.trans (pull v))).2
  have head : A.J.residual ((B.packet P.p.residual).label i.1) = A.F.quotient sel.j := by
    rw [← M.quotient]
    exact I.P.dual.injective ((inv₀ _).trans sel.label)
  obtain ⟨_,π,_⟩ := (A.action real facts).2.2.2 i sel.j head
  obtain ⟨E⟩ := D.coordinate A T range pres hd good I.T.L M.label
  have empty : natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base = 0 := by
    rw [← sel.param]
    apply Multiset.card_eq_zero.mp
    change Multiset.card (Finset.univ.val.map (I.T.L.label D.base)) = 0
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, (B.no_block D.empty).2]
  refine ⟨⟨⟨E.length,empty,inv₀,M.quotient,inv,M.amb,M.inputs,E.ext,E.coord,E.label,
    E.erase,?_,M.enlarged⟩⟩,read⟩
  rw [empty, zero_add, ← E.param π]
  have nz := M.reads.factors E.ext A.V I.L (M.standard E.ext) π (A.V.quotient π)
    (by rw [A.V.once]; exact one_ne_zero)
  exact M.reads.covers E.ext A.V I.L (M.standard E.ext) π (M.support _ _ nz) M.support

end

variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {names : MixedKeys.Names c} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)} {N : P.p.Counts}
    {H : P.q.Counts} {j : Fin P.q.t} {D : InnerKeys P.q j}
    {A : MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks}
    {I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual D.base A.d}
    {b : Λ} {U : c.blocks.WeilFamily} {T : MixedPairing.Comparison (L.transfer K) P.y P.x}

/-- At a lower packet, the packet hypothesis supplies the facts used by
the plane action. The second product and the split factors are independent
of the calculation identifying the plane coordinate. -/
theorem TableModel.crossing (M : TableModel D A I T)
    (B : Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)
    (Y : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)
    (packet : L.PacketInput c.key.G) (hd : (L.table K).C.dim (P.q.gl j) = 1)
    (good : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j))
    (second : MixedProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂}
      Y.sel Y.M Y.data.X (N.matchOcc ⟨Y.sel.occ,Y.data.j⟩))
    (factors : MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
      (p := P.p) (hρ := hρ) (hg := hg) Y.data.E T) :
    Nonempty (Crossing.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul} Y) := by
  have facts : StarMixedFacts (L.ops K) P.x := by
    intro y hy
    cases y with
    | mk G eq ψ =>
      subst K
      have rel := packet.2 G (hy.trans_lt P.smaller) ψ
      exact ⟨rel.1.1,localIndependence.2 _ _,rel.1.2.2,rel.2⟩
  obtain ⟨⟨marked⟩,read⟩ := M.marked B.range (L.presents K) hd good Y.sel Y.data.j B.realizes facts
  exact ⟨⟨second,T,marked,read,factors⟩⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
