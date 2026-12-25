import Langlands.Endoscopy.CoTempered.MixedMember
import Langlands.Endoscopy.CoTempered.MixedStandardProof
import Langlands.Endoscopy.CoTempered.MixedReplacementProof
import Langlands.Representation.Mirabolic.MixedProducts

/-! # Selecting a marked summand over the original tempered residual -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open StandardParameter MixedStandard MixedReplacement
open scoped Classical
universe u g r i o w t v k a l s y z
namespace MixedMember

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {x : Key K} {p : B.Presentation x} {N : p.Counts} {d : (B.packet p.residual).Occ}
    (I : Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C p N d)

private theorem dimension : ∀ j, starGenerator p I.j = some j →
    (B.P x).family.dim j = c.X.D.factors.h.val * c.X.D.factors.a.val * c.X.D.factors.b.val := by
  intro j hj
  unfold starGenerator at hj
  split at hj
  · cases hj
    change B.C.dim ((B.P x).block _) = _
    rw [p.inserts, ECR.Catalog.dim, I.gl, c.T.ldim, c.T.adim]
  · contradiction

private theorem binaryMaps (Z : R.Splitting p N) (h : p.t = 1) (j : Fin p.t) (s : N.Occ) :
    let d := (B.packet p.residual).toSupport s.1
    let π := ((B.group x).model ((B.packet x).label (N.matchOcc s))).representation
    let A := (R.blockModel p h j).ind (R.blockRep p j d)
    ∃ e : π.IntertwiningMap A, ∃ r : A.IntertwiningMap π, Function.LeftInverse r e := by
  let d := (B.packet p.residual).toSupport s.1
  let E := R.blockInd p h j d
  rw [N.preserves]
  refine ⟨E.toIntertwiningMap.comp ((Z d).inc s.2),
    ((Z d).proj s.2).comp E.symm.toIntertwiningMap,?_⟩
  intro v
  change (Z d).proj s.2 (E.symm (E ((Z d).inc s.2 v))) = v
  rw [E.symm_apply_apply]
  exact (Z d).retract _ _

private theorem transport (X Y : StarMember.{g,r,i,o}) (eq : X = Y) (e : Option X.J)
    (n : ℕ) (dim : ∀ j, e = some j → X.family.dim j = n)
    {ρ : Λ} {a b : ℕ+} {G : LocalGroup.{g}} {τ : G.Irr.{g,r}}
    (ht : S.HNTTempered ρ a b τ (X.packet.label X.occ)) :
    S.HNTTempered ρ a b τ (Y.packet.label Y.occ) ∧
    ∃ e' : Option Y.J, HEq e' e ∧ (∀ j, e' = some j → Y.family.dim j = n) ∧
      (e = none → e' = none) := by
  subst Y
  exact ⟨ht, e, HEq.rfl, dim, id⟩

private theorem residualDegree (hc : C.CaseC) (dual : W → W) (hρ : dual C.ρ = C.ρ)
    (hg : dual c.X.block = c.X.block) (hd : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (eq : c.mark.hnt.m₀ = I.m + (Multiset.replicate (C.m - 2) (seg C I.b 0) +
      {seg C I.b (steps C)}))
    (small : StandardParameter.Realizes I.φ (⟨_,c.mark.ordinary.φ⟩ ::ₘ
      paired c.X.D.factors.lift (I.m.map (piece c)))) :
    p.residual.G.degree = degree c.X.dim (MixedShift.replacement c.X C dual hρ hg).blocks.residual := by
  let D := MixedShift.replacement c.X C dual hρ hg
  have hb := C.mem C.d le_rfl C.dt rfl
  have ht := C.mem C.t C.dt le_rfl C.parity
  have hk : D.φ.count (D.ρ,D.d) = D.k + 2 := by
    change C.m = C.m - 2 + 2
    have := hc.2.2.1
    omega
  obtain ⟨_,_,_,_,heq,_⟩ := mixedReplacement D c.X.dim (fun _ _ => True)
    (fun z hz => ⟨c.blocks.length_pos hz,hd z hz,trivial⟩) C.hd C.dt C.parity.symm hk ht
    (c.blocks.dim_pos hb)
  apply Nat.add_right_cancel (m := D.dropDegree c.X.dim)
  rw [heq]
  change p.residual.G.degree + 2 * (C.m - 2 + 1 + steps C) * c.X.dim C.ρ =
    (c.X.φ₀.map fun z => c.X.dim z.1 * z.2).sum
  rw [c.X.degree]
  have large := c.mark.ordinary.decomposes.degree_eq
  have sub := small.degree_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, degree_paired] at large sub
  rw [eq] at large
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.map_singleton, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton] at large
  have length (j : ℕ) : (piece c (seg C I.b j)).1 = (S.deg I.b).val * (j + 1) := rfl
  change c.X.D.factors.n = c.mark.ordinary.key.G.degree +
    2 * (((I.m.map (piece c)).map Sigma.fst).sum + ((C.m - 2) * (piece c (seg C I.b 0)).1 +
      (piece c (seg C I.b (steps C))).1)) at large
  rw [large, sub, ← I.size, length, length]
  ring

end MixedMember
open MixedMember

set_option maxHeartbeats 1500000 in
theorem mixedMember : MixedMemberStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} := by
  intro V _ _ K B J Λ S R W _ ok c C hc x p N d I dual hρ hg hd
  obtain ⟨htail,eq,ht,small,shape⟩ := mixedStandard c C hc I.b (B.group p.residual) _
    I.m I.τ I.pack I.φ I.ρ I.Δ I.coord
  refine ⟨residualDegree I hc dual hρ hg hd eq small, shape, ?_⟩
  obtain ⟨ht', e, he, de, hn⟩ := transport _ _ c.T.residual c.X.D.eτ _ c.X.D.dim_eτ ht
  let d' := (B.packet p.residual).toSupport d
  obtain ⟨s, emb⟩ := (I.existence.tadic d' I.m _ I.τ I.pack.smaller _ _ ht'.1).2 ht'
  have hs := I.existence.ag _ _ _ _ (I.pack.smaller.1.hnt _ _ _) ht'.1 emb
  let y : N.Occ := ⟨d,s⟩
  change S.IsStandardModule (N.label _ y.2) _ ((B.packet c.T.τ).label c.T.residualOcc) at hs
  rw [← N.preserves y] at hs
  obtain ⟨L, sorted, head⟩ := hs.2.2
  have hb : IsSmooth (R.blockRep p I.j d') :=
    MixedProductTensor.isSmooth_external
      ((R.blockGroup p I.j).model (R.linear.rep (p.gl I.j))).property
      ((B.group p.residual).model d'.val).property
  have hL : IsSmooth (S.inducing L.seg ((B.packet c.T.τ).label c.T.residualOcc)) :=
    MixedProductTensor.isSmooth_external (FiniteTensor.isSmooth_external
      (fun j => ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).representation)
      (fun j => ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).property))
      ((B.group c.T.τ).model ((B.packet c.T.τ).label c.T.residualOcc)).property
  obtain ⟨ι, κ, hκι⟩ := binaryMaps I.realizes.1.some I.one I.j y
  let D : StarData.{u,g,r,i,o} := {
    factors := I.factors
    ambient := StarMember.ofKey B x (N.matchOcc y)
    inducing := StarMember.ofKey B p.residual d
    residual := StarMember.ofKey B c.T.τ c.T.residualOcc
    tempered := ht'.1
    nτ := c.X.D.nτ
    φτ := c.X.D.φτ
    su := starGenerator p I.j
    eτ := e
    dim_su := dimension I
    dim_eτ := de
    I := PairedExtension.ind (R.blockModel p I.one I.j) (R.blockRep p I.j d') hb
    std := PairedExtension.ind L.model (S.inducing L.seg ((B.packet c.T.τ).label c.T.residualOcc)) hL
    incl := ι
    injective := hκι.injective
    retract := ⟨κ,hκι⟩
    head := head }
  have good : B.C.goodType (B.P x).group (p.gl I.j) ↔
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) := by rw [I.gl, I.types]
  let T : StarKeyData D B p := {
    one := I.one, j := I.j, τ := c.T.τ, same := I.same, temp := c.T.temp
    ambientOcc := N.matchOcc y, inducingOcc := d, residualOcc := c.T.residualOcc
    ambient := rfl, inducing := rfl, residual := rfl, su := HEq.rfl
    base := c.T.base, extension := c.T.extension
    field := ⟨I.field.move, I.field.agrees⟩, field₀ := ⟨I.field₀.move, I.field₀.agrees⟩
    fieldτ := ⟨c.T.fieldτ.move, c.T.fieldτ.agrees⟩
    degree₀ := rfl, degreeτ := c.T.degreeτ
    ldim := by rw [I.gl]; exact c.T.ldim
    adim := by rw [I.gl]; exact c.T.adim
    gl := I.trace, inducingParam := I.inducingParam, residualParam := c.T.residualParam
    oddGood := by
      intro hodd hgood
      obtain ⟨j,hj,htr⟩ := c.T.oddGood hodd (good.mp hgood)
      exact ⟨j,he.trans hj,htr⟩
    oddOther := fun hodd hbad => hn (c.T.oddOther hodd (mt good.mpr hbad)) }
  let U : HNTRealization D S c.mark.ρ :=
    ⟨I.m, c.mark.hnt.K₀, I.τ, I.pack.smaller, ht', L, sorted, Representation.Equiv.refl _⟩
  let A := c.mark.ordinary
  let O : StarOrdinary T U :=
    ⟨A.key, I.same₀, A.temp, A.occ, A.group, (heq_of_eq htail.symm).trans A.label,
      ⟨A.coord.move,A.coord.agrees⟩, A.φ, A.parameter, A.weil, A.simple, A.continuous, A.marked,
      A.segment, fun s hs => A.formula s (by rw [eq]; exact Multiset.mem_add.mpr (.inl hs)), small⟩
  have models : StarInductionModels T R c.T.residualOcc S
      (I.m.hnt c.mark.ρ I.factors.a I.factors.b) := by
    refine ⟨⟨hb, HEq.rfl⟩, ⟨L, sorted, hL, HEq.rfl⟩, ?_⟩
    intro ρ m₀ K₀ τ₀ em h₀ ht₀
    let L' : S.Induced (B.group x) (B.group c.T.τ) (m₀.hnt ρ I.factors.a I.factors.b) :=
      ⟨L.t, L.seg, L.enum.trans em, L.model, L.standard⟩
    exact ⟨⟨m₀,K₀,τ₀,h₀,ht₀,L',sorted,Representation.Equiv.refl _⟩,rfl,rfl,HEq.rfl⟩
  let mark : StarMarked R S T N y := ⟨I.realizes,rfl,rfl,c.mark.ρ,U,O,models⟩
  let P : D.I.act.IntertwiningMap D.I.act := (R.blockOp p I.one I.j p.flipAll d').selfMap
  refine ⟨s,D,T,mark,P,rfl,rfl,c.T.residual.symm,he,rfl,rfl,rfl,HEq.rfl,HEq.rfl,?_⟩
  intro M hM
  exact ⟨rfl,rfl,hb,HEq.rfl,heq_of_eq hM⟩

end Langlands.Endoscopy.CoTempered
