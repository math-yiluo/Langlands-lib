import Langlands.Endoscopy.CoTempered.JacquetSelect
import Langlands.Representation.Mirabolic.MixedProducts

/-! # The marked summand at a prescribed tempered member -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u g r i o t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

private theorem jacquetSelectedDim (A : StarInducing.{u,g,r,i,o,t,v,k} p) :
    ∀ j, starGenerator p A.j = some j →
      (B.P x).family.dim j = A.F.h.val * A.F.a.val * A.F.b.val := by
  intro j hj
  unfold starGenerator at hj
  split at hj
  · cases hj
    change B.C.dim ((B.P x).block _) = _
    rw [p.inserts, ECR.Catalog.dim, A.ldim, A.adim]
  · contradiction

set_option maxHeartbeats 800000 in
private theorem jacquetSelectedMaps (R : J.Operators) (h : p.t = 1) (j : Fin p.t) {N : p.Counts}
    (y : N.Occ)
    (f : ((B.group x).model (N.label _ y.2)).representation.IntertwiningMap
      (R.ind p ((B.packet p.residual).toSupport y.1)))
    (g : (R.ind p ((B.packet p.residual).toSupport y.1)).IntertwiningMap
      ((B.group x).model (N.label _ y.2)).representation) (hg : Function.LeftInverse g f) :
    let π := ((B.group x).model ((B.packet x).label (N.matchOcc y))).representation
    let I := (R.blockModel p h j).ind (R.blockRep p j ((B.packet p.residual).toSupport y.1))
    ∃ ι : π.IntertwiningMap I, ∃ κ : I.IntertwiningMap π, Function.LeftInverse κ ι := by
  rw [N.preserves]
  let E := R.blockInd p h j ((B.packet p.residual).toSupport y.1)
  refine ⟨E.toIntertwiningMap.comp f, g.comp E.symm.toIntertwiningMap, ?_⟩
  intro v
  change g (E.symm (E (f v))) = v
  rw [E.symm_apply_apply, hg v]

set_option maxHeartbeats 1200000 in
theorem jacquetSelect : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l} := by
  intro V _ _ K B J R x p N realization Λ S d A Q inputs X ρ H hρ ha hb htail z c C hres hgen
  have ht : S.HNTTempered Q.ρ A.F.a A.F.b ((B.packet Q.key).label Q.occ)
      ((B.packet z).label c) := by
    let allowed (t : Σ L : LocalGroup.{g}, L.Irr.{g,r}) (m : StarMember.{g,r,i,o}) :=
      S.HNTTempered ρ X.factors.a X.factors.b t.2 (m.packet.label m.occ)
    rw [hρ, ha, hb]
    change allowed ⟨B.group Q.key, (B.packet Q.key).label Q.occ⟩ (StarMember.ofKey B z c)
    rw [htail, ← hres]
    exact H.tempered
  obtain ⟨unique, exists_emb⟩ := inputs.tadic ((B.packet p.residual).toSupport d)
    Q.m₀ (B.group Q.key) ((B.packet Q.key).label Q.occ) Q.standard (B.group z)
    ((B.packet z).label c) ht.1
  obtain ⟨s, emb⟩ := exists_emb ht
  have hs := inputs.ag _ _ _ _ (Q.standard.1.hnt Q.ρ A.F.a A.F.b) ht.1 emb
  let y : N.Occ := ⟨d,s⟩
  change S.IsStandardModule (N.label ((B.packet p.residual).label y.1) y.2) _ _ at hs
  rw [← N.preserves y] at hs
  obtain ⟨L, sorted, head⟩ := hs.2.2
  let d' := (B.packet p.residual).toSupport d
  have hb : IsSmooth (R.blockRep p A.j d') :=
    MixedProductTensor.isSmooth_external
      ((R.blockGroup p A.j).model (R.linear.rep (p.gl A.j))).property
      ((B.group p.residual).model d'.val).property
  have hL : IsSmooth (S.inducing L.seg ((B.packet z).label c)) :=
    MixedProductTensor.isSmooth_external (FiniteTensor.isSmooth_external
      (fun j => ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).representation)
      (fun j => ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).property))
      ((B.group z).model ((B.packet z).label c)).property
  let split := realization.1.some d'
  obtain ⟨ι, κ, hκι⟩ := jacquetSelectedMaps R A.one A.j y (split.inc s) (split.proj s)
    (split.retract s)
  let D : StarData.{u,g,r,i,o} := {
    factors := A.F
    ambient := StarMember.ofKey B x (N.matchOcc y)
    inducing := StarMember.ofKey B p.residual d
    residual := StarMember.ofKey B z c
    tempered := ht.1
    nτ := z.G.degree
    φτ := C.φ
    su := starGenerator p A.j
    eτ := C.gen
    dim_su := jacquetSelectedDim A
    dim_eτ := C.dim
    I := PairedExtension.ind (R.blockModel p A.one A.j) (R.blockRep p A.j d') hb
    std := PairedExtension.ind L.model (S.inducing L.seg ((B.packet z).label c)) hL
    incl := ι
    injective := hκι.injective
    retract := ⟨κ,hκι⟩
    head := head }
  let T : StarKeyData D B p := {
    one := A.one, j := A.j, τ := z, same := C.same, temp := C.temp
    ambientOcc := N.matchOcc y, inducingOcc := d, residualOcc := c
    ambient := rfl, inducing := rfl, residual := rfl, su := HEq.rfl
    base := A.base, extension := A.extension
    field := A.field, field₀ := A.field₀, fieldτ := C.field
    degree₀ := A.degree₀, degreeτ := rfl, ldim := A.ldim, adim := A.adim
    gl := A.gl, inducingParam := A.inducingParam, residualParam := C.parameter
    oddGood := by
      intro hodd hgood
      obtain ⟨j,hj,htr⟩ := C.oddGood hodd hgood
      exact ⟨j,heq_of_eq hj,htr⟩
    oddOther := C.oddOther }
  let U : HNTRealization D S Q.ρ :=
    ⟨Q.m₀, B.group Q.key, (B.packet Q.key).label Q.occ, Q.standard, ht, L, sorted,
      Representation.Equiv.refl _⟩
  let O : StarOrdinary T U :=
    ⟨Q.key, Q.same, Q.temp, Q.occ, rfl, HEq.rfl, Q.coord, Q.φ, Q.parameter, Q.weil,
      Q.simple, Q.continuous, Q.marked, Q.segment, Q.formula, Q.decomposes⟩
  have models : StarInductionModels T R c S (Q.m₀.hnt Q.ρ A.F.a A.F.b) := by
    refine ⟨⟨hb, HEq.rfl⟩, ⟨L, sorted, hL, HEq.rfl⟩, ?_⟩
    intro ρ m₀ K₀ τ₀ em h₀ ht'
    let L' : S.Induced (B.group x) (B.group z) (m₀.hnt ρ A.F.a A.F.b) :=
      ⟨L.t, L.seg, L.enum.trans em, L.model, L.standard⟩
    exact ⟨⟨m₀,K₀,τ₀,h₀,ht',L',sorted,Representation.Equiv.refl _⟩,rfl,rfl,HEq.rfl⟩
  let mark : StarMarked R S T N y := ⟨realization,rfl,rfl,Q.ρ,U,O,models⟩
  refine ⟨s, D, T, mark, rfl, hres.symm, hgen.symm, rfl, HEq.rfl, rfl, HEq.rfl,
    rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_⟩
  intro s'
  exact ⟨fun e => unique s' s e emb, fun he => he.symm ▸ emb⟩

end Langlands.Endoscopy.CoTempered
