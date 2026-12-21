import Langlands.Endoscopy.CoTempered.StarSelect
import Langlands.Representation.Mirabolic.MixedProducts

/-! # The marked summand and its paired binary operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u g r i o t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

private theorem selectedDim (A : StarInducing.{u,g,r,i,o,t,v,k} p) :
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
private theorem selectedMaps (R : J.Operators) (h : p.t = 1) (j : Fin p.t) {N : p.Counts}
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
theorem starSelect : StarSelectStatement.{u,g,r,i,o,t,v,k,a,l} := by
  intro existence V _ _ K B J R x p N realization Λ S d A Q inputs
  obtain ⟨s, ⟨H, τ, ht, hs⟩, f, g, hg⟩ :=
    (existence R p A.one N realization.1.some S Q.ρ A.F.a A.F.b inputs d Q.m₀
      (B.group Q.key) ((B.packet Q.key).label Q.occ) Q.standard).1
  obtain ⟨z, c, heq, ⟨C⟩⟩ := Q.tempered H τ ht
  obtain ⟨hH, hτ⟩ := Sigma.mk.inj heq
  subst H
  obtain rfl := eq_of_heq hτ
  let y : N.Occ := ⟨d,s⟩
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
  obtain ⟨ι, κ, hκι⟩ := selectedMaps R A.one A.j y f g hg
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
    dim_su := selectedDim A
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
  let P : D.I.act.IntertwiningMap D.I.act := (R.blockOp p A.one A.j p.flipAll d').selfMap
  refine ⟨s, D, T, mark, P, rfl, rfl, HEq.rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, ?_⟩
  intro M hM
  exact ⟨rfl,rfl,hb,HEq.rfl,heq_of_eq hM⟩

end Langlands.Endoscopy.CoTempered
