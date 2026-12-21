import Langlands.Endoscopy.CoTempered.GoodPartStar
import Langlands.Endoscopy.CoTempered.GoodPartValuesProof
import Langlands.Representation.Mirabolic.MixedProducts

/-! # The smaller scalar test from the splitting and the Langlands quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y z : Key K} {q : B.Presentation y}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators} {M : q.Counts}

private theorem binary_smooth (R : J.Operators) (j : Fin q.t) (c : q.Class) :
    IsSmooth (R.blockRep q j c) :=
  MixedProductTensor.isSmooth_external
    ((R.blockGroup q j).model (R.linear.rep (q.gl j))).property
    ((B.group q.residual).model c.val).property

private theorem standard_smooth {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    {n : ℕ} (seg : Fin n → HalfSegment Λ) {H : LocalGroup.{g}} (τ : H.Irr.{g,r}) :
    IsSmooth (S.inducing seg τ) :=
  MixedProductTensor.isSmooth_external (FiniteTensor.isSmooth_external
    (fun j => ((S.linear (S.size (seg j))).model (S.delta (seg j))).representation)
    (fun j => ((S.linear (S.size (seg j))).model (S.delta (seg j))).property)) (H.model τ).property

private theorem binary_maps (Z : R.Splitting q M) (h : q.t = 1) (j : Fin q.t) (s : M.Occ) :
    let c := (B.packet q.residual).toSupport s.1
    let π := ((B.group y).model ((B.packet y).label (M.matchOcc s))).representation
    let I := (R.blockModel q h j).ind (R.blockRep q j c)
    ∃ e : π.IntertwiningMap I, ∃ r : I.IntertwiningMap π, Function.LeftInverse r e := by
  let c := (B.packet q.residual).toSupport s.1
  let E := R.blockInd q h j c
  rw [M.preserves]
  refine ⟨E.toIntertwiningMap.comp ((Z c).inc s.2),
    ((Z c).proj s.2).comp E.symm.toIntertwiningMap,?_⟩
  intro v
  change (Z c).proj s.2 (E.symm (E ((Z c).inc s.2 v))) = v
  rw [E.symm_apply_apply]
  exact (Z c).retract _ _

private theorem dim_gl (j : Fin q.t) {m n : ℕ} (hm : B.C.lDim (q.gl j) = m)
    (hn : B.C.arthurDim (q.gl j) = n) :
    ∀ i, starGenerator q j = some i → (B.P y).family.dim i = m * n := by
  intro i hi
  unfold starGenerator at hi
  split at hi
  · cases hi
    change B.C.dim ((B.P y).block _) = _
    rw [q.inserts,ECR.Catalog.dim,hm,hn]
  · contradiction

set_option maxHeartbeats 1000000 in
theorem goodPartStar : GoodPartStarStatement.{u,g,r,i,o,t,v,k,a,l} := by
  intro V _ _ K B x y p q D T cat h z hsame htemp C φ J R M Z s c ha hr Λ S m hs
  rw [← M.preserves s] at hs
  let L := hs.2.2.choose
  have hl := hs.2.2.choose_spec
  let c₀ := (B.packet q.residual).toSupport s.1
  let hI := binary_smooth (q := q) R C.j c₀
  let hL := standard_smooth S L.seg (H := B.group z) ((B.packet z).label c)
  have maps := binary_maps Z h.one' C.j s
  let X : StarData.{u,g,r,i,o} := {
    factors := C.factors φ
    ambient := StarMember.ofKey B y (M.matchOcc s)
    inducing := StarMember.ofKey B q.residual s.1
    residual := StarMember.ofKey B z c
    tempered := hs.2.1
    nτ := z.G.degree
    φτ := C.φτ
    su := starGenerator q C.j
    eτ := C.eτ
    dim_su := dim_gl (q := q) C.j C.ldim C.adim
    dim_eτ := C.dim_eτ
    I := PairedExtension.ind (R.blockModel q h.one' C.j) (R.blockRep q C.j c₀) hI
    std := PairedExtension.ind L.model (S.inducing L.seg ((B.packet z).label c)) hL
    incl := maps.choose
    injective := Function.LeftInverse.injective maps.choose_spec.choose_spec
    retract := maps.choose_spec
    head := hl.2 }
  let U : StarKeyData X B q := {
    one := h.one'
    j := C.j
    τ := z
    same := hsame
    temp := htemp
    ambientOcc := M.matchOcc s
    inducingOcc := s.1
    residualOcc := c
    ambient := rfl
    inducing := rfl
    residual := rfl
    su := HEq.rfl
    base := T.base
    extension := T.extension
    field := ⟨C.field.move,C.field.agrees⟩
    field₀ := ⟨C.field₀.move,C.field₀.agrees⟩
    fieldτ := ⟨C.fieldτ.move,C.fieldτ.agrees⟩
    degree₀ := rfl
    degreeτ := rfl
    ldim := C.ldim
    adim := C.adim
    gl := C.gl
    inducingParam := C.inducingParam
    residualParam := C.residualParam
    oddGood := by
      intro hb hg
      obtain ⟨l,he,hl⟩ := C.oddGood hb hg
      exact ⟨l,heq_of_eq he,hl⟩
    oddOther := C.oddOther }
  have hv := (goodPartValues.1 B cat T).1 U h ha hr
  refine ⟨X,U,rfl,rfl,rfl,rfl,HEq.rfl,rfl,HEq.rfl,HEq.rfl,
    ⟨⟨hI,HEq.rfl⟩,⟨L,hl.1,hL,HEq.rfl⟩,?_⟩,hv.2⟩
  intro ρ m₀ K₀ τ₀ he h₀ ht
  change m = m₀.hnt ρ D.factors.a D.factors.b at he
  subst m
  exact ⟨⟨m₀,K₀,τ₀,h₀,ht,L,hl.1,Representation.Equiv.refl _⟩,rfl,rfl,HEq.rfl⟩

end Langlands.Endoscopy.CoTempered
