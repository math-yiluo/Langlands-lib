import Langlands.Endoscopy.Classification.ResidualInduction
import Langlands.Endoscopy.Classification.PacketDeterminationProof
import Langlands.Endoscopy.ECR.ParabolicDescentProof

/-! # Residual component tests and induction with multiplicities -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection ECR.Parabolic
open scoped Classical

universe u v w i g r o a l

namespace PacketTable.ProperInduction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.ProperInduction x)

theorem kept (k : (B.P p.residual).I) : (B.P x).block (p.keep k) = (B.P p.residual).block k :=
  p.keeps k

theorem inclusion : BlockInclusion p.keep (B.P x).family (B.P p.residual).family where
  iso j k := by
    change (B.P x).block (p.keep j) = (B.P x).block (p.keep k) ↔
      (B.P p.residual).block j = (B.P p.residual).block k
    rw [p.kept, p.kept]
  central := by
    have hz : z (B.P x).I = ∑ j, e j := by
      funext k
      simp [z, e, Finset.sum_apply]
    have hp : pad p.keep (z (B.P p.residual).I) = ∑ k, e (p.places (.inl k)) := by
      simp [pad, z]
    rw [hp, hz, ← Equiv.sum_comp p.places, Fintype.sum_sum_type, add_sub_cancel_left,
      Fintype.sum_prod_type]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Fintype.sum_bool]
    exact Submodule.subset_span ⟨_, _, (p.inserts j true).trans (p.inserts j false).symm, rfl⟩

theorem shift : (B.P x).family.centralRelations.mkQ (pad p.keep (B.P p.residual).sArthur) =
    (B.P x).family.centralRelations.mkQ (B.P x).sArthur := by
  have hs : (B.P p.residual).sArthur = project p.keep (B.P x).sArthur := by
    rw [ECR.Parameter.sArthur_eq, ECR.Parameter.sArthur_eq]
    funext j
    simp only [project, LinearMap.coe_mk, AddHom.coe_mk, arthurElement, p.kept]
  rw [← p.inclusion.inclusion_mkQ, hs]
  apply p.inclusion.inclusion_project
  intro j k h
  change (B.P x).block j = (B.P x).block k at h
  simp only [ECR.Parameter.sArthur_eq, arthurElement, h]

theorem minus_pad (s : A (B.P p.residual).I) :
    (B.P x).minus (pad p.keep s) = (B.P p.residual).minus s := by
  have he : (Finset.univ.filter fun j => pad p.keep s j ≠ 0) =
      (Finset.univ.filter fun j => s j ≠ 0).map p.keep := by
    ext j
    by_cases hj : j ∈ Set.range p.keep
    · obtain ⟨k,rfl⟩ := hj
      have hk : pad p.keep s (p.places (.inl k)) = s k := congrFun (project_pad p.keep s) k
      simp [hk]
    · have hz : pad p.keep s j = 0 := by
        change (∑ k, s k • e (p.keep k)) j = 0
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ => by
          simp [e, show j ≠ p.places (.inl k) from fun h => hj ⟨k,h.symm⟩]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, ne_eq, not_true, false_iff,
        Finset.mem_map]
      exact fun ⟨k,_,h⟩ => hj ⟨k,h⟩
  rw [ECR.Parameter.minus, he, Finset.map_val, Multiset.map_map,
    show (B.P x).block ∘ p.keep = (B.P p.residual).block from funext p.kept]
  rfl

private theorem total (P : ECR.Parameter.{u,v,w,i} B.C) (s : A P.I) :
    P.plus s + P.minus s = P.blocks := by
  have h : (Finset.univ.filter fun j => s j = 0).val +
      (Finset.univ.filter fun j => s j ≠ 0).val = Finset.univ.val :=
    Multiset.filter_add_not (fun j => s j = 0) _
  rw [ECR.Parameter.plus, ECR.Parameter.minus, add_right_comm, add_assoc P.bad,
    ← Multiset.map_add, h]
  rfl

theorem alignment : p.Alignment := by
  refine ⟨p.inclusion, BlockInclusion.det_pad (fun j => congrArg B.C.dim (p.kept j)),
    p.shift, p.minus_pad, fun s => ?_⟩
  apply add_right_cancel (b := (B.P x).minus (pad p.keep s))
  rw [total, p.blocks, p.minus_pad, ← total (B.P p.residual) s,
    glBlocks, Multiset.map_map]
  ac_rfl

variable {T : GeneralLinearData.{u,v,w,l} B.C p.glBlocks} {I : p.MatrixOfClasses}
    (J : Induction T B.S (B.P p.residual) (B.P x) I)

private theorem contract_support {s : A (B.P p.residual).I} {f : B.S.Test (B.P x).group}
    {f₀ : B.S.Test (B.P p.residual).group} (hf : B.S.Support (B.P x) (pad p.keep s) f)
    (hc : f₀.val = J.contract f) : B.S.Support (B.P p.residual) s f₀ := by
  intro he
  have hf' := hf (J.index he)
  have hx : pad p.keep s ∈ (B.P x).family.plus ↔ s ∈ (B.P p.residual).family.plus := by
    rw [GoodFamily.plus, GoodFamily.plus, LinearMap.mem_ker, LinearMap.mem_ker, p.alignment.det]
  have vanish (z : B.S.Point (B.P p.residual).group)
      (hz : ∀ y, (B.S.inIdentity (B.P x).group y ↔
        B.S.inIdentity (B.P p.residual).group z) → f.val y = 0) : f₀.val z = 0 := by
    rw [hc, ECR.Parabolic.Induction.contract, Expansion.average]
    apply mul_eq_zero_of_right
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (J.component f j z hz)
  constructor
  · intro h z hz
    exact vanish z fun y hy => hf'.1 (hx.mpr h) y (mt hy.mp hz)
  · intro h z hz
    exact vanish z fun y hy => hf'.2 (mt hx.mp h) y (hy.mpr hz)

theorem supported (D : B.Transfers.{u,v,w,i,g,r,o,a}) (hQ : D.ECR2 x)
    (hP : D.ECR2 p.residual) (ht : p.TransferTests D J) : p.Supported I := by
  intro s f hf
  let z := s + (B.P p.residual).sArthur
  have he : pad p.keep z ∈ (B.P x).family.plus ↔ pad p.keep s ∈ (B.P x).family.plus := by
    rw [GoodFamily.plus, LinearMap.mem_ker, LinearMap.mem_ker, p.alignment.det, p.alignment.det,
      show z = s + (B.P p.residual).sArthur from rfl, map_add, ECR.Parameter.det_sArthur, add_zero]
  have hlarge : B.S.Support (B.P x) (pad p.keep z) f := by
    simpa only [ECR.Spectrum.Support, he] using hf
  obtain ⟨F,hF⟩ := ht z
  obtain ⟨n,h,k,f₀,hh,hc,hk,link,extn⟩ := hF f hlarge
  have hsmall := p.contract_support J hlarge hc
  have hboth : TensorRelation (B.packet x) (D.E x (pad p.keep z)) n ∧
      TensorRelation (B.packet p.residual) (D.E p.residual z) n := by
    by_cases hn : n = 1
    · subst n
      simp only [TensorRelation, ite_true]
      exact ⟨hQ _, hP _⟩
    exact extn hn
  have hv : B.S.distribution (B.P x) (B.packet x) (pad p.keep z) f =
      B.S.distribution (B.P x) (B.packet x) (pad p.keep s + (B.P x).sArthur) f := by
    simp only [z, ECR.Spectrum.distribution, map_add, p.shift]
  rw [J.weighted_contract _ hc, ← B.S.distribution_shift (B.packet x), ← hv,
    ← hboth.1.apply hlarge hh, ← hboth.2.apply hsmall hk]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => (F.value_eq (link j)).symm)

namespace Unmarked
variable {p} {L : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi L)}
    {I : p.MatrixOfClasses} (U : p.Unmarked L P I)

/-- Keep the character of the residual occurrence on each summand. -/
def restricted : PairedPacket.{max g (r+1),i,o} (B.S.Irr (B.P x).group)
    (B.P p.residual).family.Full where
  Occ := Σ j : (B.packet p.residual).Occ, U.summand ((B.packet p.residual).label j)
  label j := U.label _ j.2
  pairing j := (B.packet p.residual).pairing j.1

theorem match_restriction (hs : p.Supported I) (ht : p.Twists I) :
    U.restricted.Matches ((B.packet x).pullback p.inclusion.inclusion.toAddMonoidHom)
      (Equiv.refl _) (AddEquiv.refl _) := by
  have hb := ECR.Spectrum.SupportedIdentity.branching hs (fun he => (ht he).some)
    p.alignment.det (localIndependence.2 B x)
    p.inclusion.inclusion.toAddMonoidHom p.inclusion.inclusion_mkQ
  apply PacketDetermination.matches_of_branching
  intro b
  refine Eq.trans ?_ (hb b)
  rw [restricted, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm := U.matrix ((B.packet p.residual).toSupport j)
  change I ((B.packet p.residual).label j) = _ at hm
  dsimp only
  rw [hm, Finset.smul_sum]
  rfl

theorem assigned (hs : p.Supported I) (ht : p.Twists I) (d : p.Unmarked L P I) :
    ∃ d : p.Decomposition L P, d.Assigned := by
  obtain ⟨e,hl,hc⟩ := d.match_restriction hs ht
  apply (p.realizes_iff L P).mp
  let N : p.Counts :=
    { Summand := d.summand
      label := d.label
      matchOcc := e
      preserves := hl }
  refine ⟨N, ⟨d.splitting⟩, ?_⟩
  intro j s
  rw [sign, ← p.inclusion.inclusion_mkQ]
  exact hc j ((B.P p.residual).family.centralRelations.mkQ s)

end Unmarked

def asPresentation (h : ∀ j, B.C.dualConj (p.gl j) = p.gl j) : B.Presentation x where
  residual := p.residual
  same := p.same
  t := p.t
  gl := p.gl
  selfDual := h
  balance := p.balance
  boundary he _ := p.boundary he
  empty ht := (p.positive.ne' ht).elim
  blocks := p.blocks
  places := p.places
  keeps := p.keeps
  inserts := p.inserts

end PacketTable.ProperInduction

private theorem key_ecr {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {K : Option (Quadratic W)} (y : Key K)
    (h : L.Relations y.G y.ψ) : (L.transfer K).ECR2 y := by
  rcases y with ⟨G,rfl,ψ⟩
  exact h.1.2.2

/-- The use of induction only needs the packet relations at smaller degree. -/
theorem normalizedInductionOfSmaller {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W))
    (hbelow : (L.claims C).SmallerPackets G) (hall : (L.claims C).AllParameters G)
    (ψ : G.Param) (hn : ¬ G.Tempered ψ) :
    let B := L.table G.extension
    let x := G.key ψ
    let R := L.ops G.extension
    ¬ ((B.P x).bad = 0 ∧ Function.Injective (B.P x).block) →
      R.ResidualInput.{u,v,w,i,g,r,o,a,l} x → R.NormalizedInduction x := by
  intro B x R hnd h
  obtain ⟨p, hp⟩ := h.removal.proper (L.presents _ x) hn hnd
  by_cases he : ∀ j, B.C.dualConj (p.gl j) = p.gl j
  · let q := p.asPresentation he
    have ha : R.ALIR x := (hall ψ).2
    exact ⟨q.proper p.positive, R.model q, h.normalized q hp,
      PacketTable.Transfers.Operators.proper_decomposition ha.1 q p.positive⟩
  obtain ⟨P,A,I,J,hP,⟨d⟩,ht,htw⟩ := h.transfer p hp he
  have hQ : (L.transfer G.extension).ECR2 x := (hall ψ).1.2.2
  have hsmall := key_ecr L p.residual (hbelow _ p.smaller p.residual.ψ)
  have hs := p.supported J _ hQ hsmall ht
  exact ⟨p,P,hP,d.assigned hs htw⟩

theorem residualInduction : ResidualInductionStatement.{u,v,w,i,g,r,o,a,l} := by
  constructor
  · intro W _ _ K B x p
    refine ⟨p.alignment, fun D _ _ J => p.supported J D, ?_⟩
    rintro T P I ⟨d⟩ hs ht
    exact d.assigned hs ht
  intro W _ _ L C G hbelow
  apply normalizedInductionOfSmaller L C G
  intro H hH
  obtain ⟨_, _, _, _, _, _, _, allH, _⟩ := hbelow H hH
  exact allH

end Langlands.Endoscopy.Classification
