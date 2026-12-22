import Langlands.Endoscopy.Tempered.OrderedBlocksStatement
import Langlands.Endoscopy.Tempered.FactorModelProof
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Endoscopy.Generic.ExternalTraceProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # The normalized ordered trace from restricted summands -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous MeasureTheory HarmonicAnalysis Langlands.Endoscopy.Classification BaseChange

universe u v w i g r o a j k G f h

namespace TablePlace

private abbrev extension (L : LocalGroup.{g}) :
    SchwartzBruhat (connected L) →ₗ[ℂ] SchwartzBruhat L.X :=
  SchwartzBruhat.extendZero (U := (connected L : Set L.X)) L.identity.isOpen

private theorem factor_trace (L : LocalGroup.{g}) [LocallyCompactSpace (connected L)]
    [(restrictedHaar L).IsHaarMeasure] {I : Type o} {π : I → L.Irr.{g,r}}
    {J : Type j} {C : CharacterFamily.{g,j,r} (connected L) J} (A : FactorSelection L π C)
    (f : SchwartzBruhat (connected L)) (b : I) :
    L.theta (π b) (extension L f) = ∑ d, Character.distribution (restrictedHaar L)
      (C.rep (A.tag b d)) (C.adm (A.tag b d)) f := by
  let H := connected L
  let ρ := (L.model (π b)).representation
  let S := A.split b
  have total : ∑ d, (S.inc d).toLinearMap ∘ₗ (S.proj d).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact S.total x
  have h := cosetRestriction H L.identity.isOpen L.haar (restrictedHaar L) rfl
    ρ (π b).property (A.adm b) 1 1 f
  have he : cosetTest H L.identity.isOpen 1 f = extension L f := by
    ext x
    change extension L f ((1 : L.X)⁻¹ * x) = _
    rw [inv_one, one_mul]
  rw [he, twistedDistribution_one, map_one, show (1 : Module.End ℂ _) ∘ₗ
    (1 : Module.End ℂ _) = (1 : Module.End ℂ _) from LinearMap.id_comp _,
    twistedDistribution_eq_sum_diagonal (restrictedHaar L) _ (A.adm b) S.rep S.adm
      S.inc S.proj total, LinearMap.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun d _ => ?_)
  obtain ⟨e⟩ := A.equiv b d
  have hp : (S.proj d).toLinearMap ∘ₗ (1 : Module.End ℂ _) ∘ₗ (S.inc d).toLinearMap = 1 :=
    LinearMap.ext (S.retract d)
  rw [hp, ← twistedDistribution_eq_of_equivalent (restrictedHaar L) (S.adm d) (C.adm _) e,
    show e.toLinearEquiv.conj 1 = 1 from LinearMap.ext (fun x => e.toLinearEquiv.apply_symm_apply x),
    twistedDistribution_one]

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)
    (P : ECR.Parameter.{u,v,w,i} B.C)
    (R : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)

private theorem packet_trace (hs : P.sArthur = 0)
    [LocallyCompactSpace (connected (B.Y.group P.group))]
    [(restrictedHaar (B.Y.group P.group)).IsHaarMeasure] {J : Type j}
    {C : CharacterFamily.{g,j,r} (connected (B.Y.group P.group)) J}
    (A : FactorSelection (B.Y.group P.group) R.label C)
    (f : SchwartzBruhat (connected (B.Y.group P.group))) :
    packetAtZero B P R (extension _ f) = ((B.C.kind P.group).index : ℂ)⁻¹ *
      ∑ x : A.Pieces, Character.distribution (restrictedHaar _) (C.rep (A.label x))
        (C.adm (A.label x)) f := by
  unfold packetAtZero
  rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hs, add_zero, map_zero, AddChar.map_zero_eq_one, one_smul]
  exact factor_trace _ A f b

end

private theorem extend_tensor (L R : LocalGroup.{g})
    (x : SchwartzBruhat (connected L)) (y : SchwartzBruhat (connected R)) :
    pairExtension L R (pairChart L R).symm (SchwartzBruhat.tensor x y) =
      SchwartzBruhat.tensor (extension L x) (extension R y) := by
  ext z
  unfold pairExtension
  rw [LinearMap.comp_apply]
  change _ = extension L x z.1 * extension R y z.2
  by_cases h : z ∈ connectedPair L R
  · erw [SchwartzBruhat.extendZero_apply_of_mem
      (U := (connectedPair L R : Set (L.X × R.X))) _ _ h]
    unfold extension
    rw [SchwartzBruhat.extendZero_apply_of_mem _ _ h.1,
      SchwartzBruhat.extendZero_apply_of_mem _ _ h.2]
    rfl
  · erw [SchwartzBruhat.extendZero_apply_of_not_mem
      (U := (connectedPair L R : Set (L.X × R.X))) _ _ h]
    unfold extension
    by_cases hx : z.1 ∈ connected L
    · have hy : z.2 ∉ connected R := fun h' => h ⟨hx,h'⟩
      rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hy, mul_zero]
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hx, zero_mul]

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)
    (P Q : ECR.Parameter.{u,v,w,i} B.C)
    (ρ : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (σ : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S Q)

variable [LocallyCompactSpace (connected (B.Y.group P.group))] [LocallyCompactSpace (connected (B.Y.group Q.group))]
    [SecondCountableTopology (connected (B.Y.group P.group))] [SecondCountableTopology (connected (B.Y.group Q.group))]
    [(restrictedHaar (B.Y.group P.group)).IsHaarMeasure] [(restrictedHaar (B.Y.group Q.group)).IsHaarMeasure]
    {J : Type j} {M : Type k} {C : CharacterFamily.{g,j,r} (connected (B.Y.group P.group)) J}
    {D : CharacterFamily.{g,k,r} (connected (B.Y.group Q.group)) M}
    (A : FactorSelection (B.Y.group P.group) ρ.label C) (E : FactorSelection (B.Y.group Q.group) σ.label D)

private theorem ordered_trace (hp : P.sArthur = 0) (hq : Q.sArthur = 0)
    (t : SchwartzBruhat (connected (B.Y.group P.group) × connected (B.Y.group Q.group))) :
    Distribution.tensor (packetAtZero B P ρ) (packetAtZero B Q σ)
        (pairExtension (B.Y.group P.group) (B.Y.group Q.group) (pairChart (B.Y.group P.group) (B.Y.group Q.group)).symm t) =
      (↑((B.C.kind P.group).index * (B.C.kind Q.group).index) : ℂ)⁻¹ *
      ∑ d : A.Pieces × E.Pieces, Character.distribution ((restrictedHaar (B.Y.group P.group)).prod (restrictedHaar (B.Y.group Q.group)))
        ((orderedCharacters C D).rep (A.label d.1, E.label d.2))
        ((orderedCharacters C D).adm (A.label d.1, E.label d.2)) t := by
  obtain ⟨n,x,y,ht⟩ := SchwartzBruhat.exists_tensor_expansion t
  have hexp : t = ∑ b, SchwartzBruhat.tensor (x b) (y b) := by
    ext z
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact ht z.1 z.2
  have char (d : A.Pieces × E.Pieces) :
      Character.distribution ((restrictedHaar (B.Y.group P.group)).prod (restrictedHaar (B.Y.group Q.group)))
        ((orderedCharacters C D).rep (A.label d.1, E.label d.2))
        ((orderedCharacters C D).adm (A.label d.1, E.label d.2)) t =
      ∑ b, Character.distribution (restrictedHaar (B.Y.group P.group)) (C.rep (A.label d.1))
        (C.adm (A.label d.1)) (x b) * Character.distribution (restrictedHaar (B.Y.group Q.group))
          (D.rep (E.label d.2)) (D.adm (E.label d.2)) (y b) :=
    Generic.externalTrace _ _ t x y (fun z => ht z.1 z.2) _ _ (C.adm _) (D.adm _)
      ((orderedCharacters C D).adm (A.label d.1, E.label d.2))
  simp_rw [char]
  rw [hexp, map_sum, map_sum, Finset.sum_comm (s := Finset.univ (α := A.Pieces × E.Pieces)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [extend_tensor, Distribution.tensor_apply_tensor, packet_trace B P ρ hp A,
    packet_trace B Q σ hq E, Fintype.sum_prod_type, mul_mul_mul_comm, Finset.sum_mul_sum,
    Nat.cast_mul, mul_inv]

omit [LocallyCompactSpace (connected (B.Y.group P.group))]
     [LocallyCompactSpace (connected (B.Y.group Q.group))]
     [SecondCountableTopology (connected (B.Y.group P.group))]
     [SecondCountableTopology (connected (B.Y.group Q.group))]
     [(restrictedHaar (B.Y.group P.group)).IsHaarMeasure]
     [(restrictedHaar (B.Y.group Q.group)).IsHaarMeasure] in
private theorem count_product (z : J × M) :
    (∑ d : A.Pieces × E.Pieces, if (A.label d.1, E.label d.2) = z then (1 : ℂ) else 0) =
      (A.count z.1 : ℂ) * (E.count z.2 : ℂ) := by
  rcases z with ⟨j,m⟩
  rw [Fintype.sum_prod_type, FactorSelection.count, FactorSelection.count,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.sum_boole, ← Finset.sum_boole,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases hj : A.label d = j <;> by_cases hm : E.label e = m <;> simp [hj, hm]

/-- The normalized binary character equation on the two identity components. -/
theorem ordered_packet_value [Fintype J] [Fintype M]
    (hp : P.sArthur = 0) (hq : Q.sArthur = 0)
    (t : SchwartzBruhat (connected (B.Y.group P.group) × connected (B.Y.group Q.group))) :
    (∑ z : J × M, ((↑((B.C.kind P.group).index * (B.C.kind Q.group).index) : ℂ)⁻¹ *
      ((A.count z.1 : ℂ) * (E.count z.2 : ℂ))) *
      Character.distribution ((restrictedHaar (B.Y.group P.group)).prod
        (restrictedHaar (B.Y.group Q.group))) ((orderedCharacters C D).rep z)
        ((orderedCharacters C D).adm z) t) =
    Distribution.tensor (packetAtZero B P ρ) (packetAtZero B Q σ)
      (pairExtension _ _ (pairChart (B.Y.group P.group) (B.Y.group Q.group)).symm t) := by
  rw [ordered_trace B P Q ρ σ A E hp hq]
  simp_rw [mul_assoc (↑((B.C.kind P.group).index * (B.C.kind Q.group).index) : ℂ)⁻¹,
    ← Finset.mul_sum]
  congr 1
  simp_rw [← count_product B P Q ρ σ A E, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [ite_mul]

end

private theorem chart_extension (L R : LocalGroup.{g}) {Z : Type G} [Group Z]
    [TopologicalSpace Z] (δ : Z ≃ₜ* connectedPair L R)
    (t : SchwartzBruhat (connected L × connected R)) :
    pairExtension L R δ
      (Hecke.TestFunction.pullback (δ.trans (pairChart L R)).toHomeomorph t) =
    pairExtension L R (pairChart L R).symm t := by
  unfold pairExtension
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1
  ext y
  change t (pairChart L R (δ (δ.symm y))) = t (pairChart L R y)
  rw [δ.apply_symm_apply]

end TablePlace

open TablePlace

theorem orderedBlocks : OrderedBlocksStatement.{u,v,w,i,g,r,o,a,j,k,G,f,h} := by
  intro P hp hq L R _ _ _ _ _ _ J M _ _ C D A B F S T δ hreal hv
  let pull := Hecke.TestFunction.pullback (δ.trans (pairChart L R)).toHomeomorph
  choose χ he using fun t => hreal (pull t)
  refine ⟨χ, fun t y => congrFun (he t) y, ?_⟩
  intro m hm weight
  let tag := fun d : A.Pieces × B.Pieces => (A.label d.1, B.label d.2)
  have hg (z : J × M) : (∑ d, if tag d = z then (1 : ℂ) else 0) = (m : ℂ) * weight z := by
    dsimp only [weight]
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]
    exact count_product P.B _ _ P.pair.posPacket P.pair.negPacket A B z
  constructor
  refine ⟨A.Pieces × B.Pieces, tag, fun _ => 1, ?_, ?_⟩
  · intro z
    rw [← hg]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : tag d = z <;> simp [hd]
  apply Classical.choice
  apply scalarAction
  intro t
  rw [Transfer.value, he, hv, chart_extension, productForm,
    ordered_trace P.B _ _ P.pair.posPacket P.pair.negPacket A B hp hq, Finset.mul_sum]
  simp only [mul_one]
  rfl

end Langlands.Endoscopy.Tempered
