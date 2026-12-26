import Langlands.Endoscopy.Classification.ComponentInduction
import Langlands.Endoscopy.Classification.ComponentSplittingProof
import Langlands.Endoscopy.Classification.PacketDeterminationProof
import Langlands.Endoscopy.Classification.SummandTrace

/-! # Extracting parabolic packets and recovering the occurrence comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o t a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

namespace ComponentAction
variable {keep : (B.P y).I ↪ (B.P x).I} {V : (B.packet y).Support → Type t}
    [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    {ρ : ∀ c, Representation ℂ (B.group x).X (V c)} (M : B.ComponentAction x y keep ρ)

theorem marking : Nonempty M.Marking := by
  have h (j : (B.packet y).Occ) := componentSplitting
    (M.splitting ((B.packet y).toSupport j)) (fun b => (M.label _ b).property)
    (fun b => (M.label _ b).val.exists_eq.choose_spec.choose) (M.act j) (M.zero j) (M.add j)
  choose S χ hχ using h
  exact ⟨⟨fun k => χ k.1 k.2, S, hχ⟩⟩

namespace Marking
variable {M} (d : M.Marking)

theorem restricts : d.Restricts := by
  intro k s
  let σ := (B.group x).model (M.label _ k.2)
  let := (M.label _ k.2).val.exists_eq.choose_spec.choose
  let : Nontrivial σ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (B.group x).X)
    σ.representation.asModule
  obtain ⟨z,hz⟩ := exists_ne (0 : σ)
  have hn : (d.split k.1).inc k.2 z ≠ 0 := by
    intro he
    apply hz
    rw [← (d.split k.1).retract k.2 z, he, map_zero]
    rfl
  apply smul_left_injective ℂ hn
  exact (d.eigen k.1 k.2 _ z).symm.trans (M.residual k.1 s _)

theorem distribution (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) d.packet s f = M.value s f := by
  unfold ECR.Spectrum.distribution value
  congr 1
  dsimp only [packet, Occ]
  erw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet y).toSupport j
  let b := (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)
  let T := (M.act j b).toLinearMap
  let F := Character.finiteRankIntegratedAction (B.group x).haar (ρ c) (M.adm c) f
  have hs := Summands.trace_scalar (B.group x) (d.split j) (M.adm c)
    (fun k => (M.label _ k).property) T (fun k => d.character ⟨j,k⟩ b)
    (fun k => d.eigen j k b) f
  exact hs.symm.trans ((FiniteRankEnd.trace_comp_of_hasNoetherianRange F.val F.property T).trans
    (BaseChange.twistedDistribution_apply (B.group x).haar (ρ c) (M.adm c) T f).symm)

end Marking
end ComponentAction

namespace Presentation
variable (p : B.Presentation x)

theorem componentHom_surjective : Function.Surjective p.componentHom := by
  let q := (B.P x).family.centralRelations.mkQ
  let hit := fun b => ∃ n, p.componentHom n = Multiplicative.ofAdd b
  have h0 : hit 0 := ⟨1, map_one _⟩
  have hadd : ∀ b c, hit b → hit c → hit (b+c) := by
    rintro b c ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m*n, by rw [map_mul, hm, hn]; rfl⟩
  have hgen (k : (B.P x).I) : hit ((B.P x).family.gen k) := by
    obtain ⟨k, rfl⟩ := p.places.surjective k
    rcases k with k | ⟨j,b⟩
    · refine ⟨p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k)), ?_⟩
      rw [p.componentHom_residual]
      exact congrArg Multiplicative.ofAdd (p.blockInclusion.inclusion_gen k)
    · refine ⟨p.reflGen j.val, ?_⟩
      rw [p.componentHom_refl_good j.val j.property]
      exact congrArg Multiplicative.ofAdd (p.gen_place (j := j) (k := j) rfl false b)
  intro b
  change hit b.toAdd
  obtain ⟨s,hs⟩ := (B.P x).family.centralRelations.mkQ_surjective b.toAdd
  have he : (∑ k, s k • e k) = s := by funext j; simp [Finset.sum_apply, e]
  rw [← hs, ← he, map_sum]
  refine Finset.sum_induction _ hit hadd h0 ?_
  intro k _
  have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases₂ (s k) with h | h
  · rw [h, zero_smul, map_zero]
    exact h0
  · rw [h, one_smul]
    exact hgen k

theorem word_lifts (b : (B.P x).family.Full) :
    ∃ z : p.Word, (B.P x).family.centralRelations.mkQ (p.component z) = b := by
  obtain ⟨n,hn⟩ := p.componentHom_surjective (Multiplicative.ofAdd b)
  obtain ⟨z,rfl⟩ := p.word_surjective n
  rw [p.componentHom_word] at hn
  exact ⟨z, congrArg Multiplicative.toAdd hn⟩

end Presentation
end PacketTable

theorem componentInduction : ComponentInductionStatement.{u,v,w,i,g,r,o,t} := by
  intro W _ _ K B x y keep V _ _ ρ M
  refine ⟨M.marking, fun d => ⟨d.restricts, d.distribution, fun Q => ?_⟩⟩
  rw [← (packetDetermination B x d.packet Q).1]
  simp only [d.distribution]

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators}
    {x : Key K} {p : B.Presentation x}

set_option maxHeartbeats 1200000 in
theorem Descent.constant (h : R.Descent p) (c : p.Class) (n m : p.Normalizer)
    (e : p.componentHom n = p.componentHom m) :
    R.pairedOp p c n = R.pairedOp p c m := by
  obtain ⟨T,hN,hC⟩ := h.translates c
  have hk := h.kernel c (n * m⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
  have hm := pairedOp_mul hN hC (h.extension c) (n * m⁻¹) m
  rwa [inv_mul_cancel_right, hk, one_mul] at hm

set_option maxHeartbeats 1200000 in
/-- On each residual occurrence, evaluate at one chosen word per quotient
element. The kernel and multiplication laws remove the choice. -/
theorem Descent.models (h : R.Descent p) (L : R.Lists p) :
    ∃ M : R.ActionAt p, R.Models p M := by
  choose z hz using p.word_lifts
  have hw (b) : p.componentHom (p.word (z b)) = Multiplicative.ofAdd b := by
    rw [p.componentHom_word, hz]
  let M : R.ActionAt p :=
    { adm := R.adm p
      summand := L.summand
      label := L.label
      splitting := L.splitting
      act := fun j b => R.selfMap p (z b) ((B.packet p.residual).toSupport j)
      zero := by
        intro j v
        exact LinearMap.congr_fun (h.kernel _ (p.word (z 0)) (hw 0)) v
      add := by
        intro j b b' v
        let c := (B.packet p.residual).toSupport j
        obtain ⟨T,hN,hC⟩ := h.translates c
        have e := h.constant c (p.word (z (b + b'))) (p.word (z b) * p.word (z b'))
          (by rw [map_mul, hw, hw, hw]; rfl)
        exact LinearMap.congr_fun (e.trans (pairedOp_mul hN hC (h.extension c) _ _)) v
      residual := by
        intro j s v
        let c := (B.packet p.residual).toSupport j
        have e := h.constant c
          (p.word (z ((B.P x).family.centralRelations.mkQ (BlockProjection.pad p.keep s))))
          (p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ s)))
          (by
            rw [hw, p.componentHom_residual]
            exact congrArg Multiplicative.ofAdd (p.blockInclusion.inclusion_mkQ s).symm)
        exact (LinearMap.congr_fun e v).trans (h.residual j s v) }
  refine ⟨M, ?_⟩
  intro j w
  ext : 1
  exact h.constant ((B.packet p.residual).toSupport j)
    (p.word (z ((B.P x).family.centralRelations.mkQ (p.component w)))) (p.word w)
    (by rw [hw, p.componentHom_word])

set_option maxHeartbeats 1200000 in
theorem Models.compare {M : R.ActionAt p} (h : R.Models p M)
    (htrace : ∀ (z : p.Word) f, B.S.distribution (B.P x) (B.packet x)
      (p.component z + (B.P x).sArthur) f = R.value p z f) :
    ∀ s f, M.value s f = B.S.distribution (B.P x) (B.packet x) s f := by
  intro s f
  obtain ⟨z,hz⟩ := p.word_lifts ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur))
  have hs : (B.P x).sArthur + (B.P x).sArthur = 0 :=
    funext fun k => CharTwo.add_self_eq_zero _
  have ht := htrace z f
  simp only [ECR.Spectrum.distribution, add_assoc, hs, add_zero, hz] at ht
  refine Eq.trans ?_ ht.symm
  unfold ComponentAction.value value
  refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
  intro j _
  dsimp only
  rw [← hz, h j z]

theorem Models.realizes {M : R.ActionAt p} (h : R.Models p M)
    (htrace : ∀ (z : p.Word) f, B.S.distribution (B.P x) (B.packet x)
      (p.component z + (B.P x).sArthur) f = R.value p z f) :
    ∃ N, R.Realizes p N := by
  obtain ⟨d⟩ := M.marking
  obtain ⟨e,hl,hc⟩ := ((componentInduction M).2 d).2.2 (B.packet x) |>.mp (h.compare htrace)
  let N : p.Counts :=
    { Summand := M.summand
      label := M.label
      matchOcc := e
      preserves := hl }
  refine ⟨N, ⟨M.splitting⟩, ?_⟩
  intro j s
  exact (hc j _).trans (d.restricts j s)

end PacketTable.Transfers.Operators

theorem inductionByComponents : InductionByComponentsStatement.{u,v,w,i,g,r,o,t,a} := by
  refine ⟨componentInduction, ?_⟩
  intro W _ _ K B x
  constructor
  · intro p L P M
    obtain ⟨d⟩ := M.marking
    let d' : p.Decomposition L P :=
      { summand := M.summand
        label := M.label
        splitting := M.splitting
        character := fun j b => d.character ⟨j,b⟩
        restricts := fun j b => d.restricts ⟨j,b⟩ }
    exact ⟨d', d.distribution, (((componentInduction M).2 d).2.2 (B.packet x)).symm⟩
  intro D R
  refine ⟨fun p => ⟨p.componentHom_surjective, fun h ⟨L⟩ => h.models L⟩, ?_⟩
  intro hecr h
  constructor
  · exact fun ha p z f => (ha.2 p z f).1
  intro ht
  constructor
  · intro p
    obtain ⟨hd, ⟨L⟩⟩ := h p
    obtain ⟨M,hm⟩ := hd.models L
    exact hm.realizes (ht p)
  intro p z f s
  exact ⟨ht p z f, fun hf k hk => (hecr s f hf k hk).trans (ht p z f)⟩

end Langlands.Endoscopy.Classification
