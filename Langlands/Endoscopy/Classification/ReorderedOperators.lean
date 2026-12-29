import Langlands.Endoscopy.Classification.TerminalRefinement

/-! # Comparing reordered presentations by their reflections -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Packet.BlockProjection Presentation NestedStages
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y z : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {q p : B.Presentation x}

namespace Reordering

abbrev entries (B : PacketTable.{u,v,w,i,g,r,o} K) (h : y = z) :
    (B.packet y).Occ ≃ (B.packet z).Occ := Equiv.cast (congrArg (fun t => (B.packet t).Occ) h)

abbrev vectors (B : PacketTable.{u,v,w,i,g,r,o} K) (h : y = z) :
    A (B.P y).I ≃ A (B.P z).I := Equiv.cast (congrArg (fun t => A (B.P t).I) h)

private theorem signs (h : y = z) (j : (B.packet y).Occ) (s : A (B.P y).I) :
    B.sign z (entries B h j) (vectors B h s) = B.sign y j s := by cases h; rfl

private theorem pads (h : y = z) (f : (B.P y).I ↪ (B.P x).I) (g : (B.P z).I ↪ (B.P x).I)
    (hf : ∀ j, (B.P x).block (f j) = (B.P y).block j)
    (hg : ∀ j, (B.P x).block (g j) = (B.P z).block j) (s : A (B.P y).I) :
    (B.P x).family.centralRelations.mkQ (pad f s) =
      (B.P x).family.centralRelations.mkQ (pad g (vectors B h s)) := by
  cases h
  change (B.P x).family.centralRelations.mkQ (∑ j, s j • e (f j)) =
    (B.P x).family.centralRelations.mkQ (∑ j, s j • e (g j))
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul]
  exact congrArg (s j • ·) ((B.P x).family.gen_eq ((hf j).trans (hg j).symm))

private theorem reflection {i : Fin q.t} {j : Fin p.t} (e : p.gl j = q.gl i) :
    p.componentHom (p.reflGen j) = q.componentHom (q.reflGen i) := by
  by_cases h : B.C.goodType (B.P x).group (q.gl i)
  · have hp : B.C.goodType (B.P x).group (p.gl j) := e.symm ▸ h
    rw [p.componentHom_refl_good j hp,q.componentHom_refl_good i h]
    exact congrArg Multiplicative.ofAdd ((B.P x).family.gen_eq
      ((p.inserts ⟨j,hp⟩ false).trans (e.trans (q.inserts ⟨i,h⟩ false).symm)))
  rw [p.componentHom_refl_bad j (by rwa [e]),q.componentHom_refl_bad i h]

abbrev Equivalences (R : D.Operators) (q p : B.Presentation x) (h : p.residual = q.residual) :=
  ∀ j, (combined R q (entries B h j)).Equiv (combined R p j)

variable {h : p.residual = q.residual} (E : Equivalences R q p h)

private def positions (h : p.residual = q.residual) :
    (Σ _ : (B.packet p.residual).Occ, Unit) ≃ (B.packet q.residual).Occ where
  toFun j := entries B h j.1
  invFun k := ⟨(entries B h).symm k,()⟩
  left_inv := by
    rintro ⟨j,⟨⟩⟩
    exact congrArg (fun k => (⟨k,()⟩ : Σ _ : (B.packet p.residual).Occ, Unit))
      ((entries B h).symm_apply_apply j)
  right_inv k := (entries B h).apply_symm_apply k

private def single (j : (B.packet p.residual).Occ) : Summands (combined R p j)
    (fun _ : Unit => combined R q (entries B h j)) where
  inc _ := (E j).toIntertwiningMap
  proj _ := (E j).symm.toIntertwiningMap
  retract _ v := (E j).toLinearEquiv.symm_apply_apply v
  orthogonal a b ne := (ne (Subsingleton.elim a b)).elim
  total v := by
    rw [Fintype.sum_unique]
    exact (E j).toLinearEquiv.apply_symm_apply v

def resolution : R.OccurrenceResolution q p :=
  TwoResolutions.ofSplittings (ρ := combined R q) (π := combined R p)
    (positions (p := p) (q := q) h) (single E)

private theorem carries (u : q.Normalizer) (v : p.Normalizer)
    (a : ∀ j w, (E j).toLinearEquiv
        (R.pairedOp q ((B.packet q.residual).toSupport (entries B h j)) u w) =
      R.pairedOp p ((B.packet p.residual).toSupport j) v ((E j).toLinearEquiv w)) :
    (resolution E).Carries u v := by
  apply TwoResolutions.ofSplittings_commutes (ρ := combined R q) (π := combined R p)
    (positions (p := p) (q := q) h) (single E)
    (fun k => R.pairedOp q ((B.packet q.residual).toSupport k) u)
    (fun j => R.pairedOp p ((B.packet p.residual).toSupport j) v)
  exact fun j _ => a j

/-- Intertwining of single flips on the matched copies of the inducing representations. -/
def Reflects (σ : Fin q.t ≃ Fin p.t) : Prop :=
  ∀ i j w, (E j).toLinearEquiv
      (R.pairedOp q ((B.packet q.residual).toSupport (entries B h j)) (q.reflGen i) w) =
    R.pairedOp p ((B.packet p.residual).toSupport j) (p.reflGen (σ i)) ((E j).toLinearEquiv w)

theorem generators (σ : Fin q.t ≃ Fin p.t) (hs : ∀ i, p.gl (σ i) = q.gl i)
    (a : Reflects E σ) (sw : R.BlockSwaps q) (lq : R.ActionLaws q) (lp : R.ActionLaws p) :
    (resolution E).OnGenerators := by
  rintro _ ((⟨b,rfl⟩ | ⟨τ,rfl⟩) | ⟨i,rfl⟩)
  · obtain ⟨t,ht⟩ := (B.P q.residual).family.centralRelations.mkQ_surjective b.toAdd
    obtain ⟨s,rfl⟩ := (vectors B h).surjective t
    have eb : b = Multiplicative.ofAdd ((B.P q.residual).family.centralRelations.mkQ (vectors B h s)) :=
      congrArg Multiplicative.ofAdd ht.symm
    rw [eb]
    refine ⟨p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ s)),?_,?_⟩
    · rw [p.componentHom_residual,q.componentHom_residual]
      change Multiplicative.ofAdd (p.blockInclusion.inclusion
          ((B.P p.residual).family.centralRelations.mkQ s)) =
        Multiplicative.ofAdd (q.blockInclusion.inclusion
          ((B.P q.residual).family.centralRelations.mkQ (vectors B h s)))
      rw [p.blockInclusion.inclusion_mkQ,q.blockInclusion.inclusion_mkQ]
      exact congrArg Multiplicative.ofAdd (pads (x := x) h p.keep q.keep p.keeps q.keeps s)
    apply carries E
    intro j w
    exact (congrArg (E j).toLinearEquiv
      (lq.residual (entries B h j) (vectors B h s) w)).trans
        ((map_smul (E j).toLinearEquiv _ w).trans
          ((congrArg (· • (E j).toLinearEquiv w) (signs (B := B) h j s)).trans
            (lp.residual j s ((E j).toLinearEquiv w)).symm))
  · refine ⟨1,by rw [map_one,q.componentHom_perm],?_⟩
    apply carries E
    intro j w
    have l := sw.permutation lq ((B.packet q.residual).toSupport (entries B h j)) τ
    have r := pairedOp_one (lp.unit ((B.packet p.residual).toSupport j)) (lp.extension _)
    exact (congrArg (E j).toLinearEquiv (LinearMap.congr_fun l w)).trans
      (LinearMap.congr_fun r ((E j).toLinearEquiv w)).symm
  exact ⟨p.reflGen (σ i),reflection (hs i),carries E _ _ (a i)⟩

end Reordering
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
