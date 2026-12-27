import Langlands.Endoscopy.Classification.ResidualInductionProof
import Langlands.Endoscopy.Classification.ComponentInductionProof

/-! # Extending residual characters when every good class is retained -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction
open Packet Packet.BlockProjection
open scoped Classical
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.ProperInduction x)

/-- Every good block added by the GL induction is a copy of a retained block. -/
def Covered : Prop := ∀ j, B.C.goodType (B.P x).group (p.gl j) →
  ∃ k, p.gl j = (B.P p.residual).block k

/-- The stronger condition that the induction adds no good places at all. -/
def NoGood : Prop := ∀ j, ¬ B.C.goodType (B.P x).group (p.gl j)

variable {p}

theorem NoGood.covered (h : p.NoGood) : p.Covered := fun j e => (h j e).elim

theorem NoGood.pad_project (h : p.NoGood) (s : A (B.P x).I) :
    pad p.keep (project p.keep s) = s := by
  funext k
  obtain ⟨k,rfl⟩ := p.places.surjective k
  rcases k with k | ⟨j,_⟩
  · exact congrFun (project_pad p.keep (project p.keep s)) k
  · exact (h j.val j.property).elim

namespace Covered
variable (h : p.Covered)

include h in
theorem surjective : Function.Surjective p.inclusion.inclusion := by
  have hgen (k : (B.P x).I) : (B.P x).family.gen k ∈ LinearMap.range p.inclusion.inclusion := by
    obtain ⟨k,rfl⟩ := p.places.surjective k
    rcases k with k | ⟨j,b⟩
    · exact ⟨_, p.inclusion.inclusion_gen k⟩
    obtain ⟨i,hi⟩ := h j.val j.property
    refine ⟨_,(p.inclusion.inclusion_gen i).trans ((B.P x).family.gen_eq ?_)⟩
    exact (p.kept i).trans (hi.symm.trans (p.inserts j b).symm)
  intro b
  change b ∈ LinearMap.range p.inclusion.inclusion
  obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective b
  have he : (∑ k, s k • e k) = s := by funext j; simp [Finset.sum_apply, e]
  rw [← he, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hgen j)

/-- The inverse takes a component class, even when its representative is
not a padding, to the unique residual class with that image. -/
def equiv (h : p.Covered) : (B.P p.residual).family.Full ≃ₗ[ZMod 2] (B.P x).family.Full :=
  LinearEquiv.ofBijective p.inclusion.inclusion ⟨p.inclusion.injective, h.surjective⟩

theorem equiv_pad (s : A (B.P p.residual).I) :
    h.equiv ((B.P p.residual).family.centralRelations.mkQ s) =
      (B.P x).family.centralRelations.mkQ (pad p.keep s) := rfl

def character (j : (B.packet p.residual).Occ) : AddChar (B.P x).family.Full ℂ :=
  (B.packet p.residual).pairing j |>.compAddMonoidHom h.equiv.symm.toLinearMap.toAddMonoidHom

theorem character_pad (j : (B.packet p.residual).Occ) (s : A (B.P p.residual).I) :
    h.character j ((B.P x).family.centralRelations.mkQ (pad p.keep s)) = B.sign p.residual j s := by
  change (B.packet p.residual).pairing j
    (h.equiv.symm (h.equiv ((B.P p.residual).family.centralRelations.mkQ s))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem unique (j : (B.packet p.residual).Occ) (χ : AddChar (B.P x).family.Full ℂ)
    (hr : ∀ s, χ ((B.P x).family.centralRelations.mkQ (pad p.keep s)) = B.sign p.residual j s) :
    χ = h.character j := by
  ext b
  obtain ⟨c,rfl⟩ := h.equiv.surjective b
  obtain ⟨s,rfl⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective c
  exact (hr s).trans (h.character_pad j s).symm

variable {T : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi T)}
    {I : p.MatrixOfClasses} (U : p.Unmarked T P I)
    (adm : ∀ c : p.Class, IsAdmissible (p.ind T P c))

/-- The residual law already determines the action on each whole induced space. -/
theorem scalar {V : (B.packet p.residual).Support → Type r}
    [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    {ρ : ∀ c, Representation ℂ (B.group x).X (V c)}
    (M : B.ComponentAction x p.residual p.keep ρ)
    (j : (B.packet p.residual).Occ) (b : (B.P x).family.Full)
    (v : V ((B.packet p.residual).toSupport j)) :
    M.act j b v = h.character j b • v := by
  obtain ⟨c,rfl⟩ := h.equiv.surjective b
  obtain ⟨s,rfl⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective c
  rw [h.equiv_pad, h.character_pad]
  exact M.residual j s v

/-- Keep each actual irreducible summand and extend its residual character. -/
def decomposition (h : p.Covered) : p.Decomposition T P where
  summand := U.summand
  label := U.label
  splitting := U.splitting
  character j _ := h.character j
  restricts j _ := h.character_pad j

set_option maxHeartbeats 800000 in
/-- The action on the entire induced representation of one occurrence is scalar. -/
def action (h : p.Covered) (U : p.Unmarked T P I)
    (adm : ∀ c : p.Class, IsAdmissible (p.ind T P c)) :
    B.ComponentAction x p.residual p.keep (p.ind T P) where
  adm := adm
  summand := U.summand
  label := U.label
  splitting := U.splitting
  act j b := h.character j b • Representation.IntertwiningMap.id _
  zero := by
    intro j v
    rw [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.id_apply,
      AddChar.map_zero_eq_one, one_smul]
  add := by
    intro j a b v
    simp only [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.id_apply,
      AddChar.map_add_eq_mul, mul_smul]
  residual := by
    intro j s v
    exact congrArg (· • v) (h.character_pad j s)

def marking (h : p.Covered) (U : p.Unmarked T P I)
    (adm : ∀ c : p.Class, IsAdmissible (p.ind T P c)) : (h.action U adm).Marking where
  character k := h.character k.1
  split j := U.splitting ((B.packet p.residual).toSupport j)
  eigen _ _ _ _ := rfl

/-- No choice of simultaneous eigensplitting changes the packet of this action. -/
theorem packet_eq (d : (h.action U adm).Marking) : d.packet = (h.decomposition U).packet := by
  have he : d.character = fun k => h.character k.1 :=
    funext fun k => h.unique k.1 (d.character k) (d.restricts k)
  unfold ComponentAction.Marking.packet
  rw [he]
  rfl

end Covered
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction
