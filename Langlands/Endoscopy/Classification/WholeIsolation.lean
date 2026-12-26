import Langlands.Endoscopy.Classification.MixedIsolation
import Langlands.Endoscopy.Classification.SummandTrace
import Langlands.Endoscopy.Classification.LocalIntertwiningProof
import Langlands.Endoscopy.Classification.LateComparisonProof
import Langlands.Endoscopy.Tempered.IsolatedCounts

/-! # The identity parabolic at an isolated parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Index
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a e j z b
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace Presentation

private theorem whole_pad (s : A (B.P x).I) :
    BlockProjection.pad (whole B x).keep s = s := by
  change (∑ k, s k • Packet.e k) = s
  funext j
  simp [Finset.sum_apply, Packet.e]

theorem whole_component (u : (whole B x).Word) : (whole B x).component u = u.s₀ := by
  rw [component]
  have : IsEmpty {j // B.C.goodType (B.P x).group ((whole B x).gl j)} :=
    ⟨fun j => Fin.elim0 j.val⟩
  rw [Finset.sum_of_isEmpty, add_zero]
  exact whole_pad (B := B) (x := x) u.s₀

theorem whole_weyl (w : (whole B x).Weyl) : w = 1 :=
  Weyl.ext (funext fun j => Fin.elim0 j) (Equiv.ext fun j => Fin.elim0 j)

/-- One summand for each class and one occurrence for each original occurrence. -/
def wholeCounts (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : (whole B x).Counts where
  Summand _ := PUnit.{o+1}
  label c _ := c
  matchOcc := ⟨Sigma.fst, fun j => ⟨j, PUnit.unit⟩, fun j => by cases j; rfl, fun _ => rfl⟩
  preserves _ := rfl

end Presentation

namespace Transfers.Operators
open Presentation
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- The three identity-parabolic inputs are the induced model, normalization
at the identity, and the extension on the inducing representation. -/
structure WholeModel (x : Key K) : Prop where
  model : ∀ c : (B.packet x).Support, Nonempty
    (Representation.Equiv ((B.group x).model c.val).representation (R.ind (whole B x) c))
  unit : ∀ c, R.NormalizedUnit (whole B x) c
  extension : ∀ (j : (B.packet x).Occ) (s : A (B.P x).I) v,
    (R.extension (whole B x) 1 ((B.P x).family.centralRelations.mkQ s)
      ((B.packet x).toSupport j)).toLinearEquiv v = B.sign x j s • v

variable {R}

private theorem WholeModel.split (H : R.WholeModel x) :
    Nonempty (R.Splitting (whole B x) (wholeCounts B x)) := by
  refine ⟨fun c => ?_⟩
  let F := Classical.choice (H.model c)
  letI : Unique ((wholeCounts B x).Summand c.val) := inferInstanceAs (Unique PUnit.{o+1})
  exact
    { inc := fun _ => F.toIntertwiningMap
      proj := fun _ => F.symm.toIntertwiningMap
      retract := fun _ y => F.toLinearEquiv.symm_apply_apply y
      orthogonal := fun j k ne => (ne (Subsingleton.elim j k)).elim
      total := fun y => by
        rw [Fintype.sum_unique]
        exact F.toLinearEquiv.apply_symm_apply y }

theorem WholeModel.selfMap (H : R.WholeModel x) (u : (whole B x).Word)
    (j : (B.packet x).Occ) (v : R.Space (whole B x) ((B.packet x).toSupport j)) :
    R.selfMap (whole B x) u ((B.packet x).toSupport j) v = B.sign x j u.s₀ • v := by
  refine space_ext fun g => ?_
  change (R.extension (whole B x) u.toWeyl ((B.P x).family.centralRelations.mkQ u.s₀)
    ((B.packet x).toSupport j)).toLinearEquiv
      ((R.normalized (whole B x) u.toWeyl ((B.packet x).toSupport j) v).1.1 g) =
    B.sign x j u.s₀ • v.1.1 g
  rw [whole_weyl u.toWeyl, H.unit _ v g]
  exact H.extension j u.s₀ _

/-- A single extension per class forces agreement of the characters over a
repeated label. This need not imply that the label occurs only once. -/
theorem WholeModel.constantOnFibers (H : R.WholeModel x) : (B.packet x).ConstantOnFibers := by
  intro j k he
  have same : (B.packet x).toSupport j = (B.packet x).toSupport k := Subtype.ext he
  let c := (B.packet x).toSupport j
  let V := (B.group x).model c.val
  have : V.representation.IsIrreducible := c.val.val.exists_eq.choose_spec.choose
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (B.group x).X)
    V.representation.asModule
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  let F := (Classical.choice (H.model c)).toLinearEquiv
  have hn : F y ≠ 0 := fun h => hy (F.injective (h.trans (map_zero F).symm))
  apply (B.P x).family.addChar_ext
  intro i
  let u : (whole B x).Word := ⟨1,Packet.e i⟩
  have hk := H.selfMap u k
  rw [← same] at hk
  exact smul_left_injective ℂ hn ((H.selfMap u j (F y)).symm.trans (hk (F y)))

/-- The scalar identity holds on every embedding of each summand. -/
theorem WholeModel.scalar (H : R.WholeModel x) (good : B.DistinctGood x) : R.Scalar x := by
  intro p
  rw [good.eq_whole p]
  refine ⟨wholeCounts B x, ⟨H.split, ?_⟩, ?_⟩
  · intro j s
    exact congrArg (B.sign x j.1) (whole_pad (B := B) (x := x) s)
  · intro u j c ι y
    rw [whole_component]
    exact H.selfMap u j.1 (ι y)

theorem WholeModel.alir (H : R.WholeModel x) (good : B.DistinctGood x) (ecr : D.ECR2 x) :
    R.ALIR x := R.alir_of_scalar localIntertwining ecr (H.scalar good)

end Transfers.Operators
end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {G : Index (Quadratic W)} {ψ : G.Param}

/-- Comparisons on single matching pairs and the identity parabolic suffice. -/
theorem isolated_relations (good : (L.table G.extension).DistinctGood (G.key ψ))
    (model : (L.ops G.extension).WholeModel (G.key ψ))
    {Z : (L.table G.extension).Provisional (G.key ψ)} {E : Z.Isolation}
    (ha : E.Assigned) (tests : Z.Comparisons (L.transfer G.extension)) :
    L.Relations G ψ ∧ (L.ops G.extension).Scalar (G.key ψ) := by
  have char := tests.character (L.presents _ _) ha
  exact ⟨⟨char,model.alir good char.2.2⟩, model.scalar good⟩

theorem mixedPlane_relations
    (dual : (L.table none).PairedModels ((oddSO 2).key (mixedPlane W)))
    (model : (L.ops none).WholeModel ((oddSO 2).key (mixedPlane W)))
    {Z : (L.table none).Provisional ((oddSO 2).key (mixedPlane W))} {E : Z.Isolation}
    (ha : E.Assigned) (tests : Z.Comparisons (L.transfer none)) :
    L.Relations (oddSO 2) (mixedPlane W) ∧
    (L.ops none).Scalar ((oddSO 2).key (mixedPlane W)) ∧
    (∀ X : (L.transfer none).Fibre.{u,v,w,i,g,r,o,a,e,j,z} ((oddSO 2).key (mixedPlane W)),
      X.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b} → X.Earlier →
        (L.table none).UnitaryMembers ((oddSO 2).key (mixedPlane W))) := by
  have hg := L.mixedPlane_globalCase dual
  obtain ⟨rel,scalar⟩ := L.isolated_relations hg.2.2 model ha tests
  exact ⟨rel,scalar,fun X hd he => X.unitary_members hg.1 (X.extract rel.1.2.2 he) hd⟩

end LocalSystem
end Langlands.Endoscopy.Classification
