import Langlands.Endoscopy.CoTempered.StarMixed
import Langlands.Endoscopy.CoTempered.MarkedMixedProof
import Langlands.Endoscopy.CoTempered.MixedSpecializationProof
import Langlands.Endoscopy.CoTempered.ResidualDualityProof
import Langlands.Endoscopy.CoTempered.OneBlockProof
import Langlands.Endoscopy.UntwistedGL.IdentityProof
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof

/-! # Applying the mixed diagram to the packet operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MainDiagram PairedExtension
open scoped Classical

universe u g r i o t v k a l z j m n

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 100000

private theorem support_weight_ne {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K)
    (free : (B.packet x).MultiplicityFree) (d : (B.packet x).Occ) :
    weight B x ((B.packet x).toSupport d) ≠ 0 := by
  unfold weight
  rw [Finset.sum_eq_single d, ite_eq_left rfl]
  · exact (AddChar.val_isUnit _ _).ne_zero
  · intro c _ h
    exact ite_eq_right (fun eq => h (free (congrArg Subtype.val eq)))
  · simp

private theorem injective_of_models {a b : StarMember.{g,r,i,o}} (eq : a = b)
    {I : Inducing.{g,r} a.group.X} {J : Inducing.{g,r} b.group.X} (ind : HEq I J)
    {f : I.act.IntertwiningMap I.act} {h : J.act.IntertwiningMap J.act}
    (op : HEq f h) (inj : Function.Injective h) : Function.Injective f := by
  subst b
  cases eq_of_heq ind
  cases eq_of_heq op
  exact inj

/-- Transport the packet action through the binary Levi model. -/
private theorem mixed_injective {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (R : D.Operators)
    {x : Key K} {p : B.Presentation x} {N : p.Counts} {y : N.Occ}
    {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p} {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ} (M : StarMarked R S T N y)
    (paired : X.I.act.IntertwiningMap X.I.act)
    (op : HEq paired (R.blockOp p T.one T.j p.flipAll ((B.packet p.residual).toSupport y.1)).selfMap)
    (norm : PacketCoordinates.Normalized R p) : Function.Injective paired := by
  let c := (B.packet p.residual).toSupport y.1
  obtain ⟨unit, ⟨Z, mul, comp⟩, ext⟩ := norm c
  have inj := (PacketTable.Transfers.Operators.selfMap_bijective unit mul comp ext p.flipAll).1
  have model := M.models.binary
  rw [M.inducing] at model
  obtain ⟨smooth, hI⟩ := model
  let J := PairedExtension.ind (R.blockModel p T.one T.j) (R.blockRep p T.j c) smooth
  let A := (R.blockOp p T.one T.j p.flipAll c).selfMap
  apply injective_of_models (J := J) (h := A) T.ambient hI op
  let F := R.blockInd p T.one T.j c
  have eq := (oneBlock R p T.one T.j p.flipAll c).2.2
  intro x y h
  obtain ⟨v,rfl⟩ := F.surjective x
  obtain ⟨w,rfl⟩ := F.surjective y
  exact congrArg F (inj (F.injective ((eq v).symm.trans (h.trans (eq w)))))

theorem starMixed : StarMixedStatement.{u,g,r,i,o,t,v,k,a,l,z,j,m,n} := by
  intro product V _ _ L K x p X T Λ S N y M paired packet op norm free data
  have inj := mixed_injective _ M paired op norm
  have hw := support_weight_ne (L.table K) p.residual free T.inducingOcc
  have hs := completeReducibility X.factors.F X.factors.E X.factors.n
  have dual := residualDuality T (hs.2 _) (hs.1 _) M.ordinary.key M.ordinary.coord M.ordinary.φ
    M.ordinary.parameter _ M.ordinary.decomposes
  cases x with
  | mk G eq ψ =>
    subst K
    let := X.nonarchimedean
    obtain ⟨count, Y, ψ₁, middle, Q, C, E, inputs, models, even, odd, opp, jac, P, w, _, _, J,
      R, src, closed, flags, factors, ⟨hy, block⟩, reflection, U, _, _, q₀, ⟨slices⟩⟩ := data
    have maximal : Function.Injective (E.F.maximal 0) := by
      rw [E.maxZero]
      apply (E.F.I.normalized_injective E.F.w E.maximal _).mpr
      intro f g h
      obtain ⟨v,rfl⟩ := E.binary.surjective f
      obtain ⟨w,rfl⟩ := E.binary.surjective g
      have hpair : E.M.paired (inducingClass L T) (E.binary v) =
          E.M.paired (inducingClass L T) (E.binary w) :=
        congrArg (E.M.atMaximal (inducingClass L T)) h
      rw [← E.packet, ← E.packet] at hpair
      exact congrArg E.binary (inj (E.binary.injective hpair))
    have trivial : ∀ h ∈ E.decomp.pieces, h.op.selfMap = 1 :=
      fun h mem => (models h mem).selfMap UntwistedGL.identity.{u,z}.1
    let := J.left.measure_finite
    let := J.left.measure_positive
    have eval : ∀ f, R.target (E.F.left.reorder 0 f) = J.scalar • J.left.weyl (E.fine f) := by
      intro f
      rw [← src]
      exact R.left f
    let column := RefinedCompact.marked middle E trivial even odd opp jac J.left.measure
      J.left.weyl R.target closed flags J.left.realizes J.nonzero eval factors
    have result := markedMixed mixedSpecialization product L G ψ packet p T paired Y ψ₁
      middle E dual (inputs maximal) trivial even odd opp jac J R src closed flags factors
      hy block hw reflection q₀ slices
    exact ⟨column, result.2.2.1⟩

end Langlands.Endoscopy.CoTempered
