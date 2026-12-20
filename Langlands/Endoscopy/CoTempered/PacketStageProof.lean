import Langlands.Endoscopy.CoTempered.PacketStage
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Representation.Plancherel.NormalizedProductInduction
import Langlands.Representation.Tensor.Finite
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Proof of the packet realization of a stage of the maximal reduction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open scoped Classical

universe u v w i g r o a

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K}

/-- The inflated Levi representation is smooth: the general linear factors and
the residual factor are smooth, and inflation is continuous. -/
theorem smooth_inducing (R : D.Operators) (p : B.Presentation x) (c : p.Class) :
    IsSmooth ((R.linear.inducing p c).comp (R.model p).project) :=
  Langlands.isSmooth_comp (R.model p).project (R.model p).contProject
    (Plancherel.isSmooth_binaryExternal
      (SmoothRep.of _ (FiniteTensor.isSmooth_external _ fun j =>
        ((R.linear.group (B.C.dim (p.gl j))).model (R.linear.rep (p.gl j))).isSmooth))
      ((B.group p.residual).model c.val))

/-- An action exists under the normalization and multiplicativity hypotheses. -/
theorem nonempty_action (R : D.Operators) (p : B.Presentation x) (h : Normalized R p) :
    Nonempty (Action R p) := by
  choose hU hT hE using h
  choose T hN hC using hT
  exact ⟨{ smooth := smooth_inducing R p
           act := fun c => PacketTable.Transfers.Operators.action (hU c) (hN c) (hC c) (hE c)
           agree := fun c z => PacketTable.Transfers.Operators.selfMap_eq_pairedOp R p c z }⟩

variable {A : PacketCoordinates B} {R : D.Operators} {p : B.Presentation x} {N : p.Counts}
    {L : A.Row p.residual} {M : A.Row x} {T : Action R p} (J : LiftData L M T)
    (H : BlockData A p) (S : R.Splitting p N)

/-- The residual, permutation and reflection generators of the stage are those
of the finite normalizer, which generate it. -/
theorem stage_generated : (J.stage N H S).Generated := by
  have e1 : Set.range (J.stage N H S).res = Set.range p.residualGen := by
    ext n
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Multiplicative.toAdd a, rfl⟩
  have e2 : Set.range (J.stage N H S).perm = Set.range p.permGen := by
    ext n
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨σ.val, σ.property⟩, rfl⟩
  have e3 : Set.range (J.stage N H S).refl = Set.range p.reflGen := rfl
  unfold Presentation.Generated
  rw [e1, e2, e3]
  exact p.closure_generators

/-- At a residual generator the raw factor is the inverse shift of the section
values, once the normalized operator of the unit Weyl element is the identity. -/
theorem raw_residualGen (hU : ∀ c, R.NormalizedUnit p c) (c : p.Class)
    (b : (B.P p.residual).family.Full) (f : (T.ind c).Sec) (g : (B.group x).X) :
    J.raw c (p.residualGen (Multiplicative.ofAdd b)) f g =
      (T.ind c).levi.representation (J.shift b)⁻¹ (f.1.1 g) :=
  congrArg ((T.ind c).levi.representation (J.shift b)⁻¹) (hU c f g)

/-- At a residual generator the shifted extension is the residual pairing times
the shift, given the extension formula at the unit Weyl element. -/
theorem extension_residualGen (hS : ResidualScalars R p) (d : (B.packet p.residual).Occ)
    (b : (B.P p.residual).family.Full)
    (v : (T.ind ((B.packet p.residual).toSupport d)).levi) :
    J.extension ((B.packet p.residual).toSupport d) (p.residualGen (Multiplicative.ofAdd b)) v =
      (B.packet p.residual).pairing d b •
        (T.ind ((B.packet p.residual).toSupport d)).levi.representation (J.shift b) v :=
  hS d b _

/-- The residual data of the stage: the involution of `LiftData`, with the raw
and extension factors at residual generators computed by `raw_residualGen` and
`extension_residualGen`. -/
def stageResidual (hU : ∀ c, R.NormalizedUnit p c) (hS : ResidualScalars R p) :
    (J.stage N H S).Residual where
  epsilon _ := J.epsilon
  square _ := J.square
  outside _ := J.outside
  standard _ b f g := raw_residualGen J hU _ b f g
  extend d b v := extension_residualGen J hS d b v

/-- With at most one block the only block permutation is the identity. -/
theorem stage_perm (ht : p.t ≤ 1) (σ) : (J.stage N H S).perm σ = 1 := by
  have h1 : (⟨σ.val, σ.property⟩ : p.blockStabilizer) = 1 :=
    Subtype.ext (Equiv.ext fun j => Fin.ext (by omega))
  change p.permGen ⟨σ.val, σ.property⟩ = 1
  rw [h1, map_one]

/-- The identity change of coordinates between the stage and the packet data,
with word map `p.word`. -/
def stageModel : TowerModel R p N S (J.stage N H S) where
  length := rfl
  group := ContinuousMulEquiv.refl _
  source := Equiv.refl _
  occ := Equiv.refl _
  inducing _ := rfl
  residual := AddEquiv.refl _
  ambient := AddEquiv.refl _
  lower _ _ := rfl
  upper _ _ := rfl
  restrict s := p.blockInclusion.inclusion_mkQ s
  word := p.word
  component z := by
    change Multiplicative.toAdd (p.componentHom (p.word z)) = _
    rw [p.componentHom_word]
    rfl
  models j := ⟨Representation.Equiv.refl _, rfl, fun z f =>
    (LinearMap.congr_fun (T.agree _ z) f).symm⟩

/-- With one block the flip of all blocks is the reflection of that block. -/
theorem word_flipAll (ht : p.t = 1) (j : Fin p.t) : p.word p.flipAll = p.reflGen j := by
  refine Prod.ext ?_ (PacketTable.Presentation.Weyl.ext ?_ rfl)
  · simp [PacketTable.Presentation.word, PacketTable.Presentation.flipAll,
      PacketTable.Presentation.reflGen]
  · funext k
    have hk : k = j := Fin.ext (by omega)
    subst hk
    simp [PacketTable.Presentation.word, PacketTable.Presentation.flipAll,
      PacketTable.Presentation.reflGen]

end PacketCoordinates

open PacketCoordinates

/-- AGIKMS §§1.10 and 6.2: under `Normalized`, the paired self-intertwiners give
an action, and every stage built from it on packet support has the stated properties. -/
theorem packetStage : PacketStageStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p hN
  refine ⟨nonempty_action R p hN, ?_⟩
  intro A L M T J H N S
  exact ⟨stage_generated J H S, fun hS => ⟨stageResidual J H S (fun c => (hN c).1) hS⟩,
    stage_perm J H S, ⟨stageModel J H S, rfl, fun ht j => word_flipAll ht j⟩⟩

end Langlands.Endoscopy.CoTempered
