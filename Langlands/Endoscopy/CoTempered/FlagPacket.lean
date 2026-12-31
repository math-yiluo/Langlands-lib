import Langlands.Endoscopy.CoTempered.FlagSorted
import Langlands.Endoscopy.CoTempered.FlagSelected
import Langlands.Endoscopy.CoTempered.StarBlockModelProof
import Langlands.Endoscopy.UntwistedGL.IdentityProof

/-! # Reading the two inducing identifications in packet coordinates -/

open scoped TensorProduct Classical
noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Mixed

universe u g r i o t v k a j l z
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 100000

namespace PacketSeries
variable {V : Type t} [Group V] [TopologicalSpace V]
  (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  (T : StarKeyData X (L.table G.extension) p)
  (Y : Index (Quadratic V)) (ψ₁ : Y.Param)
  {A : SortedModel X} {Q : Parabolic X.G} (C : A.Refined Q)
  {U : OpenSubgroup X.G} (F : WeylDiagram.{g,max g r} U)

/-- Packet coordinates for a given Weyl diagram. The two long columns,
sorted family and maximal family are retained throughout. -/
structure Realization where
  M : Model (L.table G.extension) p.residual X.ambient.group
    ((L.transfer Y.extension).gl (Y.key ψ₁)).glGroup ((L.transfer Y.extension).gl (Y.key ψ₁)).rep
  model : IsBlockModel (L.ops G.extension) p T.one T.j M
  S : Standard (L.transfer Y.extension) (Y.key ψ₁)
  maximal : LeviCoordinates (F.I.family 0) (F.I.modelLift F.w)
    (PairedExtension.levi (L.table G.extension) p.residual ((L.transfer Y.extension).gl (Y.key ψ₁)).rep
      (selected T)) M.w
  value : ∀ f (k : U), maximal.value ((F.maximal 0 f).1.1 k.val) =
    ((M.op (selected T)).normalized (maximal.source f)).1.1 k.val
  charts : SortedModel.Refined.Charts C F.P₂ F.w₂
  factors : charts.Factors (F.sorted 0)

namespace Realization
variable {L T Y ψ₁ C F} (R : Realization L T Y ψ₁ C F)
  {paired : X.I.act.IntertwiningMap X.I.act}
  (b : Binary (T := T) paired R.M)

/-- Use the given maximal normalized integral and the actual sorted
operator, in their respective packet charts. -/
def refined : RefinedCompact L T paired Y ψ₁ C where
  decomp := R.charts.decomposition _ R.factors
  U := U
  F := F
  M := R.M
  S := R.S
  fine := R.charts.fine
  target := R.charts.target
  maximal := R.maximal
  topZero := R.charts.topZero _ R.factors
  maxZero := F.I.normalized_of_compact F.w R.maximal (R.M.op (selected T)) (F.maximal 0) R.value
  binary := b.binary
  packet := b.packet

/-- Pull the actual packet extension back to the inducing representation. -/
def outer : (F.w.act (F.I.family 0)).Equiv (F.I.family 0) :=
  R.maximal.pull (R.M.op (selected T)).extension

/-- The two identifications of the refined compact model come from the
fine sorted map and the pulled back maximal extension. -/
theorem identify (φ : (F.w₂.act (F.P₂.family 0)).Equiv (F.P₂.family 0))
    (h : R.charts.InnerTest φ) :
    (R.refined b).identification = F.identify (F.P₂.identify F.w₂ φ) (F.I.identify F.w R.outer) := by
  rw [← R.charts.identification φ h]
  rfl

variable (packet : L.PacketInput G) (hy : Y.extension = G.extension)
  (block : BlockImage (L.table G.extension) (p.gl T.j) Y hy ψ₁)
  (free : ((L.table G.extension).packet p.residual).MultiplicityFree)
  (reflection : ReflectionIdentity (L.transfer Y.extension) (Y.key ψ₁) R.M)

include packet block free reflection in
/-- The formula at the maximal Levi for the chosen support is the
standard GL extension on the first factor and the identity on the second. -/
theorem outer_value (v : F.I.A) :
    R.maximal.value (R.outer v) =
      TensorProduct.map ((L.transfer Y.extension).gl (Y.key ψ₁)).extension.toLinearMap
        LinearMap.id (R.maximal.value v) := by
  have form : Formulas (L.transfer G.extension) p.residual X.ambient.group
      (L.transfer Y.extension) (Y.key ψ₁) := by
    have he : X.ambient.group = (L.table G.extension).group (G.key ψ) :=
      congrArg StarMember.group T.ambient
    rw [he]
    exact pairedExtension L G ψ packet p T.j T.one Y hy ψ₁ block
  have hw : weight (L.table G.extension) p.residual (selected T) ≠ 0 := by
    unfold weight
    rw [Finset.sum_eq_single T.inducingOcc, ite_eq_left rfl]
    · exact (AddChar.val_isUnit _ _).ne_zero
    · intro c _ hc
      exact ite_eq_right (fun eq => hc (free (congrArg Subtype.val eq)))
    · simp
  have he := (((form T.inducingOcc hw).2 R.M R.S reflection).1).1
  exact (R.maximal.pull_apply (R.M.op (selected T)).extension v).trans
    (LinearMap.congr_fun he (R.maximal.value v))

include packet block free reflection in
theorem outer_chart (u : R.S.V) (y : ((L.table G.extension).group p.residual).model (selected T).val) :
    R.outer (R.maximal.value.symm (R.S.q u ⊗ₜ[ℂ] y)) =
      R.maximal.value.symm (R.S.q (R.S.T.op u) ⊗ₜ[ℂ] y) := by
  apply R.maximal.value.injective
  rw [R.outer_value packet hy block free reflection, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  exact congrArg (fun v => v ⊗ₜ[ℂ] y) (R.S.chart u)

/-- The linear equivalence for the first tensor coordinate. -/
def twist : R.S.V ≃ₗ[ℂ] R.S.V :=
  LinearEquiv.ofBijective R.S.T.op.toLinearMap ⟨R.S.square.injective, R.S.square.surjective⟩

variable {Λ : Type l} {S₀ : StandardModules.{g,max g r,l} Λ}
  {N : p.Counts} {y : N.Occ} (m : StarMarked (L.ops G.extension) S₀ T N y)
  (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
    (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)

/-- The marking determines the binary coordinates for this block model. -/
def atMark (m : StarMarked (L.ops G.extension) S₀ T N y)
    (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
      (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap) :
    Binary (T := T) paired R.M :=
  (marked m paired op R.M starBlockModel R.model).some

include m op in
theorem marked_maps : StarAt (L.ops G.extension) p N y T (R.refined b).maps := by
  have h := m.models.binary
  rw [m.inducing] at h
  obtain ⟨hs, he⟩ := h
  exact ⟨m.inducing, m.ambient, hs, he, op⟩

variable {ρ : Λ} {H : HNTRealization X S₀ ρ} {middle : StarMiddle H}
    {C₀ : middle.model.Refined Q} (D : Realization L T Y ψ₁ C₀ F)
    {B : ∀ s, (F.compact.fiber s).Bottom}

set_option quotPrecheck false
local notation "E₀" => D.refined (D.atMark m op)

include m op in
/-- Transport the unit equation on the original diagram to the actual
marked packet operator. The bottom family is unchanged. -/
theorem packetEquation (φ : (F.w₂.act (F.P₂.family 0)).Equiv (F.P₂.family 0))
    (ht : D.charts.InnerTest φ)
    (h : F.UnitEquation B X.factors.ratio
      (F.identify (F.P₂.identify F.w₂ φ) (F.I.identify F.w D.outer)))
    (image : (E₀).maps.SelectedImageInputs (E₀).column)
    (models : ∀ p ∈ D.factors.pieces, UntwistedGL.EqualModel.{u,z,g,max g r} p.op)
    (even : Even X.b → (E₀).decomp.mid = 1)
    (odd : ¬ Even X.b → ∀ x, (E₀).decomp.mid (middle.ι x) = X.residualValue • middle.ι x) :
    StarAt (L.ops G.extension) p N y T (E₀).maps ∧ Function.Bijective paired ∧
      (E₀).maps.Specialization ∧ ((E₀).maps.Acts ↔ X.Equation) ∧
      (X.Equation → StarTest (E₀).maps) ∧
      ClassicalConclusion (E₀).maps F.compact.charts B (E₀).identification := by
  have hE : F.UnitEquation B X.factors.ratio (E₀).identification := by
    rw [D.identify _ φ ht]
    exact h
  exact ⟨D.marked_maps _ m op, (E₀).selected hE image
    (fun p hp => (models p hp).selfMap UntwistedGL.identity.{u,z}.1) even odd⟩

end Realization
end PacketSeries
end Langlands.Endoscopy.CoTempered.MainDiagram
