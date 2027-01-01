import Langlands.Endoscopy.Classification.LocalReferenceTensor
import Langlands.Endoscopy.Classification.LocalReferenceSymmetry
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! Averaging connected factor tests and projecting the ordered stable class. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a t d

namespace TransferCoordinate
variable (A : TransferCoordinate.{t,t,d})

abbrev topGroup := A.F.aut (A.F.top A.e)

structure TopProjection : Prop where
  finite : Finite A.topGroup
  full : A.F.fixed (A.F.top A.e) ≤ A.projected

theorem topProjection [Finite A.topGroup] (p : A.LocalProjection)
    (s : A.RestrictionSymmetry) : A.TopProjection :=
  ⟨inferInstance, (A.projected_eq_fixed p s).ge⟩

namespace TopProjection
variable {A} (H : A.TopProjection)

def project : A.stable.Q →ₗ[ℂ] A.stable.Q :=
  letI := H.finite
  GeometricTransfer.average A.topGroup

theorem mem (x : A.stable.Q) : H.project x ∈ A.projected :=
  letI := H.finite
  H.full (fun σ hσ => GeometricTransfer.average_fixed A.topGroup σ hσ x)

theorem fix {x : A.stable.Q} (hx : x ∈ A.projected) : H.project x = x :=
  letI := H.finite
  GeometricTransfer.average_eq_self A.topGroup (A.fixed hx)

theorem orbit (σ : A.topGroup) (x : A.stable.Q) : H.project (σ.val x) = H.project x :=
  letI := H.finite
  GeometricTransfer.average_action A.topGroup σ.val σ.property x

theorem read (L : A.stable.Q →ₗ[ℂ] ℂ) (x : A.stable.Q)
    (h : ∀ σ : A.topGroup, L (σ.val x) = L x) : L (H.project x) = L x := by
  let _ := H.finite
  let _ := Fintype.ofFinite A.topGroup
  have hn : (Fintype.card A.topGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc (σ : A.topGroup) : L (σ.val.toLinearMap x) = L x := h σ
  simp only [project, GeometricTransfer.average, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ hn (L x)

end TopProjection

variable {X : Type g} [TopologicalSpace X]

/-- Realizations of the individual top automorphisms on connected points.
Only the action on classes needs to respect composition. -/
structure TestAction (q : SchwartzBruhat X →ₗ[ℂ] A.stable.Q) where
  proj : A.TopProjection
  move : A.topGroup → X ≃ₜ X
  act : ∀ σ f, q (pullback (move σ) f) = σ.val (q f)

namespace TestAction
variable {A} {q : SchwartzBruhat X →ₗ[ℂ] A.stable.Q} (P : A.TestAction q)

abbrev change (σ : A.topGroup) := pullback (P.move σ)

def mean (f : SchwartzBruhat X) : SchwartzBruhat X :=
  letI := P.proj.finite
  letI := Fintype.ofFinite A.topGroup
  (Fintype.card A.topGroup : ℂ)⁻¹ • ∑ σ : A.topGroup, P.change σ f

theorem mem (f : SchwartzBruhat X) : q (P.mean f) ∈ A.projected := by
  let _ := P.proj.finite
  let _ := Fintype.ofFinite A.topGroup
  have e : q (P.mean f) = P.proj.project (q f) := by
    simp only [mean, change, map_smul, map_sum, P.act, TopProjection.project,
      GeometricTransfer.average, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  exact e.symm ▸ P.proj.mem (q f)

theorem preserve {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : SchwartzBruhat X →ₗ[ℂ] V) (f : SchwartzBruhat X)
    (h : ∀ σ, L (P.change σ f) = L f) : L (P.mean f) = L f := by
  let _ := P.proj.finite
  let _ := Fintype.ofFinite A.topGroup
  have hn : (Fintype.card A.topGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, map_smul, map_sum, h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn]

theorem mean_pullback {Y : Type g} [TopologicalSpace Y] {B : TransferCoordinate.{t,t,d}}
    {r : SchwartzBruhat Y →ₗ[ℂ] B.stable.Q} (N : B.TestAction r) (e : Y ≃ₜ X)
    (b : A.topGroup ≃ B.topGroup) (comm : ∀ α y, P.move α (e y) = e (N.move (b α) y))
    (f : SchwartzBruhat X) : N.mean (pullback e f) = pullback e (P.mean f) := by
  let _ := P.proj.finite
  let _ := N.proj.finite
  let _ := Fintype.ofFinite A.topGroup
  let _ := Fintype.ofFinite B.topGroup
  simp only [mean, map_smul, map_sum, Fintype.card_congr b]
  congr 1
  symm
  apply Fintype.sum_equiv b
  intro α
  apply Subtype.ext
  funext y
  exact congrArg f.val (comm α y)

end TestAction
end TransferCoordinate

namespace Orbital.Charts.ReferenceData
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : Packet.A (B.P x).I}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {C : Charts k D (D.choice x s)}
    (R : C.ReferenceData.{u,v,w,i,g,r,o,a,t,d})

abbrev positive : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X →ₗ[ℂ] R.left.stable.Q :=
  R.left.stable.classOf.comp R.pos.tests.symm.toLinearMap

abbrev negative : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X →ₗ[ℂ] R.right.stable.Q :=
  R.right.stable.classOf.comp R.neg.tests.symm.toLinearMap

abbrev pureClass (f : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X)
    (g : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X) :=
  R.productClass (SchwartzBruhat.tensor f g)

variable (P : R.left.TestAction R.positive)
    (N : R.right.TestAction R.negative)

def averaged (H : R.ambient.TopProjection) := H.project.comp R.productClass

theorem covers (H : R.ambient.TopProjection) : R.ambient.projected ≤ LinearMap.range (R.averaged H) := by
  intro y hy
  obtain ⟨t,rfl⟩ := R.onto y
  exact ⟨t,H.fix hy⟩

/-- Each single factor motion lifts to an ambient automorphism on the
ordered stable class. -/
structure Independent (P : R.left.TestAction R.positive)
    (N : R.right.TestAction R.negative) : Prop where
  pos : ∀ α, ∃ σ : R.ambient.topGroup, ∀ f g,
    R.pureClass (P.change α f) g = σ.val (R.pureClass f g)
  neg : ∀ β, ∃ σ : R.ambient.topGroup, ∀ f g,
    R.pureClass f (N.change β g) = σ.val (R.pureClass f g)

/-- At a particular tensor all ambient images come from factor motions. -/
def Separate (P : R.left.TestAction R.positive) (N : R.right.TestAction R.negative)
    (f : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X)
    (g : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X) : Prop :=
  ∀ σ : R.ambient.topGroup, ∃ α β,
    σ.val (R.pureClass f g) = R.pureClass (P.change α f) (N.change β g)

theorem replace_factors (H : R.ambient.TopProjection) (h : R.Independent P N)
    (f : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X)
    (g : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X) :
    H.project (R.pureClass (P.mean f) (N.mean g)) = H.project (R.pureClass f g) := by
  refine Eq.trans (P.preserve ((R.averaged H).comp
    (SchwartzBruhat.tensorBilinear.flip (N.mean g))) f ?_) ?_
  · intro α
    obtain ⟨σ,e⟩ := h.pos α
    exact (congrArg H.project (e f (N.mean g))).trans (H.orbit σ _)
  · refine N.preserve ((R.averaged H).comp (SchwartzBruhat.tensorBilinear f)) g ?_
    intro β
    obtain ⟨σ,e⟩ := h.neg β
    exact (congrArg H.project (e f g)).trans (H.orbit σ _)

variable [CharZero k]

theorem averaged_product (ep : B.TrivialEndpoint) (H : R.ambient.TopProjection)
    (h : R.Independent P N) (f : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X)
    (g : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X)
    (sep : R.Separate P N (P.mean f) (N.mean g)) :
    R.averaged H (SchwartzBruhat.tensor f g) ∈ (R.chart ep).ProductClasses := by
  change H.project (R.pureClass f g) ∈ _
  rw [← R.replace_factors P N H h]
  have hp := P.mem f
  have hn := N.mem g
  refine ⟨⟨_,hp,_,hn,fun δ => ?_⟩, H.mem _⟩
  refine (R.projected_reading ep (H.mem _) δ).trans
    ((H.read (R.stableReading δ) _ ?_).trans (R.tensor_value (P.mean f) (N.mean g) δ))
  intro σ
  obtain ⟨α,β,e⟩ := sep σ
  rw [e]
  refine (R.tensor_value _ _ δ).trans (Eq.trans ?_ (R.tensor_value _ _ δ).symm)
  exact congrArg₂ (· * ·)
    (congrArg (R.pos.principal.read δ) ((P.act α _).trans (R.left.fixed hp _ α.property)))
    (congrArg (R.neg.principal.read δ) ((N.act β _).trans (R.right.fixed hn _ β.property)))

theorem rectangular (ep : B.TrivialEndpoint) (H : R.ambient.TopProjection)
    (h : R.Independent P N) (sep : ∀ f g, R.Separate P N f g) :
    (R.chart ep).ProductTests :=
  Or.inl ⟨R.averaged H, R.covers H, fun f g => R.averaged_product P N ep H h f g (sep _ _)⟩

/-- The exchange need only preserve the separated form on the diagonal.
Mixed tensors are controlled by the interchange on the stable quotient. -/
theorem exchange (ep : B.TrivialEndpoint) (H : R.ambient.TopProjection)
    (h : R.Independent P N)
    (e : (connected (B.group (D.choice x s).neg.key)).X ≃ₜ
      (connected (B.group (D.choice x s).pos.key)).X)
    (b : R.left.topGroup ≃ R.right.topGroup)
    (comm : ∀ α y, P.move α (e y) = e (N.move (b α) y))
    (τ : R.ambient.topGroup)
    (swap : ∀ f g, τ.val (R.pureClass f (pullback e g)) = R.pureClass g (pullback e f))
    (sep : ∀ f, R.Separate P N f (pullback e f)) : (R.chart ep).ProductTests := by
  let X := (connected (B.group (D.choice x s).pos.key)).X
  let E := pullback ((Homeomorph.refl X).prodCongr e)
  let L := (R.averaged H).comp E.toLinearMap
  have pure (f g : SchwartzBruhat X) :
      L (SchwartzBruhat.tensor f g) = H.project (R.pureClass f (pullback e g)) := by
    have ht : E (SchwartzBruhat.tensor f g) = SchwartzBruhat.tensor f (pullback e g) := by
      apply Subtype.ext
      rfl
    exact congrArg (R.averaged H) ht
  refine Or.inr ⟨L,τ.val,?_,τ.property,?_,?_⟩
  · intro q hq
    obtain ⟨t,rfl⟩ := R.covers H hq
    exact ⟨E.symm t,congrArg (R.averaged H) (E.apply_symm_apply t)⟩
  · intro f g
    refine (congrArg τ.val (pure f g)).trans (Eq.trans ?_ (pure g f).symm)
    refine (R.ambient.fixed (H.mem _) τ.val τ.property).trans ?_
    exact (H.orbit τ _).symm.trans (congrArg H.project (swap f g))
  · intro f
    refine (congrArg (fun z : R.ambient.stable.Q => z ∈ (R.chart ep).ProductClasses)
      (pure f f)).mpr ?_
    refine R.averaged_product P N ep H h f (pullback e f) ?_
    exact (congrArg (R.Separate P N (P.mean f)) (P.mean_pullback N e b comm f)).mpr (sep _)

end Orbital.Charts.ReferenceData
end Langlands.Endoscopy.Classification.PacketTable
