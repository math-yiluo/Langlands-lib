import Langlands.Endoscopy.GenericIntertwining.InducedStep
import Langlands.Representation.Induction.BinaryProductTensor
import Langlands.Representation.Induction.SmoothModuleTransport
import Langlands.Representation.Induction.SingleBlock

/-! # Induction inside a product outer Levi -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Induction

universe uR uG uV

variable {R : Type uR} [CommRing R] {G : Type uG} [Group G] [TopologicalSpace G]
  {V : Type uV} [AddCommGroup V] [Module R V]

/-- The quotient of a group by itself is a point. -/
instance leftQuotient_top_compactSpace : CompactSpace (LeftQuotient (⊤ : Subgroup G)) := by
  let _ : Subsingleton (LeftQuotient (⊤ : Subgroup G)) := ⟨by
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        exact Quotient.sound ((QuotientGroup.rightRel_apply).mpr
          (show x * y⁻¹ ∈ (⊤ : Subgroup G) from trivial))⟩
  infer_instance

variable [IsTopologicalGroup G]

/-- Evaluation at the identity identifies smooth induction from the whole group with
the inducing module. -/
def smoothInducedTopLinearEquiv (σ : Representation R (⊤ : Subgroup G) V) (hσ : IsSmooth σ) :
    SmoothFunctions (⊤ : Subgroup G) σ ≃ₗ[R] V :=
  (smoothInducedTopEquiv (⊤ : Subgroup G) rfl σ
    (σ.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom) (fun _ => rfl)
    (isSmooth_comp _ (continuous_id.subtype_mk _) hσ)).toLinearEquiv

@[simp]
theorem smoothInducedTopLinearEquiv_apply (σ : Representation R (⊤ : Subgroup G) V)
    (hσ : IsSmooth σ) (f : SmoothFunctions (⊤ : Subgroup G) σ) :
    smoothInducedTopLinearEquiv σ hσ f = eval (⊤ : Subgroup G) σ f 1 :=
  rfl

end Langlands.Induction

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General
open scoped TensorProduct

universe u v u₁ u₂ w₁ w₂

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}

/-- The inducing action of the inner parabolic of the outer Levi:
`q ↦ δ^{1/2}(q) A(m(q))`. -/
abbrev Refinement.insideAction (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M) :
    Representation ℂ (S.P.subgroupOf L) A :=
  letI := D.closedLevi.locallyCompactSpace
  inducingRepresentation S.innerSplit (S.closed.preimage continuous_subtype_val)
    ((SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv S.levi_le)).obj A)

theorem Refinement.inside_representation (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M) :
    (S.inside A).representation =
      Induction.smoothInduced (S.P.subgroupOf L) (S.insideAction A) :=
  rfl

theorem Refinement.insideAction_apply (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M)
    (q : S.P.subgroupOf L) (a : A) :
    letI := D.closedLevi.locallyCompactSpace
    S.insideAction A q a =
      ((HaarModulus.closedHalfCharacter (S.N.subgroupOf L)
        (S.closed.preimage continuous_subtype_val) (S.P.subgroupOf L)
        S.innerSplit.le_normalizer q : ℂˣ) : ℂ) •
        A.representation (subgroupOfContinuousEquiv S.levi_le (S.innerSplit.projection q)) a :=
  rfl

/-- A product structure on the outer Levi `L`: under `θ : L ≃ₜ* H₁ × H₂` the inner
parabolic of `L` is `P₁ × P₂`, and the inducing action of the inner parabolic is,
through the carrier isomorphism, the external tensor product of `σ₁` and `σ₂`. -/
structure ProductLevi (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M)
    {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] (θ : L ≃ₜ* H₁ × H₂)
    {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
    {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (σ₁ : Representation ℂ P₁ W₁) (σ₂ : Representation ℂ P₂ W₂) where
  parabolic : ∀ x : L, x ∈ S.P.subgroupOf L ↔ θ x ∈ P₁.prod P₂
  carrier : A ≃ₗ[ℂ] W₁ ⊗[ℂ] W₂
  equivariant : ∀ (q : S.P.subgroupOf L) (a : A),
    Induction.BinaryTensor.inducing P₁ P₂ σ₁ σ₂
        (ClosedSemidirect.transportSubgroupEquiv θ parabolic q) (carrier a) =
      carrier (S.insideAction A q a)

namespace ProductLevi

variable {H₁ : Type u₁} {H₂ : Type u₂} [Group H₁] [Group H₂]
  [TopologicalSpace H₁] [TopologicalSpace H₂]
  [NonarchimedeanGroup H₁] [NonarchimedeanGroup H₂] {θ : L ≃ₜ* H₁ × H₂}
  {P₁ : Subgroup H₁} {P₂ : Subgroup H₂}
  {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂]
  {σ₁ : Representation ℂ P₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
  {S : Refinement D} {A : SmoothRep.{0,u,v} ℂ S.M} (X : ProductLevi S A θ σ₁ σ₂)

/-- The induction from `P₁ × P₂`, pulled back along `θ`, is the induction of `A`
inside the outer Levi: a function `f` on `H₁ × H₂` goes to `l ↦ carrier⁻¹ (f (θ l))`. -/
def transport :
    Representation.Equiv
      ((Induction.smoothInduced (P₁.prod P₂)
        (Induction.BinaryTensor.inducing P₁ P₂ σ₁ σ₂)).comp θ.toMonoidHom)
      (S.inside A).representation :=
  Induction.transportSmoothInducedEquiv θ
    (ClosedSemidirect.transportSubgroupEquiv θ X.parabolic).toMulEquiv X.carrier
    (fun _ => rfl) X.equivariant

theorem transport_eval
    (f : Induction.SmoothFunctions (P₁.prod P₂) (Induction.BinaryTensor.inducing P₁ P₂ σ₁ σ₂))
    (l : L) :
    (X.transport f).1.1 l =
      X.carrier.symm
        (Induction.eval (P₁.prod P₂) (Induction.BinaryTensor.inducing P₁ P₂ σ₁ σ₂) f (θ l)) :=
  rfl

variable [LocallyCompactSpace H₁] [LocallyCompactSpace H₂]
  [CompactSpace (Induction.LeftQuotient P₁)] [CompactSpace (Induction.LeftQuotient P₂)]

/-- The tensor product of the two factor inductions, pulled back along `θ`, is the
induction of `A` inside the outer Levi. -/
def equiv :
    Representation.Equiv
      ((Induction.BinaryTensor.external (Induction.smoothInduced P₁ σ₁)
        (Induction.smoothInduced P₂ σ₂)).comp θ.toMonoidHom)
      (S.inside A).representation :=
  (Induction.BinaryTensor.pullEquiv (Induction.BinaryTensor.equiv P₁ P₂ σ₁ σ₂)
    θ.toMonoidHom).trans X.transport

theorem equiv_tmul_eval (f₁ : Induction.SmoothFunctions P₁ σ₁)
    (f₂ : Induction.SmoothFunctions P₂ σ₂) (l : L) :
    (X.equiv (f₁ ⊗ₜ[ℂ] f₂)).1.1 l =
      X.carrier.symm (Induction.eval P₁ σ₁ f₁ (θ l).1 ⊗ₜ[ℂ]
        Induction.eval P₂ σ₂ f₂ (θ l).2) :=
  congrArg X.carrier.symm (Induction.BinaryTensor.equiv_tmul_eval P₁ P₂ σ₁ σ₂ f₁ f₂ (θ l))

variable [SecondCountableTopology G]

/-- The sections of a direct induced function, read in the tensor product of the
two factor inductions: `view f x = equiv⁻¹ (slice x f)`. -/
def view : S.direct A →ₗ[ℂ]
    (G → Induction.SmoothFunctions P₁ σ₁ ⊗[ℂ] Induction.SmoothFunctions P₂ σ₂) :=
  LinearMap.pi fun x => X.equiv.symm.toLinearEquiv.toLinearMap ∘ₗ S.slice A x

theorem view_apply (f : S.direct A) (x : G) : X.view f x = X.equiv.symm (S.slice A x f) :=
  rfl

theorem equiv_view (f : S.direct A) (x : G) : X.equiv (X.view f x) = S.slice A x f :=
  X.equiv.apply_symm_apply _

/-- A direct induced function is determined by its views. -/
theorem view_injective : Function.Injective X.view := by
  intro f g h
  replace h := congrFun h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hx := congrArg (fun t => (X.equiv t).1.1 1) (h x)
  simp only [equiv_view, Refinement.slice_one] at hx
  exact hx

/-- An inner intertwiner that is a tensor product `J₁ ⊗ J₂` under the two product
structures acts on views by `J₁ ⊗ J₂`. -/
theorem view_induce {T : Refinement D} {B : SmoothRep.{0,u,v} ℂ T.M}
    {P₁' : Subgroup H₁} {P₂' : Subgroup H₂}
    {W₁' : Type w₁} {W₂' : Type w₂} [AddCommGroup W₁'] [Module ℂ W₁']
    [AddCommGroup W₂'] [Module ℂ W₂']
    {σ₁' : Representation ℂ P₁' W₁'} {σ₂' : Representation ℂ P₂' W₂'}
    (Y : ProductLevi T B θ σ₁' σ₂') [CompactSpace (Induction.LeftQuotient P₁')]
    [CompactSpace (Induction.LeftQuotient P₂')]
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (J₁ : Induction.SmoothFunctions P₁ σ₁ →ₗ[ℂ] Induction.SmoothFunctions P₁' σ₁')
    (J₂ : Induction.SmoothFunctions P₂ σ₂ →ₗ[ℂ] Induction.SmoothFunctions P₂' σ₂')
    (hJ : ∀ t, J (X.equiv t) = Y.equiv (TensorProduct.map J₁ J₂ t))
    (f : S.direct A) (x : G) :
    Y.view (Refinement.induce J f) x = TensorProduct.map J₁ J₂ (X.view f x) := by
  have h := hJ (X.view f x)
  rw [X.equiv_view] at h
  change Y.equiv.symm (T.slice B x (Refinement.induce J f)) = _
  rw [Refinement.slice_induce, h]
  exact Y.equiv.symm_apply_apply _

end ProductLevi

end Langlands.Endoscopy.GenericIntertwining
