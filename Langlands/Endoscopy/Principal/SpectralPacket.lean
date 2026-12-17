import Langlands.Endoscopy.EmbeddingVariationStatement
import Langlands.Representation.RealReductive.Representation

/-! # The parameter change and restriction of packet twisting to stable members -/

open SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Principal

universe l w h v i u r d

section Parameters
variable {L : Type l} [Group L] [TopologicalSpace L]
  {W : Type w} [Group W] [TopologicalSpace W]
  {J : Type v} [Group J] [TopologicalSpace J] {g : W →* MulAut J}

/-- Boundedness on the Weil factor, for an admissible parameter with specified
inclusion of that factor into the local Langlands group. -/
def WeilBounded (ι : W →* L) (p : L →ₜ* (J ⋊[g] W)) : Prop :=
  IsCompact (closure (Set.range fun s => (p (ι s)).left))

/-- Central twist on representatives, along the projection to the Weil group. -/
def IsParameterTwist (pr : L →* W) (α : W → Subgroup.center J)
    (p p' : L →ₜ* (J ⋊[g] W)) : Prop :=
  (∀ x, (p x).right = pr x) ∧ ∀ x, p' x = inl (α (pr x) : J) * p x

/-- Simultaneous conjugacy by a dual group element. -/
def DualConjugate (p p' : L →ₜ* (J ⋊[g] W)) : Prop :=
  ∃ j : J, ∀ x, p' x = inl j * p x * (inl j)⁻¹
end Parameters

/-- Comparison on the two composites with a tempered endoscopic parameter.
Conjugacy, inverse, equivariance modulo conjugacy and the scope of boundedness
are made explicit. -/
def ParameterTwistStatement : Prop :=
  ∀ {L : Type l} [Group L] [TopologicalSpace L]
    {W : Type w} [Group W] [TopologicalSpace W]
    (ι : W →* L) (pr : L →* W), (∀ s, pr (ι s) = s) →
    ∀ {H : Type h} [Group H] [TopologicalSpace H] (h : W →* MulAut H)
      (ψ : L →ₜ* (H ⋊[h] W)), (∀ x, (ψ x).right = pr x) → WeilBounded ι ψ →
    ∀ {J : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
      (g : W →* MulAut J) (θJ : MulAut J), (∀ s t, θJ (g s t) = g s (θJ t)) →
    ∀ (α : W → Subgroup.center J) (ξ ξ' : (H ⋊[h] W) →ₜ* (J ⋊[g] W)),
      (∀ y, (ξ y).right = y.right) → (∀ y, ξ' y = inl (α y.right : J) * ξ y) →
      (∃ z : Subgroup.center J, ∀ s, (α s : J)⁻¹ * θJ (α s) = (z : J)⁻¹ * g s z) →
      let p := ξ.comp ψ
      let p' := ξ'.comp ψ
      IsParameterTwist pr α p p' ∧ IsParameterTwist pr α⁻¹ p' p ∧
      (∀ r r' : L →ₜ* (J ⋊[g] W), IsParameterTwist pr α r r' →
        (DualConjugate p r ↔ DualConjugate p' r')) ∧
      (∃ z : Subgroup.center J, ∀ x, θJ (p' x).left =
        (z : J)⁻¹ * ((α (pr x) : J) * θJ (p x).left) * g (pr x) z) ∧
      (IsCompact (closure (Set.range fun s => (α s : J))) →
        (WeilBounded ι p ↔ WeilBounded ι p'))

section Classes
variable {G : Type u} [Group G] [TopologicalSpace G]
  {I : Type i} (π : I → HilbertRepresentation.{u,r} G)

/-- Tensor product with a scalar character, up to bounded equivalence. -/
def IsScalarTwist (χ : G →* ℂˣ) (P Q : HilbertRepresentation.{u,r} G) : Prop :=
  ∃ e : P.Space ≃L[ℂ] Q.Space, ∀ g x, Q.action g (e x) = (χ g : ℂ) • e (P.action g x)

/-- The class of `P` is the pullback of that of `Q`. -/
def IsThetaPullback (θ : MulAut G) (P Q : HilbertRepresentation.{u,r} G) : Prop :=
  ∃ U : P.Space ≃L[ℂ] Q.Space, ∀ g x, U (P.action g x) = Q.action (θ g) (U x)

def TwistStable (θ : MulAut G) (P : HilbertRepresentation.{u,r} G) : Prop :=
  IsThetaPullback θ P P

abbrev StableMembers (θ : MulAut G) (S : Set I) := {i : I // i ∈ S ∧ TwistStable θ (π i)}

/-- Packet compatibility at a pair of parameters. Both membership implications
are inputs. Neither a choice of correspondence nor any extension is specified. -/
def PacketTwistInput {L : Type l} [Group L] [TopologicalSpace L]
    {W : Type w} [Group W] [TopologicalSpace W]
    {J : Type v} [Group J] [TopologicalSpace J] {g : W →* MulAut J}
    (pr : L →* W) (α : W → Subgroup.center J) (χ : G →* ℂˣ)
    (packet : (L →ₜ* (J ⋊[g] W)) → Set I) (p p' : L →ₜ* (J ⋊[g] W)) : Prop :=
  (IsParameterTwist pr α p p' → ∀ i ∈ packet p, ∃ j ∈ packet p', IsScalarTwist χ (π i) (π j)) ∧
  (IsParameterTwist pr α⁻¹ p' p → ∀ j ∈ packet p', ∃ i ∈ packet p, IsScalarTwist χ⁻¹ (π j) (π i))
end Classes

/-- Reindex the full and stable packets compatibly. Distinct indices give
inequivalent representatives. All theta-stability assertions concern the
actual Hilbert actions, without assuming that every member is stable. -/
def SpectralPacketStatement : Prop :=
  ∀ {L : Type l} [Group L] [TopologicalSpace L] {W : Type w} [Group W] [TopologicalSpace W]
    {J : Type v} [Group J] [TopologicalSpace J] {g : W →* MulAut J}
    (pr : L →* W) (α : W → Subgroup.center J) (p p' : L →ₜ* (J ⋊[g] W)),
    IsParameterTwist pr α p p' →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] (θ : MulAut G)
      {D : Type d} [CommGroup D] [TopologicalSpace D] (q : G →* D) (χD : D →* ℂˣ),
      Continuous q → Continuous χD → (∀ δ, χD (q (θ δ)) = χD (q δ)) →
    ∀ {I : Type i} (π : I → HilbertRepresentation.{u,r} G)
      (packet : (L →ₜ* (J ⋊[g] W)) → Set I),
      (∀ i, (π i).IsIrreducible) → (∀ i j, (π i).IsEquivalent (π j) → i = j) →
      let χ := χD.comp q
      PacketTwistInput π pr α χ packet p p' →
      ∃ (E : ↥(packet p) ≃ ↥(packet p'))
        (e : StableMembers π θ (packet p) ≃ StableMembers π θ (packet p')),
        (∀ i, IsScalarTwist χ (π i.val) (π (E i).val)) ∧
        (∀ j, IsScalarTwist χ⁻¹ (π j.val) (π (E.symm j).val)) ∧
        (∀ i j, IsThetaPullback θ (π i.val) (π j.val) ↔
          IsThetaPullback θ (π (E i).val) (π (E j).val)) ∧
        (∀ i, TwistStable θ (π i.val) ↔ TwistStable θ (π (E i).val)) ∧
        (∀ i, (e i).val = (E ⟨i.val, i.property.1⟩).val) ∧
        (∀ i, IsScalarTwist χ (π i.val) (π (e i).val)) ∧
        (∀ j, IsScalarTwist χ⁻¹ (π j.val) (π (e.symm j).val))

end Langlands.Endoscopy.Principal
