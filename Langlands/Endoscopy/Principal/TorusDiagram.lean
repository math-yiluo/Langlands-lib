import Langlands.Endoscopy.Principal.TorusComplex
import Langlands.Endoscopy.EmbeddingVariation
import Langlands.Group.Center.CommGroup

/-! # The torus diagram and central change of its cocycle -/

open SemidirectProduct

namespace Langlands.Endoscopy.Principal

attribute [local instance] Langlands.Group.Center.centerCommGroup

universe u v w t

variable {W : Type u} {H : Type v} {G : Type w} [Group W] [Group H] [Group G]

/-- Restriction of the dual group action to its centre. -/
def centerAction (g : W →* MulAut G) : W →* MulAut (Subgroup.center G) where
  toFun σ := Subgroup.centerCongr (g σ)
  map_one' := by rw [map_one]; rfl
  map_mul' σ τ := by rw [map_mul]; rfl

variable [TopologicalSpace W] [TopologicalSpace H] [TopologicalSpace G]
  {h : W →* MulAut H} {g : W →* MulAut G} {θ : MulAut G}
  {ξ ξ' : (H ⋊[h] W) →ₜ* (G ⋊[g] W)} {α : W → Subgroup.center G}

/-- The four conclusions on the cocycle in `EmbeddingVariationStatement`.
Here `H` and `G` are the dual groups. -/
def IsRatio (θ : MulAut G) (ξ ξ' : (H ⋊[h] W) →ₜ* (G ⋊[g] W))
    (α : W → Subgroup.center G) : Prop :=
  Continuous α ∧ (∀ σ τ, (α (σ * τ) : G) = (α σ : G) * g σ (α τ)) ∧
  (∀ p, ξ' p = inl (α p.right : G) * ξ p) ∧
  ∃ z : Subgroup.center G, ∀ σ, (α σ : G)⁻¹ * θ (α σ) = (z : G)⁻¹ * g σ z

/-- Import the unique central cocycle with exactly the embedding hypotheses. -/
theorem ratio_of_embeddings [IsTopologicalGroup G]
    (hθ : ∀ σ t, θ (g σ t) = g σ (θ t))
    (hξ : ∀ p, (ξ p).right = p.right) (hξ' : ∀ p, (ξ' p).right = p.right)
    (agree : ∀ t, ξ' (inl t) = ξ (inl t))
    (central : Subgroup.centralizer (Set.range (fun t => (ξ (inl t)).left)) = Subgroup.center G)
    (conj : ∀ ζ ∈ ({ξ, ξ'} : Set ((H ⋊[h] W) →ₜ* (G ⋊[g] W))),
      ∃ x : Subgroup.center G, ∀ p, θ (ζ p).left = (x : G) * (ζ p).left * g p.right (x : G)⁻¹) :
    ∃! α, IsRatio θ ξ ξ' α :=
  embeddingVariation h g θ hθ ξ ξ' hξ hξ' agree central conj

/-- A ratio is a parameter for the complex `[Z(Ĝ) → 1]`. -/
theorem IsRatio.cycle (r : IsRatio θ ξ ξ' α) :
    (TorusComplex.parameters (centerAction g)).IsCycle (α, 1) :=
  ⟨r.1, fun σ τ => Subtype.ext (r.2.1 σ τ), fun _ => Subsingleton.elim _ _⟩

/-- Fixed dual-side data. `st` realizes the dual of the inverse admissible
isomorphism followed by inclusion, and `sh` and `tg` use the same χ-data
for both embeddings. The right-hand vertical arrow varies. -/
structure TorusDiagram (h : W →* MulAut H) (g : W →* MulAut G) (θ : MulAut G) where
  S : Type t
  T : Type t
  Tad : Type t
  [groupS : CommGroup S]
  [groupT : CommGroup T]
  [groupTad : CommGroup Tad]
  [topS : TopologicalSpace S]
  [topT : TopologicalSpace T]
  [topGrpT : IsTopologicalGroup T]
  s : W →* MulAut S
  tAct : W →* MulAut T
  adAct : W →* MulAut Tad
  θT : MulAut T
  θ_act : ∀ σ x, θT (tAct σ x) = tAct σ (θT x)
  ad : T →* Tad
  ad_act : ∀ σ x, ad (tAct σ x) = adAct σ (ad x)
  ad_onto : Function.Surjective ad
  center : Subgroup.center G →* T
  center_inj : Function.Injective center
  center_cont : Continuous center
  center_act : ∀ σ z, center (centerAction g σ z) = tAct σ (center z)
  center_θ : ∀ z, θT (center z) = center (Subgroup.centerCongr θ z)
  ad_ker : ∀ x, ad x = 1 ↔ x ∈ Set.range center
  st : S →* T
  st_cont : Continuous st
  st_inj : Function.Injective st
  st_range : Set.range st = connectedComponentIn {x | θT x = x} 1
  st_act : ∀ σ x, st (s σ x) = tAct σ (st x)
  sh : (S ⋊[s] W) →ₜ* (H ⋊[h] W)
  tg : (T ⋊[tAct] W) →ₜ* (G ⋊[g] W)
  sh_inj : Function.Injective sh
  tg_inj : Function.Injective tg
  sh_over : ∀ p, (sh p).right = p.right
  tg_over : ∀ p, (tg p).right = p.right
  tg_center : ∀ z, tg (inl (center z)) = inl (z : G)

attribute [instance] TorusDiagram.groupS TorusDiagram.groupT TorusDiagram.groupTad
  TorusDiagram.topS TorusDiagram.topT TorusDiagram.topGrpT

namespace TorusDiagram

variable (B : TorusDiagram h g θ)

/-- The untwisted left edge on L-groups. -/
def leftEdge : (B.S ⋊[B.s] W) →* (B.T ⋊[B.tAct] W) where
  toFun p := ⟨B.st p.left, p.right⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp [B.st_act]

/-- Commutativity on all of `ᴸS`, with left multiplication by `η`. -/
def Square (ξ : (H ⋊[h] W) →ₜ* (G ⋊[g] W)) (η : W → B.T) : Prop :=
  ∀ p, ξ (B.sh p) = B.tg (inl (η p.right) * B.leftEdge p)

/-- The dual complex in degrees zero and one. -/
def complex : TorusComplex W B.T B.Tad :=
  .twisted B.tAct B.adAct B.θT B.ad B.θ_act B.ad_act Continuous

/-- `1 - θ` followed by the adjoint projection kills the whole centre. -/
theorem d_center (z : Subgroup.center G) : B.complex.d (B.center z) = 1 := by
  change B.ad (B.center z * (B.θT (B.center z))⁻¹) = 1
  rw [B.center_θ, ← map_inv, ← map_mul]
  exact (B.ad_ker _).mpr ⟨_, rfl⟩

/-- The inclusion dual to projection onto the abelian quotient. -/
def includeCenter : (TorusComplex.parameters (centerAction g)).Map B.complex :=
  B.complex.inclusion (centerAction g) B.center B.center_act B.d_center
    (fun _ hc => B.center_cont.comp hc)

/-- Weil representative for the principal element `s = 1`. -/
def representative (η : W → B.T) : (W → B.T) × B.Tad := (fun σ => (η σ)⁻¹, 1)

/-- The input from the torus embeddings and the principal datum for one
embedding. Only the adjoint image of `η` has to be fixed. -/
def IsEta (ξ : (H ⋊[h] W) →ₜ* (G ⋊[g] W)) (η : W → B.T) : Prop :=
  B.Square ξ η ∧ Continuous η ∧ (∀ σ τ, η (σ * τ) = η σ * B.tAct σ (η τ)) ∧
    ∀ σ, B.ad (B.θT (η σ)) = B.ad (η σ)

variable {B} {η η' : W → B.T}

theorem IsEta.cycle (e : B.IsEta ξ η) : B.complex.IsCycle (B.representative η) := by
  refine ⟨e.2.1.inv, fun σ τ => ?_, fun σ => ?_⟩
  · change (η (σ * τ))⁻¹ = (η σ)⁻¹ * B.tAct σ (η τ)⁻¹
    rw [e.2.2.1, map_inv, mul_inv_rev, mul_comm]
  · change B.ad ((η σ)⁻¹ * (B.θT (η σ)⁻¹)⁻¹) = (1 : B.Tad)⁻¹ * B.adAct σ 1
    rw [map_inv, inv_inv, map_mul, map_inv, e.2.2.2, inv_mul_cancel, map_one, inv_one, one_mul]

/-- Uniqueness already follows on the Weil section, by cancellation. -/
theorem Square.unique (e : B.Square ξ η) (e' : B.Square ξ η') : η = η' := by
  funext σ
  exact inl_injective (φ := B.tAct) (mul_right_cancel
    (B.tg_inj ((e (inr σ)).symm.trans (e' (inr σ)))))

/-- The square for the new embedding is obtained by transporting the
central factor along the lower edge. -/
theorem Square.change (e : B.Square ξ η) (r : IsRatio θ ξ ξ' α) :
    B.Square ξ' (fun σ => B.center (α σ) * η σ) := by
  intro p
  rw [r.2.2.1, e, B.sh_over, map_mul (inl (φ := B.tAct)), mul_assoc,
    map_mul B.tg (inl (B.center (α p.right))), B.tg_center]

/-- Changing the embedding preserves all conditions defining the representative. -/
theorem IsEta.change (e : B.IsEta ξ η) (r : IsRatio θ ξ ξ' α) :
    B.IsEta ξ' (fun σ => B.center (α σ) * η σ) := by
  refine ⟨Square.change e.1 r, (B.center_cont.comp r.1).mul e.2.1, fun σ τ => ?_, fun σ => ?_⟩
  · have hα : α (σ * τ) = α σ * centerAction g σ (α τ) := Subtype.ext (r.2.1 σ τ)
    dsimp only
    rw [hα, map_mul, B.center_act, e.2.2.1, map_mul (B.tAct σ)]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · have hz (z) : B.ad (B.center z) = 1 := (B.ad_ker _).mpr ⟨z, rfl⟩
    rw [map_mul, B.center_θ, map_mul, map_mul, hz, hz, e.2.2.2]

/-- The added Weil class comes from the inverse central cocycle. -/
theorem representative_change (e : B.Square ξ η) (e' : B.Square ξ' η') (r : IsRatio θ ξ ξ' α) :
    B.representative η' = B.includeCenter.push (α⁻¹, 1) * B.representative η := by
  rw [e'.unique (e.change r)]
  refine Prod.ext (funext fun σ => ?_) ?_
  · change (B.center (α σ) * η σ)⁻¹ = B.center (α σ)⁻¹ * (η σ)⁻¹
    rw [map_inv, mul_inv_rev, mul_comm]
  · exact (one_mul _).symm

end TorusDiagram
end Langlands.Endoscopy.Principal
