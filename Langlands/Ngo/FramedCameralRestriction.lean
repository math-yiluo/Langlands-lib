import Langlands.Ngo.DeckLieDefect
import Langlands.Ngo.Local.CameralQuotientSections

/-! # Restriction to the deck translates of framed cameral discs -/

noncomputable section
set_option autoImplicit false

universe u v w z

open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry SemidirectProduct
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo

variable {K : Type u} [Field K] {Y Z : Scheme.{u}}
  {y : Y ⟶ Spec (CommRingCat.of K)} {ξ : Z ⟶ Y}

private theorem inversePull_mul {G : Type*} [Group G] (ρ : G →* Aut Y) (σ : G →* Aut Z)
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
    (hρ : ∀ g, (ρ g).asIso.hom ≫ y = y) (g h : G) (x : NormalizationDefectSections y ξ) :
    normalizationDefectMap _ _ (hσ (g * h)⁻¹) (hρ (g * h)⁻¹) x =
      normalizationDefectMap _ _ (hσ g⁻¹) (hρ g⁻¹)
        (normalizationDefectMap _ _ (hσ h⁻¹) (hρ h⁻¹) x) := by
  change Defect.pull (hσ (g * h)⁻¹) x = Defect.pull (hσ g⁻¹) (Defect.pull (hσ h⁻¹) x)
  refine Eq.trans ?_ (Defect.pull_comp (hσ g⁻¹) (hσ h⁻¹) x).symm
  rw [mul_inv_rev]
  congr 1 <;> rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

variable {ι : Type v} {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N} {Θ : Type w} [Group Θ] {act : Θ →* P.Aut}
  (ρ : P.weylGroup ⋊[weylAction act] Θ →* Aut Y)
  (σ : P.weylGroup ⋊[weylAction act] Θ →* Aut Z)
  (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
  (hρ : ∀ g, (ρ g).asIso.hom ≫ y = y)
  {I : Type*} (a : I → toralInvariants K P →ₐ[K] PowerSeries K)
  [∀ i, Module.Finite (PowerSeries K) (Local.cameralAlgebra (a i))]
  (f : ∀ i, Spec (.of (Local.cameralAlgebra (a i))) ⟶ Y)
  (p : ∀ i, Spec (.of (Local.normalizedCameral (a i))) ⟶ Z)
  (h : ∀ i, p i ≫ ξ = Local.cameralNormalizationMap (a i) ≫ f i)
  (hy : ∀ i, f i ≫ y = Local.cameralStructure (a i))

/-- Restrict the inverse pullbacks by the deck group to the chosen framed discs. -/
def framedCameralRestriction :
    NormalizationDefectSections y ξ →ₗ[K] ∀ i, Θ → Local.normalizationQuotient (a i) :=
  LinearMap.pi fun i => LinearMap.pi fun θ =>
    (Local.restrictCameralSections (a i) (h i) (hy i)).comp
      (normalizationDefectMap _ _ (hσ (inr θ)⁻¹) (hρ (inr θ)⁻¹))

theorem framedCameralRestriction_apply (x : NormalizationDefectSections y ξ) (i : I) (θ : Θ) :
    framedCameralRestriction ρ σ hσ hρ a f p h hy x i θ =
      Local.restrictCameralSections (a i) (h i) (hy i)
        (normalizationDefectMap _ _ (hσ (inr θ)⁻¹) (hρ (inr θ)⁻¹) x) := rfl

variable
  (hf : ∀ i (w : P.weylGroup), f i ≫ (ρ (inl w)).asIso.hom =
    Defect.Affine.specMap (Local.cameralAction (a i) w⁻¹).toRingHom ≫ f i)
  (hp : ∀ i (w : P.weylGroup), p i ≫ (σ (inl w)).asIso.hom =
    Defect.Affine.specMap (Local.normalizedAction (a i) w⁻¹).toRingHom ≫ p i)

set_option maxHeartbeats 800000 in
include hf hp in
/-- Weyl equivariance at the chosen frames determines the action at every translate. -/
theorem framedCameralRestriction_action (g : P.weylGroup ⋊[weylAction act] Θ)
    (x : NormalizationDefectSections y ξ) (i : I) (θ : Θ) :
    framedCameralRestriction ρ σ hσ hρ a f p h hy
        (normalizationDefectMap _ _ (hσ g⁻¹) (hρ g⁻¹) x) i θ =
      Local.quotientAction (a i) (weylAction act θ g.left)
        (framedCameralRestriction ρ σ hσ hρ a f p h hy x i (θ * g.right)) := by
  have hmul : (inr θ : P.weylGroup ⋊[weylAction act] Θ) * g =
      inl (weylAction act θ g.left) * inr (θ * g.right) := by
    ext <;> simp
  let F := fun g => normalizationDefectMap _ _ (hσ g⁻¹) (hρ g⁻¹)
  change Local.restrictCameralSections (a i) (h i) (hy i) (F (inr θ) (F g x)) = _
  let w := weylAction act θ g.left
  let t : P.weylGroup ⋊[weylAction act] Θ := inr (θ * g.right)
  have eq : F (inr θ) (F g x) = F (inl w) (F t x) :=
    (inversePull_mul ρ σ hσ hρ (inr θ) g x).symm.trans
      ((congrArg (fun k => F k x) hmul).trans (inversePull_mul ρ σ hσ hρ (inl w) t x))
  refine (congrArg (Local.restrictCameralSections (a i) (h i) (hy i)) eq).trans ?_
  refine Local.restrictCameralSections_action (a i) (h i) (hy i) w (hσ (inl w)⁻¹)
    (hρ (inl w)⁻¹) ?_ ?_ (F t x)
  · simpa only [map_inv, inv_inv] using hf i (weylAction act θ g.left)⁻¹
  · simpa only [map_inv, inv_inv] using hp i (weylAction act θ g.left)⁻¹

include hf hp in
/-- A bijective restriction to all the translates computes the equivariant
normalization defect by one Lie defect per frame. -/
theorem framedCameralRestriction_sum [Finite Θ] [Fintype I]
    [∀ i, Module.Finite K (Local.lieDefect (a i))]
    (hb : Function.Bijective (framedCameralRestriction ρ σ hσ hρ a f p h hy)) :
    equivariantNormalizationDefect K y ξ ρ σ hσ hρ (dualLatticeAction K (deckCharacterAction act)) =
      ∑ i, Local.lieDefectDimension (a i) :=
  deckLieDefect_sum act y ξ ρ σ hσ hρ a (LinearEquiv.ofBijective _ hb)
    (framedCameralRestriction_action ρ σ hσ hρ a f p h hy hf hp)

end Langlands.Ngo
