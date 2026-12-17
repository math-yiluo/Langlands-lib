import Langlands.Ngo.Support.GeometricTateSpecialization
import Langlands.Ngo.Support.GeometricTatePolarizationProof
import Langlands.Ngo.Support.PolarizedSpecializationProof
import Langlands.AbelianScheme.GeometricChevalleyProof

/-! # Specialization of the abelian Tate quotient -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme

/-- For a fixed section the orthogonal complement depends only on the image and the
quotient pairing, so the same subspace works for every compatible pair of actions. -/
private theorem stable_of_pairings {F : Type*} [Field F]
    {V W A B : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] [Module.Finite F B]
    (σ : V →ₗ[F] W) (q : V →ₗ[F] A) (r : W →ₗ[F] B) (hr : Function.Surjective r)
    (ω : LinearMap.BilinForm F V) (η : LinearMap.BilinForm F W)
    (a : LinearMap.BilinForm F A) (b : LinearMap.BilinForm F B)
    (ha : a.Nondegenerate) (hb : b.IsAlt)
    (hω : ∀ x y, a (q x) (q y) = ω x y) (hη : ∀ x y, b (r x) (r y) = η x y)
    (hσ : ∀ x y, η (σ x) (σ y) = ω x y)
    (β : A →ₗ[F] V) (hβ : q.comp β = LinearMap.id) :
    let i := (r.comp σ).comp β
    Function.Injective i ∧ HasStableTateComplement.{v} σ r η i := by
  have hpull (x y : V) : b ((r.comp σ) x) ((r.comp σ) y) = a (q x) (q y) :=
    (hη _ _).trans ((hσ x y).trans (hω x y).symm)
  obtain ⟨hi, hcompl, -⟩ := polarizedSpecialization F Unit V A B q (r.comp σ) a b
    (Representation.trivial F Unit B) ha hb hpull (fun _ _ _ => rfl) (fun _ _ => rfl) β hβ
  refine ⟨hi, b.orthogonal (LinearMap.range ((r.comp σ).comp β)), hcompl, ?_⟩
  intro Γ _ ρ τ hρ hπ hfix
  have hinv (g : Γ) (x y : B) : b (τ g x) (τ g y) = b x y := by
    obtain ⟨x, rfl⟩ := hr x
    obtain ⟨y, rfl⟩ := hr y
    rw [← hπ, ← hπ, hη, hρ, hη]
  have hfixed (g : Γ) (x : V) : τ g ((r.comp σ) x) = (r.comp σ) x := by
    rw [LinearMap.comp_apply, ← hπ, hfix]
  exact (polarizedSpecialization F Γ V A B q (r.comp σ) a b τ ha hb hpull hinv hfixed β hβ).2.2

/-- Pairing compatibility bounds the affine dimensions in the specialization
direction and gives a stable complement for every homological lift. -/
theorem geometricTateSpecialization : GeometricTateSpecializationStatement.{u,v} := by
  intro k K _ _ _ _ ℓ _ hk hK G H d hd hc hd' hc' A q B r hq hr ω η hω hη σ hσ
  have hG : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d _
  have hH : Smooth H.X.hom := SmoothOfRelativeDimension.smooth d _
  obtain ⟨n, a, -, hn, ha, hsum⟩ := (chevalleyDimensionFormula k G d hd
    (GroupScheme.quasiCompact_of_smooth_connected G.toGrp) hc).2 A q hq
  obtain ⟨m, b, -, hm, hb, hsum'⟩ := (chevalleyDimensionFormula K H d hd'
    (GroupScheme.quasiCompact_of_smooth_connected H.toGrp) hc').2 B r hr
  obtain ⟨-, -, -, ⟨β, hβ⟩, -, -, hfin, -, hdim⟩ :=
    geometricChevalleyTate k ℓ hk G d hd hc A a ha q hq
  obtain ⟨-, -, hsur, -, -, -, hfin', -, hdim'⟩ :=
    geometricChevalleyTate K ℓ hK H d hd' hc' B b hb r hr
  obtain ⟨α, ⟨-, hα, hαq⟩, -⟩ :=
    (geometricTatePolarization k ℓ hk G d hd hc A a ha q hq ω).1.mp hω
  obtain ⟨γ, ⟨hγ, -, hγr⟩, -⟩ :=
    (geometricTatePolarization K ℓ hK H d hd' hc' B b hb r hr η).1.mp hη
  have hsplit := stable_of_pairings.{v} σ (tateSpaceMap ℓ q) (tateSpaceMap ℓ r) hsur
    ω η α γ hα hγ hαq hγr hσ
  refine ⟨?_, hsplit⟩
  intro δ ε hδ hε
  have hδn := (chevalleyQuotientUniqueness k G).2 δ n hδ ⟨A, q, hq, hn⟩
  have hεm := (chevalleyQuotientUniqueness K H).2 ε m hε ⟨B, r, hr, hm⟩
  have hle := LinearMap.finrank_le_finrank_of_injective (hsplit β hβ).1
  rw [hdim, hdim'] at hle
  omega

end Langlands.Ngo.Support
