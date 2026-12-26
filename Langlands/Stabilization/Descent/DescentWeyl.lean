import Langlands.Stabilization.Descent.StableParameters
import Langlands.GroupScheme.Reductive.BasedRootDatumProjection

/-! # Weyl factors of the descent action, MW VII.6.4 (1) and (5) -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace Langlands.Stabilization.Descent

open Field GroupScheme StableParameters

/-- Compatibility of the stable coordinates with the endoscopic pinning.
The action on the central torsor can depend on the Galois element. -/
structure DescentWeylAction {F : Type} [Field F] (C : Coordinates F)
    {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    (δ : absoluteGaloisGroup F →* p.rootDatum.Aut) where
  ι : C.W ≃* p.rootDatum.weylGroup
  gal : ∀ σ w, (ι (C.gal σ w)).val = (p.basedRootDatumProjection (δ σ)).val *
    (ι w).val * (p.basedRootDatumProjection (δ σ)).val⁻¹
  transport : absoluteGaloisGroup F → p.rootDatum.Aut → Equiv.Perm C.Mu
  weyl : ∀ σ w φ, transport σ ((ι w).val * φ) = C.act w * transport σ φ
  based : ∀ σ, transport σ (p.basedRootDatumProjection (δ σ)).val = C.base σ

/-- Factor the full action through the Weyl and based subgroups, recovering the
unique stable pair with the prescribed torus coordinate and full action. -/
def DescentWeylStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (C : Coordinates F)
    {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    (δ : absoluteGaloisGroup F →* p.rootDatum.Aut) (A : DescentWeylAction C p δ),
    IsLocallyConstant δ → ∀ μ, (∀ σ, A.transport σ (δ σ) μ = μ) →
    ∃ d : Pair C, d.mu = μ ∧
      (∀ σ, (A.ι (d.omega σ)).val * (p.basedRootDatumProjection (δ σ)).val = δ σ) ∧
      (∀ σ, d.omega σ = 1 ↔ δ σ ∈ p.basedRootDatumAut) ∧
      ∀ (ω : absoluteGaloisGroup F → C.W) (b : absoluteGaloisGroup F → p.basedRootDatumAut),
        (∀ σ, (A.ι (ω σ)).val * (b σ).val = δ σ) →
        ω = d.omega ∧ b = fun σ => p.basedRootDatumProjection (δ σ)

end Langlands.Stabilization.Descent
