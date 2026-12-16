import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod

/-! # The prime-local twist determined by the crystalline period image -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

open AbelianScheme

/-- Converse to `FiniteSource.period`. Over a perfect field `k` of
characteristic `p`, let `π` be a rational self-isomorphism of an abelian
scheme `B`, and let `I` be the Witt lattice of the contravariant Dieudonné
module `M` of `B[p^∞]` inside its isocrystal. If `F^r` and the pullback by `π`
have the same image of `I`, then `π` is the virtual Frobenius attached to the
`r`-th relative Frobenius and some prime-local identification
`w : B^{(p^r)} ≅ B`. -/
def VirtualTwistOfPeriodImageStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (d : FiniteSource p k) (B : AbelianScheme (Spec (CommRingCat.of k))) (r : ℕ), 0 < r →
    ∀ (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
      (hc : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0)
      (hφ : φ = (Spec (CommRingCat.of k)).iterateFrobenius Fact.out hc r)
      (π : Rationalization.of B ≅ Rationalization.of B),
      let M := d.data.realization.obj (B.pDivisibleGroup p)
      let I : Set M.RationalSpace :=
        Set.range (fun z : M.X => (1 : FractionRing (WittVector p k)) ⊗ₜ[WittVector p k] z)
      M.rationalFrobenius^[r] '' I = d.data.pull p k B B π.hom '' I →
      ∃ w : (CoefficientExtension.of ((baseChange φ).obj B) :
          PrimeToPCategory p (Spec (CommRingCat.of k))) ≅ CoefficientExtension.of B,
        (endPToEnd0 p B (virtualFrobeniusP φ hc r hφ w)).asHom = π.hom

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
