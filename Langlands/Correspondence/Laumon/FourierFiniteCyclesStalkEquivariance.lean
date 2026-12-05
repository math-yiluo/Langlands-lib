import Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement
import Langlands.Correspondence.Laumon.PointStalkRestriction
import Langlands.Tactic.ExactModProofsReducible
import Langlands.Tactic.KernelApplication

/-!
# Galois equivariance of the finite Fourier stalk restriction at a point

If the map `Φ(K'') ⟶ Rc_{s*} RΦ(B)` built from a third component `t` intertwines the arithmetic
Galois actions through the base change map of the Galois square of the special fibres, the
restriction `RΦ_{η̄}(K') ⟶ RΦ(B)_{(∞, s̄)}` built from `t` intertwines the actions on the two
stalk complexes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance]
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory

namespace Langlands.Henniart.Laumon

open Langlands.Tactic.KernelApplication

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "π[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)

omit [Fintype k] in
set_option maxHeartbeats 30000 in
/-- The rational strict chart point at infinity commutes with the Galois actions on its source
and on the special fibre of the finite chart. -/
theorem finiteFourierInfinityStrictPoint_galois (a : κ) (σ : Gal(endGenericClosure κ/endField κ)) :
    finiteFourierInfinityStrictPoint k a ≫
        strictChartSpecialGalois π[a] σ (strictRingGalois_comp_endStrictRingHom σ) =
      Spec.map (CommRingCat.ofHom (strictResidueGalois (k := κ) σ)) ≫
        finiteFourierInfinityStrictPoint k a :=
  rationalStrictChartPoint_galois (f := π[a]) (finiteFourierInfinityPoint k a)
    (finiteFourierInfinityPoint_comp k a) σ

set_option maxHeartbeats 30000 in
/-- The geometric special point of the trait commutes with the Galois actions on its source and
on the special fibre of the identity chart. -/
theorem finiteFourierTargetPoint_galois (σ : Gal(endGenericClosure κ/endField κ)) :
    finiteFourierTargetPoint κ ≫
        strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ) =
      Spec.map (CommRingCat.ofHom (strictResidueGalois (k := κ) σ)) ≫ finiteFourierTargetPoint κ :=
  rationalStrictChartPoint_galois (f := f₀) (Spec.map (CommRingCat.ofHom (endResidue κ)))
    (Category.comp_id _) σ

omit [Fintype k] in
set_option maxHeartbeats 30000 in
/-- The Galois square of the special fibres of the finite chart over the identity chart. -/
theorem finiteFourierChartSpecial_galoisSquare (a : κ) (σ : Gal(endGenericClosure κ/endField κ)) :
    CommSq (strictChartSpecialGalois π[a] σ (strictRingGalois_comp_endStrictRingHom σ))
      (finiteFourierChartSpecialMap k a) (finiteFourierChartSpecialMap k a)
      (strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)) :=
  strictChartSpecialGaloisSquare (endStrictRingHom κ) (f₂ := f₀) π[a] (Category.comp_id _) σ
    (strictRingGalois_comp_endStrictRingHom σ)

set_option maxHeartbeats 4000000 in
/-- The finite Fourier stalk restriction built from `t` intertwines the arithmetic Galois
actions on the stalk complexes at `(∞, s̄)` and at `s̄`, provided that the map
`T.map (comparison) ≫ t` into the special-fibre direct image intertwines the actions through the
base change map of the Galois square. -/
theorem finiteFourierStalkRestriction_intertwines {a : κ}
    (S : VanishingCyclesMaps (endStrictRingHom κ) π[a])
    (T : VanishingCyclesMaps (endStrictRingHom κ) f₀) (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (t : FiniteFourierExchangeThird ℓ ψ a K)
    (σ : Gal(endGenericClosure κ/endField κ))
    (hm : L((strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map
        (X := finiteFourierTargetVanishingCycles ℓ ψ a K)
        (Y := R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj
          (finiteFourierChartVanishingCycles ℓ ψ a K))
        (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫ t) ≫
      (CondensedRing.baseChangeMap Λ (finiteFourierChartSpecial_galoisSquare a σ)).app
        (finiteFourierChartVanishingCycles ℓ ψ a K) ≫
      R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).map
        (X := L((strictChartSpecialGalois π[a] σ
            (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj
          (finiteFourierChartVanishingCycles ℓ ψ a K))
        (Y := finiteFourierChartVanishingCycles ℓ ψ a K)
        (S.act Λ (finiteFourierChartKernel ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ)) =
      CategoryStruct.comp
        (X := L((strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj
          (finiteFourierTargetVanishingCycles ℓ ψ a K))
        (Y := finiteFourierTargetVanishingCycles ℓ ψ a K)
        (T.act Λ (finiteFourierTargetComplex ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ))
        (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫ t)) :
    pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K t) ≫
        rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
          (S.act Λ (finiteFourierChartKernel ℓ ψ a K))
          (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ =
      rationalPointStalkAction Λ (finiteFourierTargetVanishingCycles ℓ ψ a K)
          (T.act Λ (finiteFourierTargetComplex ℓ ψ a K))
          (Spec.map (CommRingCat.ofHom (endResidue κ))) (Category.comp_id _) σ ≫
        pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K t) := by
  have key := pointStalkRestriction_intertwines Λ
    (C₁ := finiteFourierChartVanishingCycles ℓ ψ a K)
    (C₂ := finiteFourierTargetVanishingCycles ℓ ψ a K)
    (S.act Λ (finiteFourierChartKernel ℓ ψ a K)) (T.act Λ (finiteFourierTargetComplex ℓ ψ a K))
    (finiteFourierInfinityStrictPoint k a) (finiteFourierTargetPoint κ)
    (finiteFourierChartSpecialMap k a) (finiteFourierInfinityStrictPoint_comp k a) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := κ) σ)
    (finiteFourierInfinityStrictPoint_galois a σ) (finiteFourierTargetPoint_galois σ)
    (finiteFourierChartSpecial_galoisSquare a σ)
    (dom_hom% L((finiteFourierTargetPoint κ)^*⟦Λ⟧), finiteFourierTargetVanishingCycles ℓ ψ a K,
      R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj (finiteFourierChartVanishingCycles ℓ ψ a K),
      (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫ t))
  note_dom key' := key
  · exact_mod_proofs_defeq hm
  exact_conv key'

end Langlands.Henniart.Laumon
