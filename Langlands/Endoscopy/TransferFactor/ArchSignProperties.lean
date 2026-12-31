import Langlands.Endoscopy.TransferFactor.ArchDuality

/-! # Sign duality and the pairing terms in the absolute factor -/
noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

section Selectors

/-- When `Δ_I` has a value, `deltaI` is one. -/
theorem isDeltaIValue_deltaI {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (h : ∃ v, IsDeltaIValue F K a d aData sT v) :
    IsDeltaIValue F K a d aData sT (deltaI F K a d aData sT) := by
  classical
  unfold deltaI
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- When `Δ_III₁` has a value, `deltaIIIOne` is one. -/
theorem isDeltaIIIOneValue_deltaIIIOne (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (h : ∃ v, IsDeltaIIIOneValue F K a γG γT sT v) :
    IsDeltaIIIOneValue F K a γG γT sT (deltaIIIOne F K a γG γT sT) := by
  classical
  unfold deltaIIIOne
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

end Selectors

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

variable [CharZero F] [IsSepClosure F K] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]

theorem signDuality (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    TorusDualityAt F K T ∧ ∀ U : CommGroupScheme (Spec (CommRingCat.of F)),
      IsTorus U.toGrp → ∀ f : T ⟶ U, TorusNaturalityAt F K T U f := by
  obtain ⟨ht, hn⟩ := hDual.out F K Fact.out T hT
  exact ⟨ht, fun U hU f => (hn U hU f).1⟩

theorem signDescent (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (f : T ⟶ U) : SignDescentAt F K T U f :=
  ((hDual.out F K Fact.out T hT).2 U hU f).2

/-- The Tate–Nakayama pairing of a class in `H¹(F, T)` with an `Aut(K/F)`-fixed point of the dual
torus has exactly one value, by local duality for tori (`signDuality`). -/
theorem existsUnique_hasSignValue (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) :
    ∃! v : ℂˣ, HasSignValue F K T κ y v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := signDuality F K T hT
  exact ⟨e (component _ κ) y, (he κ y _).1 rfl, fun w hw => ((he κ y w).2 hw).symm⟩

/-- Given an `F`-splitting, `a`-data, their transport to `T_sc`, a splitting invariant and an
`Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)`, `Δ_I` has a value. -/
theorem exists_isDeltaIValue {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (hd : IsRationalSplitting d)
    (ha : IsADatum (characterLattice.galoisRepresentation F K a.torus) (rootFinset K a.inclusion)
      aData)
    (aSc : splitCharacters F K a.scTorus → Kˣ)
    (haSc : ∀ α ∈ rootFinset K a.inclusion, aSc (characterLattice.precompose
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) α) = aData α)
    (c : TorusH1 F K a.scTorus) (hc : IsSplittingInvariant d a.scInclusion aSc c)
    (κ : fixedDual (torusAction F K a.scTorus)) (hκ : κ.val = scRestriction F K a sT) :
    ∃ v, IsDeltaIValue F K a d aData sT v := by
  obtain ⟨w, hw, -⟩ := existsUnique_hasSignValue F K a.scTorus a.scPreimage_isTorus κ c
  exact ⟨w, hd, ha, aSc, c, κ, haSc, hc, hκ, hw⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- Given a class `inv(γ_H, γ_G)` and an `Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)`,
`Δ_III₁` has a value. -/
theorem exists_isDeltaIIIOneValue (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (c : TorusH1 F K a.scTorus)
    (hc : IsInvariantClass F K a γG γT c) (κ : fixedDual (torusAction F K a.scTorus))
    (hκ : κ.val = scRestriction F K a sT) :
    ∃ v, IsDeltaIIIOneValue F K a γG γT sT v := by
  obtain ⟨w, hw, -⟩ := existsUnique_hasSignValue F K a.scTorus a.scPreimage_isTorus κ c
  exact ⟨w⁻¹, c, κ, hc, hκ, by rwa [inv_inv]⟩

end Langlands.Endoscopy.TransferFactor.Arch
