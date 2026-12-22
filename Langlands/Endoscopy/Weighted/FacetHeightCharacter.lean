import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.HeightDifferenceIntegral

/-! # The function `χ` of a parabolic over the common flat -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q) (U : Y.At Z)

/-- The average of a function `w` on the common flat `t.flat e T` against the law of the
height of `Q` at `n x`, for `x` drawn from the compact subgroup of the position `U`. -/
def massCharacter (n : rationalPoints Y.C.G) {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (w : t.flat e T → Ω) : Ω :=
  ∑ᶠ H, J.mass U n H • w H

/-- **Waldspurger's `χ` over the common flat** (Waldspurger 2009, §6.9, p. 1809). Let `E` be a
parabolic pair whose parabolic of the ambient group is the parabolic `Q` of `J`. Then the
function `χ` of `E` for the compact subgroup of `U`, at the point `n` and the centralizer height
`H'`, is the average over the common flat of `u (H - H'∘res)`, the height `H` of the flat being
read as a height of `Q` through the bijection `J.L.eval t e`. -/
theorem heightCharacter_eq_massCharacter {G₁ L₁ : GroupScheme (Spec (CommRingCat.of F))}
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {ψ : G₁ ⟶ Y.C.G} {j₁ : L₁ ⟶ G₁}
    (E : ParabolicPair Y.base.model B₁ ψ J.l j₁) (hQ : E.Q = J.Q)
    (n : rationalPoints Y.C.G) {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (u : (rationalCharacters J.L.G →+ ℝ) → Ω) (H' : rationalCharacters L₁ →+ ℝ) :
    E.heightCharacter U.compact.K n u H' =
      J.massCharacter U n (fun H => u (J.L.eval t e H - H'.comp (characterRestrict E.levi))) := by
  unfold ParabolicPair.heightCharacter massCharacter mass
  rw [hQ]
  exact (finsum_comp_equiv (LinearEquiv.ofBijective (J.L.eval t e) J.height).toEquiv
    (f := fun H₀ => J.Q.heightMass U.compact.K n H₀ •
      u (H₀ - H'.comp (characterRestrict E.levi)))).symm

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}

/-- Averages over the common flat agree when the height laws agree. -/
theorem massCharacter_eq_of_mass_eq (J' : Y'.Parabolic T q) (U' : Y'.At Z)
    (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
    (h : ∀ H, J.mass U n H = J'.mass U' n' H) {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (w : t.flat e T → Ω) : J.massCharacter U n w = J'.massCharacter U' n' w := by
  unfold massCharacter
  simp_rw [h]

/-- **The function `χ` is common to the two fields** (Waldspurger 2009, §6.9, p. 1809, by
Corollary 4.6). Assume `HeightLawStatement`. For positions `U`, `U'` of the same
residual datum over two local fields, parabolics `J`, `J'` with the same roots, and points `n`,
`n'` that carry the bounds of `v` to those of a position `v'` and have the same valuation
height `b` in the common flat, the averages over the common flat of any function agree. -/
theorem massCharacter_eq_of_heightLaw [FiniteDimensional ℝ V]
    (hL : HeightLawStatement.{i,x,y,r,u,u',w}) {d : ℚ} {N : ℕ} (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀) (hv : t.Position v) (hd : Finite (t.grade v d))
    (J' : Y'.Parabolic T q) (U' : Y'.At Z) (v' : ToralPoint D ℚ) (b : t.flat e R)
    (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G) (hv' : t.Position v')
    (hn : Y.C.CarriesBounds v v' n) (hn' : Y'.C.CarriesBounds v v' n')
    (hb : valuationHeight Y.C.G n = Y.C.eval t e b)
    (hb' : valuationHeight Y'.C.G n' = Y'.C.eval t e b)
    {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (w : t.flat e T → Ω) :
    J.massCharacter U n w = J'.massCharacter U' n' w :=
  J.massCharacter_eq_of_mass_eq U J' U' n n'
    (((hL (d := d) hN hX he hv₀ hv hd U U').2 J J').2.2 v' b n n' hv' hn hn' hb hb') w

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
