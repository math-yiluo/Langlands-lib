import Langlands.Endoscopy.Weighted.FacetHeightCharacter
import Langlands.Endoscopy.Weighted.WeightFaceOffset

/-! # The function `χ` of a face over the common flat -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w w'
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q) (U : Y.At Z)

/-- Waldspurger's function `χ_Q` of a face `Q` of `(R', b)` on the common flat: the average,
against the law of the height of the parabolic of `J` at `n x` (`x` in the compact subgroup of
`U`), of the splitting function `u_Q` at the coordinates `κ H ∈ b` of the face height
difference for the height `H` of the flat. -/
def faceCharacter (n : rationalPoints Y.C.G) (R' : Finset E) (b : Submodule ℝ E)
    (Q : Finset E) (κ : t.flat e T → b) : ℂ :=
  J.massCharacter U n (fun H => splittingFunction R' b Q (κ H))

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}

/-- **The function `χ_Q` of a face is common to the two fields** (Waldspurger 2009, §6.9,
p. 1809, by Corollary 4.6): under `HeightLawStatement` and the hypotheses of
`massCharacter_eq_of_heightLaw`, the functions `χ_Q` of the two fields agree for the same
coordinates `κ` of the face height difference. -/
theorem faceCharacter_eq_of_heightLaw [FiniteDimensional ℝ V]
    (hL : HeightLawStatement.{i,x,y,r,u,u',w}) {d : ℚ} {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀) (hv : t.Position v) (hd : Finite (t.grade v d))
    (J' : Y'.Parabolic T q) (U' : Y'.At Z) (v' : ToralPoint D ℚ) (b₀ : t.flat e R)
    (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G) (hv' : t.Position v')
    (hn : Y.C.CarriesBounds v v' n) (hn' : Y'.C.CarriesBounds v v' n')
    (hb : valuationHeight Y.C.G n = Y.C.eval t e b₀)
    (hb' : valuationHeight Y'.C.G n' = Y'.C.eval t e b₀)
    (R' : Finset E) (b : Submodule ℝ E) (Q : Finset E) (κ : t.flat e T → b) :
    J.faceCharacter U n R' b Q κ = J'.faceCharacter U' n' R' b Q κ :=
  J.massCharacter_eq_of_heightLaw U hL (d := d) hN hX he hv₀ hv hd J' U' v' b₀ n n' hv' hn hn'
    hb hb' _

end Inherited.Parabolic

/-- **The function `χ_Q` of a face pair on the common flat** (Waldspurger 2009, §6.9, p. 1809).
Let `D` be the data of a face `Q` of a chamber datum `C`, and `J` a rational parabolic of a
realization `Y`, with a bijection `ev` from the common flat `t.flat e T` onto the heights of the
Levi `L` of `Q`, such that the law of the height of `Q` at `l₀⁻¹ y` read through `ev` is the
law `J.mass U n` of `J`. Suppose that for each `H` of the flat, `ev H - H'∘res` is the
restriction to `L` of a height of `M` with coordinates `κ H ∈ b`. Then the function `χ_Q` of
`D` (`offsetCharacter`) at `H'` is the function `χ_Q` of `J` on the flat with coordinates
`κ`. -/
theorem offsetCharacter_eq_faceCharacter {G₁ G₁' M₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₁.X.hom] [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom]
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {B₁' : IntegralModel ↥𝒪[F] F G₁'} {ψ : G₁' ⟶ G₁}
    {i₁ : M₁ ⟶ G₁} {i₁' : M₁' ⟶ G₁'} {R' R₀ : Finset E} {b a₀ : Submodule ℝ E}
    (C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀) {Q : Finset E}
    (Dq : C.FacePair Q) (K : Subgroup (rationalPoints G₁)) (l₀ : rationalPoints M₁)
    (y : rationalPoints G₁) (H' : rationalCharacters Dq.L' →+ ℝ)
    (J : Y.Parabolic T q) (U : Y.At Z) (n : rationalPoints Y.C.G)
    (ev : t.flat e T ≃ (rationalCharacters Dq.L →+ ℝ))
    (hm : ∀ H, Dq.pair.Q.heightMass K (rationalPoints.map i₁ l₀⁻¹ * y) (ev H) = J.mass U n H)
    (κ : t.flat e T → b)
    (hκ : ∀ H, ∃ Hm : rationalCharacters M₁ →+ ℝ,
      Hm.comp (characterRestrict Dq.levi) = ev H - H'.comp (characterRestrict Dq.pair.levi) ∧
        C.coord Hm = κ H) :
    Dq.offsetCharacter C K l₀ y H' = J.faceCharacter U n R' b Q κ := by
  unfold CentralizerChambers.FacePair.offsetCharacter ParabolicPair.heightCharacter
    Inherited.Parabolic.faceCharacter Inherited.Parabolic.massCharacter
  rw [← finsum_comp_equiv ev]
  refine finsum_congr fun H => ?_
  obtain ⟨Hm, hres, hc⟩ := hκ H
  rw [hm H, ← hres, faceSplitting_comp R' b Q Dq.levi C.coord Dq.coord Hm, hc]

end Langlands.Endoscopy.Weighted.Facet
