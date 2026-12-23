import Langlands.Endoscopy.Weighted.FacetFaceTop

/-! # The cell decomposition of the inner face terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- **The inner face terms as combinations of slice integrals in the Levi** (Waldspurger 2009,
§5.3, proof of Lemme 5.1, pp. 1787–1791, steps (3)–(9)). Let `J`, `J'` be parabolics `Q` with
Levi `L` (roots `T`) over the two local fields `F`, `F'`, let `L`, `L'` be slices of them, and let
`Q`, `Q'` be families of parabolics splitting the face weights of `J`, `J'` along the inner faces
`a j` (`J.Splits Q`, `J'.Splits Q'`). For each inner face `j` (a face `Σ_{Q'} ≠ Σ_Q`, with Levi
roots `(a j).levi`) there are

* a number `m` of cells (the double cosets of Lemme 3.11 used to decompose the integral over
  `T_X \ L_d`) and, for each cell `c`, roots `q₂ c`, a position `v' c` (the point `n_R(v)`), a
  transport `s₂ c` on the Levi roots of the face, a residual group `Z₂ c`, a test `ψ₂ c` (in the
  source, the test `ν₃` of (9), obtained from `ν` through `ν₁` of (4), `ν₂` of (6), built with
  the kernel `u^Q_{Q'}` and the masses `μ_{Q',v'}`, and the projection `ψ ↦ ψ_{Q'∩L}`) and a
  coefficient `κ c` (in the source, the constant `c₂` of (9), up to the normalization of the
  integral; by 4.1 it does not depend on the field), all the same for both fields;
* the positions `v' c` are positions of `s`, the grades of `s` and `s₂ c` at `v' c` and depth `d`
  are finite, and `v' c` is admissible for `s` at depth `d` when `v` is admissible for `t`;
* over `F`, parabolics `J₂ c` of the ambient datum `L.inherited` of the slice with Levi roots
  those of the face (the parabolic `Q'_d ∩ L_d` of `L_d`), slices `L₂ c` of them, and compacts
  `U₂ c` at `Z₂ c` (the groups `L_{d,v'}`), such that on every regular orbit `z` and for every
  orbit measure the inner term `L.innerTerm … Q U i ψ j` of the face equals
  `∑ c, κ c * (L₂ c).integral … (U₂ c) refl (ψ₂ c)`: the normalized integral over `L_{d,v'}` of
  the weighted orbital integrals in `L` for the parabolic `Q'_d ∩ L_d` at the test `ψ₂ c`
  (expression (9) of the source, which has the form of Lemme 5.1(ii) for the data
  `D_L`, `D_{L'}`, `Σ_{Q'} ∩ Σ_L`, the weight `v^{Q'}_M` agreeing on `L_d` with `v^{Q'∩L}_M`);
* the same over `F'`, for `L'` and `Q'`, with the same cell data.

The hypotheses are those of `FaceAverageStatement`. -/
def FaceCellsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {s : Transport T k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v → Finite (t₀.grade v d) →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    Finite (s.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      {J : Y.Parabolic T q} {J' : Y'.Parabolic T q}
      (L : J.Slice s v d) (L' : J'.Slice s v d)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀')
      (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
      {b : ℕ} {a : Fin b → InnerFace S T q}
      (Q : ∀ j, Y.Parabolic (a j).levi (a j).roots)
      (Q' : ∀ j, Y'.Parabolic (a j).levi (a j).roots),
      J.Splits Q → J'.Splits Q' → ∀ j,
    ∃ (m : ℕ) (q₂ : Fin m → Set D.I) (v' : Fin m → ToralPoint D ℚ)
      (s₂ : Fin m → Transport (a j).levi k) (Z₂ : ∀ c, Residual s (v' c))
      (ψ₂ : ∀ c, s.flat e (a j).levi → Equiv.Perm (s.grade (v' c) d) → (s₂ c).grade (v' c) d → ℂ)
      (κ : Fin m → ℂ),
      (∀ c, s.Position (v' c)) ∧ (∀ c, Finite (s.grade (v' c) d)) ∧
      (∀ c, Finite ((s₂ c).grade (v' c) d)) ∧
      (t.Admissible v d → ∀ c, s.Admissible (v' c) d) ∧
      (∃ (J₂ : ∀ c, L.inherited.Parabolic (a j).levi (q₂ c))
          (L₂ : ∀ c, (J₂ c).Slice (s₂ c) (v' c) d) (U₂ : ∀ c, L.inherited.At (Z₂ c)),
        ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
        ∀ (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
          (m₀ : OrbitMeasure J.model (J.point z)),
        ∃ (hz₂ : ∀ c, (J₂ c).centralizer z ≤ (rationalPoints.map (J₂ c).j).range)
          (m₂ : ∀ c, OrbitMeasure (J₂ c).model ((J₂ c).point z)),
          L.innerTerm z hz m₀ Q U i ψ j = ∑ c, κ c * (L₂ c).integral z (hz₂ c) (m₂ c) (U₂ c)
            (Inherited.At.Inclusion.refl (U₂ c)) (ψ₂ c)) ∧
      (∃ (J₂' : ∀ c, L'.inherited.Parabolic (a j).levi (q₂ c))
          (L₂' : ∀ c, (J₂' c).Slice (s₂ c) (v' c) d) (U₂' : ∀ c, L'.inherited.At (Z₂ c)),
        ∀ z : RationalLie.Space Y'.M.G, Y'.M.RegularIn R z →
        ∀ (hz : J'.centralizer z ≤ (rationalPoints.map J'.j).range)
          (m₀ : OrbitMeasure J'.model (J'.point z)),
        ∃ (hz₂ : ∀ c, (J₂' c).centralizer z ≤ (rationalPoints.map (J₂' c).j).range)
          (m₂ : ∀ c, OrbitMeasure (J₂' c).model ((J₂' c).point z)),
          L'.innerTerm z hz m₀ Q' U' i' ψ j = ∑ c, κ c * (L₂' c).integral z (hz₂ c) (m₂ c) (U₂' c)
            (Inherited.At.Inclusion.refl (U₂' c)) (ψ₂ c))

end Langlands.Endoscopy.Weighted.Facet
