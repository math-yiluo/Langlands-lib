import Langlands.Endoscopy.Weighted.LeadingFaceBlock
import Langlands.Endoscopy.Weighted.LeadingFixedBlock

/-! # The face terms of a leading position integral at the given test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open ActionOrbital
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {f : LeadingFan t S u e}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (K : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient K) := borel _

/-- **The face terms of a pair of leading position integrals at the given test**
(Waldspurger 2009, §6.9, (14)–(17) and the end of the proof of Proposition 6.9). The hypotheses
are those of `LeadingFaceBlockStatement`. The conclusion is sharper: the two face terms are
evaluated by one leading block whose position is `w`, whose depth is `d` and whose leading test
is the given `ψ` (`Inherited.Centralized.CommonAt`). Only its coefficient and its list of proper
Levi corrections are existentially quantified. -/
def LeadingFaceCommonStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Admissible v₀ 0 → t.Admissible v d → Finite (t.grade v d) →
  ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Z : ToralPoint D (AlgebraicClosure k)}, ∀ h : remainingRoots R Z ⊂ R,
  ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
  ∀ {J : Residual t v} (U : Y.At J) (U' : Y'.At J),
  ∀ {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}
    {H : Inherited.Centralized o u w₀} {H' : Inherited.Centralized o' u w₀}
    {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G}
    {g' : GeometricLie.Points (SeparableClosure F') Y'.M.G},
    u.Invariant e → u.Admissible w₀ 0 → Y.M.PairedTransporters Y'.M g g' → s.Restricts u h.1 →
    H.H.M.PairedTransporters H'.H.M H.h H'.h →
    (∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) →
    H.Aligned h.1 s g → H'.Aligned h.1 s g' →
    H.H.M.RegularIn (remainingRoots R Z) H.y → H'.H.M.RegularIn (remainingRoots R Z) H'.y →
  ∀ {w : ToralPoint D ℚ} {JH : Residual u w} (D₀ : H.H.At JH) (D₀' : H'.H.At JH)
    (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G) (ψ : u.grade w d → ℂ),
    s.Admissible w d → ∀ (hw : u.Admissible w d) (hf : Finite (u.grade w d)),
    Y.C.CarriesTo (g ≫ Y.i.hom.hom) v w n → Y'.C.CarriesTo (g' ≫ Y'.i.hom.hom) v w n' →
  ∀ (l₀ : rationalPoints Y.M.G) (l₀' : rationalPoints Y'.M.G),
    (∀ (w' : ToralPoint D ℚ), u.Admissible w' d →
      ∀ (m : rationalPoints H.H.C.G) (m' : rationalPoints H'.H.C.G),
        H.H.C.Carries w w' m → H'.H.C.Carries w w' m' →
        ∃ (v' : ToralPoint D ℚ) (c : t.flat e S) (b₀ : t.flat e R), t.Admissible v' d ∧
          HeightMotion (C := Y.C) (M := Y.M) Y.i l₀ (rationalPoints.map H.j m * n) v v' c b₀ ∧
          HeightMotion (C := Y'.C) (M := Y'.M) Y'.i l₀' (rationalPoints.map H'.j m' * n')
            v v' c b₀) →
  ∀ (f : LeadingFan t S u e) (C : f.Charts H) (C' : f.Charts H')
    (Q : Finset (t.flat e ∅)) (hQ : Q ∈ faces f.r f.b) (L : Submodule ℝ (t.flat e ∅))
    (hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0)
    (p : u.flat e (f.Tl Q L) → u.flat e (f.Tg Q ∩ remainingRoots R Z)),
    (∀ x, (C.face Q hQ).Hq.heightVector x = p ((C.J Q L hd).heightVector x)) →
    (∀ x, (C'.face Q hQ).Hq.heightVector x = p ((C'.J Q L hd).heightVector x)) →
  ∀ (hL : (C.J Q L hd).centralizer H.y ≤ (rationalPoints.map (C.J Q L hd).j).range)
    (hL' : (C'.J Q L hd).centralizer H'.y ≤ (rationalPoints.map (C'.J Q L hd).j).range)
    (hΦ : ∀ l b x, C.faceFactor Q U n l₀
        (rationalPoints.map (C.J Q L hd).l l * (C.J Q L hd).unipotent b * x) =
      C.faceFactor Q U n l₀ x)
    (hΦ' : ∀ l b x, C'.faceFactor Q U' n' l₀'
        (rationalPoints.map (C'.J Q L hd).l l * (C'.J Q L hd).unipotent b * x) =
      C'.faceFactor Q U' n' l₀' x),
    Integrable ((C.J Q L hd).faceIntegrand H.y H.stabilizes hL D₀ ψ (C.faceFactor Q U n l₀) hΦ)
      H.measure.ν →
    Integrable ((C'.J Q L hd).faceIntegrand H'.y H'.stabilizes hL' D₀' ψ
      (C'.faceFactor Q U' n' l₀') hΦ') H'.measure.ν →
  ∀ (_ : OrbitMeasure (C.J Q L hd).model ((C.J Q L hd).point H.y))
    (_ : OrbitMeasure (C'.J Q L hd).model ((C'.J Q L hd).point H'.y))
    (du : Measure (rationalPoints (C.J Q L hd).U)) (du' : Measure (rationalPoints (C'.J Q L hd).U)),
    du.IsHaarMeasure → du'.IsHaarMeasure →
    H.CommonAt H' hw hf ψ (C.faceTerm Q L hd U n l₀ D₀ ψ hL hΦ)
      (C'.faceTerm Q L hd U' n' l₀' D₀' ψ hL' hΦ')

/-- The sharper per-face statement gives `LeadingFaceBlockStatement`: forget the position,
depth and test of the common block. -/
theorem leadingFaceBlock_of_common (h : LeadingFaceCommonStatement.{i,x,y,r,u,u',w}) :
    LeadingFaceBlockStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he hbase hv hf Y Y' Z hZ o o' hpair J U U' u w₀ H H' s g g'
    hu hw₀ hg hs hh hweyl M M' hy hy' w JH D₀ D₀' n n' ψ hsw hw hfw hn hn' l₀ l₀' hm
    f C C' Q hQ L hd p hp₁ hp₂ hL hL' hΦ hΦ' hI hI' mL mL' du du' hdu hdu'
  exact (h hp hr he hbase hv hf hZ o o' hpair U U' hu hw₀ hg hs hh hweyl M M' hy hy'
    D₀ D₀' n n' ψ hsw hw hfw hn hn' l₀ l₀' hm f C C' Q hQ L hd p hp₁ hp₂ hL hL' hΦ hΦ' hI hI'
    mL mL' du du' hdu hdu').exists_block

end Langlands.Endoscopy.Weighted.Facet
