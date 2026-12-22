import Langlands.Endoscopy.Weighted.LeadingChambers
import Langlands.Endoscopy.Weighted.LeadingHeightMotion
import Langlands.Endoscopy.Weighted.LeadingFaceOrbit

/-! # The face terms of a leading position integral over two fields -/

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

namespace LeadingFan.Charts

/-- The factor `Φ_Q` of the face `Q` on the centralizer (Waldspurger 2009, §6.9, (14)): the
offset factor of the chamber datum of the charts for the compact `K` of the ambient position
`U`, the translation `n` of that position and the Levi offset `l₀`. -/
def faceFactor (C : f.Charts H) (Q : Finset (t.flat e ∅)) {J : Residual t v} (U : Y.At J)
    (n : rationalPoints Y.C.G) (l₀ : rationalPoints Y.M.G) : rationalPoints H.H.C.G → ℂ :=
  C.C.offsetFactor Q U.compact.K l₀ n

/-- The term of the face `Q` and the Levi space `L` of the descent (Waldspurger 2009, §6.9, the
integral `J_{v',Σ_Q,Σ_{S'}}` before (14)): the orbital integral over `T_X' \ H(F)` of the test
`ψ` at the centralizer position `D₀`, the weight `v^{S'}_{M'}` of the parabolic `S' = J Q L hd`
of the charts, and the face factor `Φ_Q`, with the discriminant factor of `X'` in `H`. -/
def faceTerm (C : f.Charts H) (Q : Finset (t.flat e ∅)) (L : Submodule ℝ (t.flat e ∅))
    (hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0)
    {J : Residual t v} (U : Y.At J) (n : rationalPoints Y.C.G) (l₀ : rationalPoints Y.M.G)
    {w : ToralPoint D ℚ} {JH : Residual u w} (D₀ : H.H.At JH) (ψ : u.grade w d → ℂ)
    (hL : (C.J Q L hd).centralizer H.y ≤ (rationalPoints.map (C.J Q L hd).j).range)
    (hΦ : ∀ l b g, C.faceFactor Q U n l₀
        (rationalPoints.map (C.J Q L hd).l l * (C.J Q L hd).unipotent b * g) =
      C.faceFactor Q U n l₀ g) : ℂ :=
  (C.J Q L hd).orbitIntegral H.y H.stabilizes hL H.measure D₀ ψ (C.faceFactor Q U n l₀) hΦ

end LeadingFan.Charts

/-- **The face terms of a pair of leading position integrals have a common block**
(Waldspurger 2009, §6.9, (14)–(17) and the end of the proof of Proposition 6.9). Take the data of
`LeadingBlockStatement` over two local fields with the same residue field, with the centralizer
elements `H.y`, `H'.y` regular. Let `l₀`, `l₀'` be Levi offsets such that, for every admissible
centralizer position `w'` and representatives `m`, `m'` carrying `w` to `w'`, the translated
representatives `map H.j m * n` and `map H'.j m' * n'` have height motions with the same endpoint
`v'` and the same common vectors `c`, `b₀`. Fix charts `C`, `C'` of one leading fan `f`, a face
`Q`, a Levi space `L` with nonzero descent coefficient, and a common linear map `p` that computes
the height of the face parabolic from the height of the parabolic `C.J Q L hd` on both sides.
Assume the stabilizer conditions, the left invariance of the face factors under these parabolics,
integrability of both face integrands, and orbit and Haar measures on the Levi and unipotent
parts. Then one leading block evaluates to both face terms. -/
def LeadingFaceBlockStatement : Prop :=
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
    s.Admissible w d → u.Admissible w d → Finite (u.grade w d) →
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
    ∃ a : LeadingBlock u (S ∩ remainingRoots R Z),
      H.Evaluates a (C.faceTerm Q L hd U n l₀ D₀ ψ hL hΦ) ∧
      H'.Evaluates a (C'.faceTerm Q L hd U' n' l₀' D₀' ψ hL' hΦ')

end Langlands.Endoscopy.Weighted.Facet
