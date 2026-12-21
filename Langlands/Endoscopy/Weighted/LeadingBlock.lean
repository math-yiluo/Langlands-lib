import Langlands.Endoscopy.Weighted.LeadingPieces

/-! # From the weight decomposition at one position to leading localization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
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
  {P : TameGrading B} {M : Chart S P}

/-- Apply one multiplier to both the centralizer and all the Levi terms. -/
def LeadingBlock.scale (a : LeadingBlock t S) (c : ℝ) : LeadingBlock t S :=
  { a with
    coefficient := (c : ℂ) * a.coefficient
    lower := fun j => { a.lower j with coefficient := (c : ℂ) * (a.lower j).coefficient }
    lower_admissible := a.lower_admissible }

namespace Inherited

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ : ToralPoint D ℚ}

private def Lower.changeCoefficient {a : Correction t S} (L : Y.Lower a) (c : ℂ) :
    Y.Lower { a with coefficient := c } :=
  ⟨L.L, L.b, L.j, L.l, L.inclusion, L.levi, L.realizes, L.restricts, L.retains, L.coords,
    L.range_eq, L.base, L.compact, L.parabolics⟩

theorem Centralized.Evaluates.scale {H : Centralized o u w₀} {a : LeadingBlock u (S ∩ T)}
    {z : ℂ} (hz : H.Evaluates a z) (c : ℝ) : H.Evaluates (a.scale c) (c • z) := by
  obtain ⟨h, L, hl, m, rfl⟩ := hz
  refine ⟨h, fun j => (L j).changeCoefficient (c * (a.lower j).coefficient), hl, m, ?_⟩
  rw [Complex.real_smul, mul_add, Finset.mul_sum]
  simp only [← mul_assoc]
  rfl

end Inherited

/-- Evaluate one pair of position integrals with a single common block.
The integrals still carry the ambient weight on the left of this comparison. -/
def LeadingBlockStatement : Prop :=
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
  ∀ (L : H.Aligned h.1 s g) (L' : H'.Aligned h.1 s g')
    {w : ToralPoint D ℚ} {JH : Residual u w} (D₀ : H.H.At JH) (D₀' : H'.H.At JH)
    (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G) (ψ : u.grade w d → ℂ),
    s.Admissible w d → u.Admissible w d → Finite (u.grade w d) →
    Y.C.CarriesTo (g ≫ Y.i.hom.hom) v w n → Y'.C.CarriesTo (g' ≫ Y'.i.hom.hom) v w n' →
    L.PositionIntegrable U n D₀ ψ → L'.PositionIntegrable U' n' D₀' ψ →
    ∃ a : LeadingBlock u (S ∩ remainingRoots R Z),
      H.Evaluates a (L.positionValue U n D₀ ψ) ∧ H'.Evaluates a (L'.positionValue U' n' D₀' ψ)

/-- Sum the common blocks, absorbing the lost-root multiplier and the inverse
of the centralizer compact mass into the coefficients of each block. -/
theorem leadingLocalization_of_pieces
    (hcentral : LeadingCentralizerStatement.{i,x,y,r,u,u',w})
    (hpieces : LeadingPiecesStatement.{i,x,y,r,u,u',w})
    (hblock : LeadingBlockStatement.{i,x,y,r,u,u',w}) :
    LeadingLocalizationStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he hbase hv hf Y Y' Z h o o' hpair J U U' φ hφ
  obtain ⟨u, w₀, H, H', s, g, g', hu, hw₀, hh, hg, hs, hweyl, L, L'⟩ :=
    hcentral hp hr he hbase h o o' hpair
  obtain ⟨m, w, JH, D₀, D₀', p, p', ψ, hdata, hleft, hright⟩ :=
    hpieces hp hr he hbase hv hf h o o' hpair U U' φ hφ hu hw₀ hg hs L L'
  have each (i : Fin m) : ∃ a : LeadingBlock u (S ∩ remainingRoots R Z),
      H.Evaluates a (L.positionValue U (p i) (D₀ i) (ψ i)) ∧
      H'.Evaluates a (L'.positionValue U' (p' i) (D₀' i) (ψ i)) := by
    obtain ⟨hsw, huw, hfin, hn, hn', _, hi, hi'⟩ := hdata i
    exact hblock hp hr he hbase hv hf h o o' hpair U U' hu hw₀ hg hs hh hweyl L L'
      (D₀ i) (D₀' i) (p i) (p' i) (ψ i) hsw huw hfin hn hn' hi hi'
  choose a ha ha' using each
  let c (i : Fin m) := leadingMultiplier (Nat.card k) R d Z / (D₀ i).volume
  refine ⟨u, w₀, H, H', hu, hw₀, hh, m, fun i => (a i).scale (c i), ?_, ?_⟩
  · exact ⟨_, fun i => (ha i).scale (c i), hleft⟩
  · refine ⟨_, fun i => (ha' i).scale (c i), hright.trans ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨_, _, _, _, _, hvol, _, _⟩ := hdata i
    dsimp only [c]
    rw [hvol]

end Langlands.Endoscopy.Weighted.Facet
