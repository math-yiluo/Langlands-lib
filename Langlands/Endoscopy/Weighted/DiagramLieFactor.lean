import Langlands.Endoscopy.Weighted.DiagramLieProduct
import Langlands.Endoscopy.Weighted.DiagramRootCover
import Langlands.Endoscopy.Weighted.LieSplitting

/-! # Lie factor of a diagram on a matching stable orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

/-- Image in the full second torus of the point matched on the cover. -/
def DiagramAmbient.lieImage (C : DiagramAmbient P H G) (Y : K ⊗[ℤ] H.Y) : K ⊗[ℤ] G.Y :=
  C.e.baseChange K (C.h.toLinearMap.baseChange K Y)

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

theorem lieDeltaII_ne_zero {Z : K ⊗[ℤ] G.Y} (hz : q.InRootFields Z)
    (hr : ToralRegular (diagramToralPoint G K Z)) : q.lieDeltaII Z hz ≠ 0 := by
  unfold lieDeltaII
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply (map_ne_zero _).mpr
  apply div_ne_zero _ (q.b (q.index j)).ne_zero
  intro he
  exact hr j.val (congrArg Subtype.val he)

theorem lieDeltaII_unit {Z : K ⊗[ℤ] G.Y} (hz : q.InRootFields Z)
    (hu : ∀ i (z : R.rootField i), ‖z‖ = 1 → q.χ i z = 1)
    (hb : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (hx : ∀ j, ‖diagramToralPoint G K Z (G.datum.root j)‖ = 1) : q.lieDeltaII Z hz = 1 := by
  unfold lieDeltaII
  apply Finset.prod_eq_one
  intro j _
  apply hu
  rw [norm_div, hb, div_one]
  exact hx j.val

variable {Γ S₀ Y₀ A₀ : Type*} [Group Γ] [TopologicalSpace Γ] [Group S₀]
  [MulDistribMulAction Γ S₀] [MulAction Γ Y₀] [MulAction S₀ Y₀] [SMulDistribClass Γ S₀ Y₀]
  {x₀ : MulAction.fixedPoints Γ Y₀} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (p : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Γ A₀ →* ℂˣ)
  (c : DiagramRootCover C) (Y : K ⊗[ℤ] H.Y) (hz : q.InRootFields (C.lieImage Y))
  (hr : ToralRegular (diagramToralPoint E K (C.h.toLinearMap.baseChange K Y)))

/-- Lie factor on the stable orbit of a chosen rational realization of the
matched point. `χ` uses the left transporter convention. -/
def lieOrbit : LieOrbitFactor S₀ x₀ A₀ :=
  p.orbit χ (Units.mk0 (q.lieDeltaII (C.lieImage Y) hz)
    (q.lieDeltaII_ne_zero hz ((c.regular_iff _).mp hr)))

theorem lieOrbit_value (a : Transporter S₀ x₀) :
    (q.lieOrbit p χ c Y hz hr).factor (a.val • x₀.val) =
      q.lieDeltaII (C.lieImage Y) hz * (χ (lcClass (p.atTransporter a) (p.atTransporter_lc a)) : ℂ) := by
  rw [LieOrbitFactor.factor_smul, lieOrbit, LieSplitting.value]
  rfl

/-- Integral splitting data and regular reduction, without restricting
the point to the domain of the exponential. -/
theorem lieOrbit_normalization [CompactSpace Γ] {A₁ Q : Type*} [Group A₁] [Group Q]
    {φ : Monoid.End Q} (I : IntegralFrobenius Γ A₁ φ) (hl : LangSurjective φ) (f : A₁ →* A₀)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = σ • (f a))
    (hint : ∀ σ, p.e (p.raw σ) ∈ Set.range f) (hi : ∀ i ∈ I.inertia, p.raw i = 1)
    (hu : ∀ i (z : R.rootField i), ‖z‖ = 1 → q.χ i z = 1)
    (hb : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (hx : ∀ k, ‖diagramToralPoint E K (C.h.toLinearMap.baseChange K Y) (E.datum.root k)‖ = 1) :
    (q.lieOrbit p χ c Y hz hr).factor x₀.val = 1 := by
  have hu' (j) : ‖diagramToralPoint G K (C.lieImage Y) (G.datum.root j)‖ = 1 := by
    obtain ⟨k, rfl⟩ := c.idx.surjective j
    rw [DiagramAmbient.lieImage, ← c.root_value, hx]
  rw [LieOrbitFactor.factor_base, lieOrbit, LieSplitting.base, Units.val_mk0,
    q.lieDeltaII_unit hz hu hb hu', p.class_one I hl f hf he hint hi, map_one, Units.val_one, mul_one]

variable [CharZero K] (ε : rationalPoints S.toGrp) (h : DiagramFolding C)
  (hc : HasDiagramCentralizerRoots C (R.point ε))
  [IsAffineHom S.toGrp.X.hom] (X : Additive (lieKernel S.toGrp F))
  {u : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
  {v : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
  (hs : IsDiagramSplitting K C u v) (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D')
  (hx : ∀ ξ, torusDifferential K S (R.coord ξ) X =
      diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) ξ)
  (hy : Y = diagramBarredCoordinates K C (u x, (v y).1))

include h hc hs hx hy in
theorem matched_fields : q.InRootFields (C.lieImage Y) := by
  rw [hy, DiagramAmbient.lieImage, DiagramRootCover.barred_coordinates]
  exact q.inRootFields ε h hc X hs x y hx 0

include h hc hs hx hy in
/-- The base value needed in the comparison of absolute factors. -/
theorem lieOrbit_base
    (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)
    (ht : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1)
    (hne : q.lieProduct ε X ≠ 0) :
    ((q.lieOrbit p χ c Y hz hr).base : ℂ) =
      q.lieProduct ε X * (χ (lcClass p.inverse p.inverse_lc) : ℂ) := by
  rw [lieOrbit, LieSplitting.base, Units.val_mk0]
  congr 1
  have he : C.lieImage Y = diagramSecondCoordinates K C (u x, (v y).1, 0) := by
    rw [hy, DiagramAmbient.lieImage, DiagramRootCover.barred_coordinates]
  generalize C.lieImage Y = Z at hz he ⊢
  subst Z
  exact q.lieDeltaII_eq ε h hc X hs x y hx 0 ha ht hne

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
