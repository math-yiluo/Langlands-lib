import Langlands.Endoscopy.Weighted.FacetTransporter
import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.ToralOrbit

/-! # Geometric change of torus in a rational chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

namespace Chart

private def conjugateLinear (C : Chart R P) (g : GeometricLie.Points Ω C.G) :
    Additive (lieKernel C.G Ω) ≃ₗ[Ω] Additive (lieKernel C.G Ω) :=
  LinearEquiv.ofLinearMap (adjoint C.G Ω g) (adjoint C.G Ω g⁻¹)
    (by
      change adjoint C.G Ω g * adjoint C.G Ω g⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one])
    (by
      change adjoint C.G Ω g⁻¹ * adjoint C.G Ω g = 1
      rw [← map_mul, inv_mul_cancel, map_one])

local instance rootsFinite : Fintype R := Fintype.ofFinite R

/-- Change the geometric torus and all its coordinates by conjugation.
The rational group and its reference pinning stay fixed. -/
def rechart (C : Chart R P) (g : GeometricLie.Points Ω C.G) : Chart R P where
  G := C.G
  redG := C.redG
  p := C.p
  L := C.L
  g := g * C.g
  raw := C.raw
  nonzero := C.nonzero
  mem := C.mem
  expand := C.expand.trans (conjugateLinear C g)
  toral X := by
    obtain ⟨ξ, hξ, he⟩ := C.toral X
    refine ⟨ξ, hξ, ?_⟩
    change adjoint C.G Ω g (C.expand (X, 0)) = _
    rw [he, map_mul, Module.End.mul_apply]
  roots z := by
    change adjoint C.G Ω g (C.expand (0, z)) = _
    rw [C.roots, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_mul, Module.End.mul_apply]

theorem rechart_expand (C : Chart R P) (m₀ : GeometricLie.Points Ω C.G)
    (X : ToralPoint D Ω) (z : R → Ω) :
    (C.rechart m₀).expand (X, z) = adjoint C.G Ω m₀ (C.expand (X, z)) := rfl

theorem rechart_point (C : Chart R P) (m₀ : GeometricLie.Points Ω C.G)
    (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp Ω) :
    (C.rechart m₀).point t = m₀ * C.point t * m₀⁻¹ := by
  simp only [point, rechart, mul_inv_rev, mul_assoc]

theorem rechart_bound (C : Chart R P) (m₀ : GeometricLie.Points Ω C.G)
    (w : ToralPoint D ℚ) (d : ℚ) (X : Additive (lieKernel C.G Ω)) :
    (C.rechart m₀).splitBound w d X ↔ C.splitBound w d (adjoint C.G Ω m₀⁻¹ X) := Iff.rfl

variable {C : Chart R P} {M : Chart S P}

theorem Restricts.rechart {h : S ⊆ R} {j : M.G ⟶ C.G} (hj : C.Restricts M h j)
    (m : GeometricLie.Points Ω M.G) :
    (C.rechart (m ≫ j.hom.hom)).Restricts (M.rechart m) h j where
  closed := hj.closed
  torus a := by
    obtain ⟨b, hb, hχ⟩ := hj.torus a
    refine ⟨b, ?_, hχ⟩
    rw [M.rechart_point, C.rechart_point, MonObj.mul_comp, MonObj.mul_comp,
      GrpObj.inv_comp, hb]
  expand X z := by
    exact (lieKernelHomLinear_adjoint j m (M.expand (X, z))).trans
      (congrArg (adjoint C.G Ω (m ≫ j.hom.hom)) (hj.expand X z))

theorem NormalizedBy.rechart {W : Words U} (h : C.NormalizedBy W)
    (m₀ : GeometricLie.Points Ω C.G) :
    (C.rechart m₀).NormalizedBy W := by
  obtain ⟨E, hsub, j, hw, hj⟩ := h
  exact ⟨E.rechart (m₀ ≫ j.hom.hom), hsub, j, hw, hj.rechart m₀⟩

/-- The geometric displacement of a rational move from the original
apartment to the apartment with conjugator `g`. -/
structure CarriesTo (C : Chart R P) (g : GeometricLie.Points Ω C.G)
    (v w : ToralPoint D ℚ) (n : rationalPoints C.G) : Prop where
  height (χ : rationalCharacters C.G) :
    LocalField.algebraicExtensionAddValuation F Ω
      (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F Ω) (g ≫ χ.toMul.hom.hom)).val +
      (valuationHeight C.G n χ : WithTop ℝ) =
        (((w - v) (LeviHeight.restrict C.p C.L χ) : ℚ) : ℝ)
  bounds (d : ℚ) (X : Additive (lieKernel C.G Ω)) :
    (C.rechart g).splitBound w d (adjoint C.G Ω
      (Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G n)) X) ↔
      C.splitBound v d X

end Chart

/-- Corresponding normalizer products in a subgroup give the same change
of absolute descent on every root of the ambient charts. -/
def FacetRechartStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ {M : Chart S P} {M' : Chart S Q} (h : S ⊆ R) (i : M.G ⟶ C.G) (j : M'.G ⟶ E.G),
    C.Restricts M h i → E.Restricts M' h j →
  ∀ (g : GeometricLie.Points (SeparableClosure F) M.G)
    (g' : GeometricLie.Points (SeparableClosure L) M'.G), M.PairedTransporters M' g g' →
    ∃ s : Transport R k, (C.rechart (g ≫ i.hom.hom)).Realizes s ∧
      (E.rechart (g' ≫ j.hom.hom)).Realizes s ∧
      ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S

end Langlands.Endoscopy.Weighted.Facet
