import Langlands.Endoscopy.Weighted.LeadingSquare
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof

/-! # Toral computations in a square of leading centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {M : Chart S P}

local notation "Ω" => SeparableClosure F

/-- A rational vector with prescribed toral coordinate and no root terms. -/
def Chart.ToralAt (C : Chart R P) (z : RationalLie.Space C.G) (Z₀ : ToralPoint D B.tameField) : Prop :=
  (GeometricLie.extend Ω C.G z).val = C.expand (B.geometricPoint Z₀, 0)

namespace Chart.ToralAt

variable {z x : RationalLie.Space C.G} {Z₀ X₀ : ToralPoint D B.tameField}

theorem coords (hz : C.ToralAt z Z₀) (f : C.Coordinates) : f.coords z = (Z₀, 0) := by
  have h := C.expand.injective ((f.spec z).trans hz)
  exact Prod.ext (LinearMap.ext fun χ => Subtype.ext (congrArg (fun y => y.1 χ) h))
    (funext fun a => Subtype.ext (congrArg (fun y => y.2 a) h))

theorem add (hz : C.ToralAt z Z₀) (hx : C.ToralAt x X₀) : C.ToralAt (z + x) (Z₀ + X₀) := by
  change lieKernelMapLinear C.G (Algebra.ofId F Ω) (z + x) = _
  rw [map_add]
  change (GeometricLie.extend Ω C.G z).val + (GeometricLie.extend Ω C.G x).val = _
  unfold Chart.ToralAt at hz hx
  rw [hz, hx, ← map_add, Prod.mk_add_mk, zero_add]
  rfl

theorem map {l : S ⊆ R} {j : M.G ⟶ C.G} {y : RationalLie.Space M.G}
    (hy : M.ToralAt y X₀) (hj : C.Restricts M l j) : C.ToralAt (Lie.targetMapLinear j F y) X₀ := by
  have he : insertRoots l (0 : S → Ω) = 0 := by
    funext a
    simp [insertRoots]
  calc
    _ = Lie.targetMapLinear j Ω (GeometricLie.extend Ω M.G y).val :=
      (lieKernelHomLinear_map j (Algebra.ofId F Ω) y).symm
    _ = _ := by unfold Chart.ToralAt at hy; rw [hy, hj.expand, he]

theorem inToralCoordinates (hz : C.ToralAt z Z₀) :
    InToralCoordinates R (B.geometricPoint Z₀) C.G z := by
  obtain ⟨ξ, ht, h⟩ := C.toral (B.geometricPoint Z₀)
  exact ⟨C.p.toSplitPinning, C.L, C.g, ξ, ht, Eq.trans hz h⟩

end Chart.ToralAt

variable {t : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}

namespace Inherited

/-- Rechart the ambient group by the original toral conjugator in the Levi. -/
def LeadingInput.orbitChart (o : Y.LeadingInput d Z) : Chart R P :=
  Y.C.rechart (o.g ≫ Y.i.hom.hom)

theorem LeadingInput.toral_ambient (o : Y.LeadingInput d Z) :
    ∃ Z₀ X₀ : ToralPoint D B.tameField, LeadingPair P.graded R Z₀ X₀ d Z ∧
      o.orbitChart.ToralAt (Lie.targetMapLinear Y.i F o.z) Z₀ ∧
      o.orbitChart.ToralAt (Lie.targetMapLinear Y.i F o.x) X₀ ∧
      (Y.M.rechart o.g).ToralAt o.x X₀ := by
  obtain ⟨Z₀, X₀, h, hz, hx⟩ := o.toral
  have hz' : (Y.M.rechart o.g).ToralAt o.z Z₀ := hz
  have hx' : (Y.M.rechart o.g).ToralAt o.x X₀ := hx
  exact ⟨Z₀, X₀, h, hz'.map (Y.levi.rechart o.g), hx'.map (Y.levi.rechart o.g), hx⟩

namespace LeadingSquare

variable {o : Y.LeadingInput d Z} {D₀ : Inherited u (S ∩ remainingRoots R Z) W w₀ e P}
  (L : LeadingSquare o D₀)

theorem image_residual : Lie.targetMapLinear L.j F (Lie.targetMapLinear D₀.i F L.y) =
    Lie.targetMapLinear Y.i F o.x := by
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, L.square,
    Lie.targetMapLinear_comp, LinearMap.comp_apply, L.residual]

theorem toral_residual {X₀ : ToralPoint D B.tameField}
    (hx : (Y.M.rechart o.g).ToralAt o.x X₀) :
    (D₀.C.rechart (L.h ≫ D₀.i.hom.hom)).ToralAt (Lie.targetMapLinear D₀.i F L.y) X₀ := by
  have hy : (D₀.M.rechart L.h).ToralAt L.y X₀ := by
    have : Mono L.i.hom.hom := L.levi_closed.mono_overHom
    unfold Chart.ToralAt at hx ⊢
    apply Lie.targetMapLinear_injective L.i Ω
    rw [L.torus, ← hx, ← L.residual]
    exact lieKernelHomLinear_map L.i (Algebra.ofId F Ω) L.y
  exact hy.map (D₀.levi.rechart L.h)

/-- Compute the discriminant in the two original orbit charts. -/
theorem discriminant (hd : LeadingDiscriminantStatement.{i,x,y,u,r}) :
    lieDiscriminantFactor F (Lie.targetMapLinear Y.i F (o.z + o.x)) =
      leadingMultiplier (Nat.card k) R d Z *
        lieDiscriminantFactor F (Lie.targetMapLinear D₀.i F L.y) := by
  obtain ⟨Z₀, X₀, h, hz, hx, hx'⟩ := o.toral_ambient
  rw [map_add]
  exact (hd P h).2.2 _ _ (hz.add hx).inToralCoordinates (L.toral_residual hx').inToralCoordinates

/-- The subsystem calculation in the orbit chart identifies the two stabilizers. -/
theorem stabilizer_match (hsub : LeadingSubsystemStatement.{i,x,y,r,u})
    (hd : LeadingDiscriminantStatement.{i,x,y,u,r})
    {t' : Transport R k} (ht : o.orbitChart.Realizes t')
    (hW : IsUnit (Nat.card Y.C.p.toSplitPinning.rootDatum.weylGroup : Ω)) : L.Matches := by
  obtain ⟨Z₀, X₀, h, hz, hx, _⟩ := o.toral_ambient
  let f := (coordinatesStatement ht).some
  have hc := (hsub f hW (S := remainingRoots R Z) (fun _ ha => ha.1)
    _ Z₀ (hz.coords f) h.central L.j L.ambient_closed L.ambient).2.2
  unfold Matches
  rw [map_add, ← L.image_residual]
  exact hc _ X₀ ((congrArg f.coords L.image_residual).trans (hx.coords f)) (hd P h).1

end LeadingSquare
end Inherited
end Langlands.Endoscopy.Weighted.Facet
