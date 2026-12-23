import Langlands.Endoscopy.Weighted.LeadingToralSquare
import Langlands.GroupScheme.Lie.ElementCentralizerTangent

/-! # Aligning a square with the leading position expansion -/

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
  {Z : ToralPoint D (AlgebraicClosure k)} {d : ℚ}

local notation "Ω" => SeparableClosure F

theorem Chart.Restricts.map_torus {l : S ⊆ R} {j : M.G ⟶ C.G} (hj : C.Restricts M l j)
    (X : ToralPoint D Ω) : Lie.targetMapLinear j Ω (M.expand (X, 0)) = C.expand (X, 0) := by
  have he : insertRoots l (0 : S → Ω) = 0 := by funext a; simp [insertRoots]
  rw [hj.expand, he]

/-- At every position a purely toral vector has the same leading term. -/
theorem Chart.ToralAt.leading {z : RationalLie.Space C.G} {Z₀ : ToralPoint D B.tameField}
    (hz : C.ToralAt z Z₀) (h : ToralLeading P.graded Z₀ d Z) (f : C.Coordinates)
    (w : ToralPoint D ℚ) : ∃ hw : z ∈ f.lattice w d, f.leading w d ⟨z, hw⟩ = (Z, 0) := by
  have he := hz.coords f
  have hw : z ∈ f.lattice w d := by
    constructor
    · intro χ
      rw [he]
      exact (h.2 χ).choose
    · intro a
      rw [he]
      exact zero_mem _
  refine ⟨hw, Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)⟩
  · obtain ⟨hx,hx'⟩ := h.2 χ
    exact (congrArg (P.graded.reduce d)
      (show (⟨(f.coords z).1 χ, hw.1 χ⟩ : P.graded.piece d) = ⟨Z₀ χ, hx⟩ from
        Subtype.ext (congrArg (fun y => y.1 χ) he))).trans hx'
  · have hz' : (⟨(f.coords z).2 a, hw.2 a⟩ : P.graded.piece (rootDepth w d a)) = 0 :=
      Subtype.ext (congrArg (fun y => y.2 a) he)
    exact (congrArg (P.graded.reduce _) hz').trans (map_zero _)

namespace Inherited.LeadingSquare

variable {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {o : Y.LeadingInput d Z}
  {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}
  {D₀ : Inherited u (S ∩ remainingRoots R Z) W w₀ e P}
  (L : LeadingSquare o D₀)

/-- Lift the image of the leading term to the tangent space of its centralizer. -/
def leadingLift : RationalLie.Space D₀.C.G := Additive.ofMul
  (Lie.elementCentralizerTangentFactor (Lie.targetMapLinear Y.i F o.z).toMul L.j L.ambient)

theorem map_leadingLift : Lie.targetMapLinear L.j F L.leadingLift = Lie.targetMapLinear Y.i F o.z :=
  congrArg Additive.ofMul (Lie.targetMap_elementCentralizerTangentFactor _ L.j L.ambient)

theorem fixes_leadingLift (a : rationalPoints D₀.C.G) : a • L.leadingLift = L.leadingLift := by
  have : Mono L.j.hom.hom := L.ambient_closed.mono_overHom
  apply Lie.targetMapLinear_injective L.j F
  rw [GeometricLie.target_smul, L.map_leadingLift, L.fixes]

variable {l : remainingRoots R Z ⊆ R} {g : GeometricLie.Points (SeparableClosure F) Y.M.G}
  (hj : (Y.C.rechart (g ≫ Y.i.hom.hom)).Restricts D₀.C l L.j)

include hj in
/-- Compare the ambient torus in the original orbit chart to the one in
which the centralizer is a chart restriction. -/
theorem orbit_expansion (X : ToralPoint D Ω) : o.orbitChart.expand (X, 0) =
    adjoint Y.C.G Ω ((L.h ≫ D₀.i.hom.hom) ≫ L.j.hom.hom)
      ((Y.C.rechart (g ≫ Y.i.hom.hom)).expand (X, 0)) := by
  calc
    _ = Lie.targetMapLinear Y.i Ω ((Y.M.rechart o.g).expand (X, 0)) :=
      ((Y.levi.rechart o.g).map_torus X).symm
    _ = Lie.targetMapLinear L.j Ω (Lie.targetMapLinear D₀.i Ω ((D₀.M.rechart L.h).expand (X, 0))) := by
      rw [← L.torus, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← L.square,
        Lie.targetMapLinear_comp, LinearMap.comp_apply]
    _ = Lie.targetMapLinear L.j Ω
        ((D₀.C.rechart (L.h ≫ D₀.i.hom.hom)).expand (X, 0)) :=
      congrArg (Lie.targetMapLinear L.j Ω) ((D₀.levi.rechart L.h).map_torus X)
    _ = _ := (lieKernelHomLinear_adjoint L.j (L.h ≫ D₀.i.hom.hom)
      (D₀.C.expand (X, 0))).trans (congrArg (adjoint Y.C.G Ω _) (hj.map_torus X))

include hj in
theorem toral_leading {Z₀ : ToralPoint D B.tameField}
    (hz : o.orbitChart.ToralAt (Lie.targetMapLinear Y.i F o.z) Z₀) :
    (Y.C.rechart (g ≫ Y.i.hom.hom)).ToralAt (Lie.targetMapLinear Y.i F o.z) Z₀ := by
  let a := L.h ≫ D₀.i.hom.hom
  let b := a ≫ L.j.hom.hom
  have hfix : adjoint Y.C.G Ω b (GeometricLie.extend Ω Y.C.G (Lie.targetMapLinear Y.i F o.z)).val =
      (GeometricLie.extend Ω Y.C.G (Lie.targetMapLinear Y.i F o.z)).val :=
    (Lie.mem_elementCentralizer_adjoint_iff Y.C.G _ b).mp (L.ambient.pointsEquiv _ a).property
  have he := hfix.trans (Eq.trans hz (L.orbit_expansion hj _))
  have h' := congrArg (adjoint Y.C.G Ω b⁻¹) he
  change adjoint Y.C.G Ω b⁻¹ (adjoint Y.C.G Ω b _) =
    adjoint Y.C.G Ω b⁻¹ (adjoint Y.C.G Ω b _) at h'
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h'
  exact h'

include hj in
theorem leadingLift_toral {Z₀ : ToralPoint D B.tameField}
    (hz : o.orbitChart.ToralAt (Lie.targetMapLinear Y.i F o.z) Z₀) :
    D₀.C.ToralAt L.leadingLift Z₀ := by
  have : Mono L.j.hom.hom := L.ambient_closed.mono_overHom
  unfold Chart.ToralAt
  apply Lie.targetMapLinear_injective L.j Ω
  refine Eq.trans ?_ (hj.map_torus (B.geometricPoint Z₀)).symm
  calc
    _ = (GeometricLie.extend Ω Y.C.G (Lie.targetMapLinear L.j F L.leadingLift)).val :=
      lieKernelHomLinear_map L.j (Algebra.ofId F Ω) L.leadingLift
    _ = _ := by rw [L.map_leadingLift]; exact L.toral_leading hj hz

include hj in
theorem orbit : LeadingOrbit (Y.C.rechart (g ≫ Y.i.hom.hom)) D₀.C L.j
    (Lie.targetMapLinear Y.i F o.z) (Lie.targetMapLinear Y.i F (o.z + o.x)) d Z := by
  obtain ⟨Z₀, X₀, h, hz, hx, _⟩ := o.toral_ambient
  refine ⟨L.ambient, Z₀, X₀, L.h ≫ D₀.i.hom.hom, h, L.toral_leading hj hz, ?_⟩
  rw [map_add]
  exact Eq.trans (hz.add hx) (L.orbit_expansion hj _)

include hj in
/-- Build all the data needed in the position expansion. -/
theorem aligned (hs : L.Matches) (hd : LeadingDiscriminantStatement.{i,x,y,u,r})
    {s : Transport R k} (ht : (Y.C.rechart (g ≫ Y.i.hom.hom)).Realizes s)
    (hm : Y.M.MaxApartment) : (centralized hs).Aligned l s g := by
  obtain ⟨Z₀, _, h, hz, _⟩ := o.toral_ambient
  exact ⟨ht, hj, hm, L.orbit hj,
    ⟨L.leadingLift, L.map_leadingLift, L.fixes_leadingLift,
      (L.leadingLift_toral hj hz).leading h.leading D₀.f⟩,
    hs, haar hs, L.discriminant hd⟩

end Inherited.LeadingSquare
end Langlands.Endoscopy.Weighted.Facet
