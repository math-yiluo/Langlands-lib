import Langlands.Endoscopy.Weighted.DiagramCoordinateMap
import Langlands.Endoscopy.Weighted.IteratedComparison

/-! # Comparing full diagram cycles with cycles on a common root system -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
variable {Λ : Type*} [Group Λ] {a : DiagramRootSymmetry C Λ} (j : W →* Λ)
  {M N : Type*} [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N} (hi : q.Isolated b)

section Geometric
variable {d : Λ →* MulAut Ωˣ} (c : a.orientation.Evaluation d Z)
  (m : (q.selectGeom b n r hi).positive.Transport
    (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial) p j)

/-- The geometric comparison map on the two successively enlarged complexes. -/
def toCommon : (restrict p (q.fullGeom b n r).full).Map
    (restrict j (c.coordinates.enlarge (fun _ => True) trivial).full) :=
  (q.coordinates b n (q.onSupport r)).enlarge.forward p (q.evaluation b n r)
    IsLocallyConstant (IsLocallyConstant.const 1) j (q.geomPositive b n r)
    (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial) (q.selectGeom b n r hi) m

variable [CharZero K] (ε : rationalPoints S.toGrp) {y : (Gal(Ω/F) → U) × V}
  {x : (Λ → M × (a.Pos → Ωˣ)) × (N × (a.Pos → Ωˣ))}

theorem toCommon_boundary (hz : Y.IsCycle z) (hs : q.AllSigns ε) (hy : X.IsCycle y)
    (hl : IsLocallyConstant y.1) (hv : r.HasValues ε y.2)
    (hx : (c.coordinates.enlarge (fun _ => True) trivial).full.IsCycle x) (h : x.2.2 = 1)
    (v : M) (h₀ : ∀ w, m.base.f₀ (y.1 (p w) * b.product (q.fullData b n ε) (p w)) =
      (x.1 (j w)).1 * (v⁻¹ * Z.act₀ (j w) v)) (h₁ : m.base.f₁ y.2 = x.2.1 * Z.d v) :
    (q.toCommon b n r j hi c m).push (pull p (q.fullPoint b n r ε y)) =
      pull j x * (restrict j (c.coordinates.enlarge (fun _ => True) trivial).full).boundary (v,1) :=
  (q.coordinates b n (q.onSupport r)).enlarge.forward_boundary p (q.evaluation b n r)
    IsLocallyConstant (IsLocallyConstant.const 1) j (q.geomPositive b n r)
    (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial) (q.selectGeom b n r hi) m
    (cycle p (q.fullPoint_cycle b n r ε hz hs hy hl hv)) (cycle j hx) rfl rfl h v h₀ h₁
end Geometric

section Dual
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z)
  (c : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z)
  (m : (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial).Transport
      (q.selectDual b n u hi).positive j (MonoidHom.id W))

/-- The parameter map goes from the common roots to the diagram. -/
def fromCommon : (restrict j (c.coordinates.enlarge (fun _ => True) trivial).full).Map
    (restrict (MonoidHom.id W) (q.fullDual b n u).full) :=
  (q.dualCoordinates b n (q.supportedDual u)).enlarge.backward (MonoidHom.id W)
    (q.dualEvaluation b n u) Continuous continuous_const j (q.dualPositive b n u)
    (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial) (q.selectDual b n u hi) m

variable [IsTopologicalGroup W] [IsTopologicalGroup U']
  {x : (Λ → M × (a.Pos → ℂˣ)) × (N × (a.Pos → ℂˣ))}

theorem fromCommon_boundary (hY : ∀ f, Y.regular f ↔ Continuous f)
    (d : q.WeilLift p (q.gauges b)) (hc : Continuous p) (hz : Y.IsCycle z)
    (hn : ∀ i ∈ q.support, Odd (n i))
    (hx : (c.coordinates.enlarge (fun _ => True) trivial).full.IsCycle x) (h : x.2.2 = 1)
    (v : U') (h₀ : ∀ w, z.1 w / q.rootProduct b (q.supportedDual u) (d.parameter w) *
        q.dualCorrection b n u (b.inversions (p w)) = m.base.f₀ (x.1 (j w)).1 * (v⁻¹ * Y.act₀ w v))
    (h₁ : z.2 = m.base.f₁ x.2.1 * Y.d v) :
    pull (MonoidHom.id W) (q.fullParameter b n u d.parameter) =
      (q.fromCommon b n j hi u c m).push (pull j x) *
        (restrict (MonoidHom.id W) (q.fullDual b n u).full).boundary ((v,1),1) :=
  (q.dualCoordinates b n (q.supportedDual u)).enlarge.backward_boundary (MonoidHom.id W)
    (q.dualEvaluation b n u) Continuous continuous_const j (q.dualPositive b n u)
    (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial) (q.selectDual b n u hi) m
    (cycle (MonoidHom.id W) (q.fullParameter_cycle b n u hY d hc hz hn)) (cycle j hx)
    rfl rfl h v h₀ h₁
end Dual

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
