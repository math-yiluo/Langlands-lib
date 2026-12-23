import Langlands.Endoscopy.Weighted.DiagramInnerCoordinates
import Langlands.Endoscopy.Weighted.DiagramTorusMatch
import Langlands.Endoscopy.Weighted.ShiftedRefinement
import Langlands.Endoscopy.Weighted.DiagramLieParameterProof

/-! # Rational shifted classes from the finite matching coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection DiagramLieParameterProof
open scoped _root_.CategoryTheory.MonObj ValuativeRel TensorProduct

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {X : DiagramLieData m a h b g}
  {I : DiagramInnerData X p}

/-- Replacing the intermediate lattice by inner coordinates leaves both
    maps into the ambient lattice unchanged. -/
theorem DiagramInnerData.second_coordinates (I : DiagramInnerData X p) (k : Type) [Field k] :
    diagramSecondCoordinates k I.lattice = diagramSecondCoordinates k X.C := by
  have e : I.lattice.e.comp I.maps.e₂.toIntLinearMap = X.C.e.comp X.T.e₂.toIntLinearMap := by
    apply LinearMap.ext
    intro y
    change X.C.e (I.inner.symm (I.inner (X.T.e₂ y))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have h' : I.lattice.e.comp (I.lattice.h.toLinearMap.comp (centralLattice h.datum).subtype) =
      X.C.e.comp (X.C.h.toLinearMap.comp (centralLattice h.datum).subtype) := by
    apply LinearMap.ext
    intro y
    change X.C.e (I.inner.symm (I.inner (X.C.h y.val))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  unfold diagramSecondCoordinates diagramCentralSum
  rw [e, h']

namespace DiagramTorusMatch

section Scalar
variable {L : Type} [Field L] [Algebra L K]

/-- Scalar extension of an integral lattice, with the lattice inferred
    from the argument. -/
abbrev geometric (K : Type) [Field K] [Algebra L K] {M : Type} [AddCommGroup M]
    (x : L ⊗[ℤ] M) : K ⊗[ℤ] M :=
  LinearMap.rTensor M (algebraMap L K).toAddMonoidHom.toIntLinearMap x

private theorem geometric_linear {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (x : L ⊗[ℤ] M) :
    (f.baseChange K) (geometric K x) = geometric K (f.baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => unfold geometric at *; rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem geometric_add {M : Type} [AddCommGroup M] (x y : L ⊗[ℤ] M) :
    geometric K x + geometric K y = geometric K (x + y) := (map_add _ x y).symm

private theorem geometric_regular {D : BasedDatum.{0,0,0}} {x : L ⊗[ℤ] D.Y}
    (hx : ToralRegular (diagramToralPoint D L x)) :
    ToralRegular (diagramToralPoint D K (geometric K x)) := by
  intro i
  suffices diagramToralPoint D K (geometric K x) (D.datum.root i) =
      algebraMap L K (diagramToralPoint D L x (D.datum.root i)) from
    this.symm ▸ (map_ne_zero (algebraMap L K)).mpr (hx i)
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    change diagramToralPoint D K ((algebraMap L K c) ⊗ₜ[ℤ] y) _ = _
    rw [DiagramInnerClassProof.diagramToralPoint_tmul,
      DiagramInnerClassProof.diagramToralPoint_tmul, map_mul, map_intCast]
  | add x y hx hy =>
    rw [← geometric_add, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply,
      map_add]

end Scalar

variable {L : Type} [NormedField L] [Algebra F L] [Algebra L K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart I.lattice L S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L]
  (t : DiagramTorusMatch R)

abbrev geometricSource := X.sourcePoint (geometric K t.x) (geometric K t.y)
abbrev barDerived := geometric K (t.u t.x)
abbrev barCenter := geometric K (t.v t.y).1
abbrev ambientCenter := geometric K (t.v t.y).2
abbrev geometricBarred := X.barredPoint t.barDerived t.barCenter

omit [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L] in
private theorem first_eq : diagramFirstCoordinates K X.T (geometric K t.x, geometric K t.y) =
    geometric K (diagramFirstCoordinates L I.maps (t.x, t.y)) := by
  simp only [diagramFirstCoordinates, LinearMap.coprod_apply, geometric_linear, geometric_add]
  rfl

omit [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L] in
private theorem second_eq :
    diagramSecondCoordinates K X.C (t.barDerived, t.barCenter, t.ambientCenter) =
      geometric K (diagramSecondCoordinates L I.lattice (t.u t.x, t.v t.y)) := by
  rw [I.second_coordinates]
  simp only [barDerived, barCenter, ambientCenter, diagramSecondCoordinates, diagramCentralSum,
    LinearMap.coprod_apply, geometric_linear, geometric_add]

theorem source_regular : ToralRegular t.geometricSource := by
  unfold geometricSource DiagramLieData.sourcePoint
  rw [t.first_eq]
  exact geometric_regular t.regular_points.1

theorem ambient_regular : ToralRegular (diagramToralPoint g.datum K
    (diagramSecondCoordinates K X.C (t.barDerived, t.barCenter, t.ambientCenter))) := by
  rw [t.second_eq]
  exact geometric_regular (t.regular_points.2.2 (t.v t.y).2)

omit [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L] in
/-- Any splitting over the geometric field gives the scalar extensions
    of all three coordinates of the match. -/
theorem geometric_splitting [CharZero K]
    {u : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {v : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hu : IsDiagramSplitting K X.C u v) :
    (u (geometric K t.x), v (geometric K t.y)) = (t.barDerived, t.barCenter, t.ambientCenter) := by
  apply secondToFirst_injective X.C
  rw [secondToFirst_splitting X.C hu, t.first_eq, ← secondToFirst_splitting I.lattice t.splitting]
  simp only [secondToFirst, LinearMap.comp_apply, t.second_eq, geometric_linear]
  rfl

variable (D : DiagramShiftData I n) (Y : m.lie)

/-- Rational representatives of the parameter and the central shift at
    the finite torus match. -/
structure FiniteShift (t : DiagramTorusMatch R) (D : DiagramShiftData I n) (Y : m.lie) where
  Ybar : h.lie
  source : Ybar ∈ stableToralClass h.pin t.geometricBarred
  Zbar : g.lie
  central : IsDiagramCentralLie g.pin t.ambientCenter Zbar
  Z : n.lie
  transports : D.Transports Zbar Z
  parameter : X.IsParameter Y (stableToralClass h.pin t.geometricBarred, Zbar)

variable [IsAlgClosure F K]

include t in
theorem exists_finiteShift (hb : IsQuasiSplit b.group)
    (hY : Y ∈ stableToralClass m.pin t.geometricSource) : Nonempty (t.FiniteShift D Y) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨⟨ψ, hψ⟩, ⟨u, v, huv⟩, hparam⟩ := diagramLieParameter X hb
  obtain ⟨⟨q, hq, -⟩, hr⟩ := hparam _ t.source_regular Y hY
  obtain ⟨hne, -, -, real⟩ := hr q hq
  have hs := t.geometric_splitting huv
  have he := real ψ hψ u v huv (geometric K t.x) (geometric K t.y) rfl
  have hu : u (geometric K t.x) = t.barDerived := congrArg Prod.fst hs
  have hv : v (geometric K t.y) = (t.barCenter, t.ambientCenter) := congrArg Prod.snd hs
  rw [hu, hv] at he
  obtain ⟨-, eq, hc, -⟩ := he
  rw [eq] at hne
  obtain ⟨Z, hz, -⟩ := (diagramLeviShift D _ _ _ t.ambient_regular q.2 hc hne).2.1
  obtain ⟨Ybar, hy⟩ := hne
  refine ⟨⟨Ybar, hy, q.2, hc, Z, hz, ?_⟩⟩
  change q.1 = stableToralClass h.pin t.geometricBarred at eq
  rw [← eq]
  exact hq

namespace FiniteShift

variable {t D Y} (A : t.FiniteShift D Y)

/-- The shifted class at any chosen rational point of the covering orbit. -/
def shifted (A : t.FiniteShift D Y) {x : p.lie}
    (hx : x ∈ stableToralClass p.pin (I.point t.geometricBarred)) : ShiftedClass p x where
  m := m
  a := a
  h := h
  b := b
  g := g
  n := n
  L := X
  I := I
  D := D
  u := t.barDerived
  v := t.barCenter
  w := t.ambientCenter
  regular := t.ambient_regular
  Ybar := A.Ybar
  source := A.source
  origin := hx
  Zbar := A.Zbar
  central := A.central
  Z := A.Z
  transports := A.transports

include A in
theorem exists_origin (hp : IsQuasiSplit p.group) :
    (stableToralClass p.pin (I.point t.geometricBarred)).Nonempty := by
  obtain ⟨-, eq, hn, -⟩ := (diagramInnerClass I).2.2 _ _ _ t.ambient_regular |>.2.2.2
    ⟨A.Ybar, A.source⟩
  exact eq ▸ hn hp

end FiniteShift
end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
