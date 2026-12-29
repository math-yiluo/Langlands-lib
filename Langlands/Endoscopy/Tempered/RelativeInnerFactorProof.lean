import Langlands.Endoscopy.Tempered.RelativeInnerFactorStatement

/-! # Changing the lifts in a pair of exponential diagrams -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace LieTrace.OrdinaryContext TransferFactor LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace ChartRows

private theorem centralizes_of_conjugate {A : Type*} [Group A] {a b g z : A}
    (ha : a * g * a⁻¹ = z) (hb : b * g * b⁻¹ = z) :
    b * a⁻¹ * z = z * (b * a⁻¹) := by
  exact calc
    _ = b * a⁻¹ * (a * g * a⁻¹) := by rw [ha]
    _ = b * g * b⁻¹ * (b * a⁻¹) := by group
    _ = _ := by rw [hb]

private theorem conjugate_of_centralizes {A : Type*} [Group A] {a b g z : A}
    (ha : z = a * g * a⁻¹) (hc : b * a⁻¹ * z = z * (b * a⁻¹)) :
    z = b * g * b⁻¹ := by
  calc
    z = z * (b * a⁻¹) * (b * a⁻¹)⁻¹ := by group
    _ = b * a⁻¹ * z * (b * a⁻¹)⁻¹ := by rw [hc]
    _ = b * g * b⁻¹ := by rw [ha]; group

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y y' : Space H} {x x' : Space G}
    {d : C.Diagram y x} {d' : C.Diagram y' x'}
    {h h' : rationalPoints H} {g g' : rationalPoints G}

/-- Any lift sending the group point to the same toral image induces
the given identification on the entire torus. -/
theorem FactorPoints.changeLift (P : FactorPoints d h g)
    (l : affinePoints C.sc.cover (CommAlgCat.of F K))
    (hl : coverPoints F K C.sc l * C.twist (GaloisPoint.extend F K G (rationalCoeffEquiv F G g)) *
      (coverPoints F K C.sc l)⁻¹ =
      torusPoints F K d.choice (GaloisPoint.extend F K _ (pointImage d.target.a.hom P.p))) :
    C.InnerAt d.X d.target.Z d.b l := by
  obtain ⟨a, ha⟩ := P.centralizer _ (centralizes_of_conjugate P.inner hl)
  intro t
  refine conjugate_of_centralizes (d.inner t) ?_
  let b := affinePointsTarget _ (CommGroupScheme.groupHom d.b.hom) (CommAlgCat.of F K) t
  change _ * torusPoints F K d.choice b = torusPoints F K d.choice b * _
  rw [← ha, ← map_mul, ← map_mul, mul_comm a b]

variable [IsSepClosure F K]

private theorem relative_of_group (P : FactorPoints d h g) (P' : FactorPoints d' h' g')
    (c : FactorChoice d) (c' : FactorChoice d')
    {U : CommGroupScheme (Spec (CommRingCat.of F))}
    {left : d.choice.scTorus ⟶ U} {right : d'.choice.scTorus ⟶ U}
    (hq : IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion left right)
    {w : ℂˣ} (hw : IsDeltaIIIOneRelValue C.sc C.pinS C.pinH C.ell.toAddMonoidHom
      d.target.Z.i d.target.Z.maximal d'.target.Z.i d'.target.Z.maximal
      d.target.Y.i d'.target.Y.i d.target.a.hom d'.target.a.hom left right C.twist C.u
      (rationalCoeffEquiv F G g) (rationalCoeffEquiv F G g')
      (pointImage d.target.a.hom P.p) (pointImage d'.target.a.hom P'.p) c.sT c'.sT w) :
    ∃ (e : C.Diagram y x) (e' : C.Diagram y' x'),
      RelativeValue e e' (↑(c.I / c'.I * w) : ℂ) := by
  obtain ⟨k, κ, ⟨z, hz, ⟨l, l', t, t', hl, hl', ht⟩, rfl⟩, hs, hv⟩ := hw
  let e : C.Diagram y x := { d with lift := l, inner := P.changeLift l hl }
  let e' : C.Diagram y' x' := { d' with lift := l', inner := P'.changeLift l' hl' }
  let a : FactorChoice e := ⟨c.aData, c.values, c.sT, c.transport, c.I, c.splitting⟩
  let a' : FactorChoice e' := ⟨c'.aData, c'.values, c'.sT, c'.transport, c'.I, c'.splitting⟩
  exact ⟨e, e', a, a', U, left, right, z, hz, κ, w, hq, ⟨t, t', ht⟩, hs, hv, rfl⟩

/-- Only uniqueness for these two pairs in this ordinary context is used. -/
theorem innerComparison_of_unique (P : FactorPoints d h g) (P' : FactorPoints d' h' g')
    {v : ℂ} (hv : RelativeValue d d' v)
    (hu : ∀ (e : C.Diagram y x) (e' : C.Diagram y' x') (w : ℂ),
      RelativeValue e e' w → v = w) :
    ∃ c c', InnerComparison P P' c c' v := by
  obtain ⟨c, c', U, left, right, z, hz, κ, w, hq, ⟨t, t', ht⟩, hs, hw, _⟩ := hv
  have hex : ∃ w, IsDeltaIIIOneRelValue C.sc C.pinS C.pinH C.ell.toAddMonoidHom
      d.target.Z.i d.target.Z.maximal d'.target.Z.i d'.target.Z.maximal
      d.target.Y.i d'.target.Y.i d.target.a.hom d'.target.a.hom left right C.twist C.u
      (rationalCoeffEquiv F G g) (rationalCoeffEquiv F G g')
      (pointImage d.target.a.hom P.p) (pointImage d'.target.a.hom P'.p) c.sT c'.sT w :=
    ⟨w, _, κ, ⟨z, hz, ⟨d.lift, d'.lift, t, t', P.inner, P'.inner, ht⟩, rfl⟩, hs, hw⟩
  refine ⟨c, c', U, left, right, hq, hex, ?_⟩
  rw [deltaIIIOneRel, dite_eq_left hex]
  obtain ⟨e, e', hw'⟩ := relative_of_group P P' c c' hq hex.choose_spec
  exact hu e e' _ hw'

end ChartRows

theorem relativeInnerFactor : RelativeInnerFactorStatement := by
  intro hu F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C hG hS hH hRoots
    y y' x x' d d' h h' g g' P P' v hv
  exact ChartRows.innerComparison_of_unique P P' hv fun e e' w =>
    hu G S H hG hS hH C hRoots y x y' x' d e d' e' v w hv

end Langlands.Endoscopy.Tempered
