import Langlands.Endoscopy.Data.Basic
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # The endoscopic fibre of a strongly regular class, Mœglin–Waldspurger X.3.2 -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Parameter

universe u v
variable {F : Type u} [Field F] {M H : GroupScheme (Spec (CommRingCat.of F))}
  {θ : M ≅ M} {φ : H ≅ H}

namespace OuterCharts

/-- A chart automorphism acts on strongly regular points. The full centralizer model
is transported by composing its embedding with the group automorphism. -/
def transport (I : ChartIso φ φ) (p : Regular φ) : Regular φ := by
  refine ⟨I.map p.val, ?_⟩
  obtain ⟨m⟩ := p.property
  have ss : TwistedSemisimple φ (I.map p.val) := by
    let C := GroupScheme.baseChange (toAlgebraicClosure F)
    let e := C.mapIso I.group
    have h : e.hom ≫ C.map (adjointAt φ (I.map p.val)).hom =
        C.map (adjointAt φ p.val).hom ≫ e.hom := by
      rw [show e.hom = C.map I.group.hom from rfl, ← Functor.map_comp,
        ← Functor.map_comp, I.adjointAt_comp]
    have h' : e.hom ≫ (C.mapIso (adjointAt φ (I.map p.val))).hom =
        (C.mapIso (adjointAt φ p.val)).hom ≫ e.hom := h
    obtain ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, a, b, ha, hb⟩ := m.semisimple
    refine ⟨B, T, i ≫ e.hom, j ≫ e.hom,
      ⟨hi.comp_iso e, hj.comp_iso e, f, by rw [← Category.assoc, hf]⟩, a, b, ?_, ?_⟩
    · rw [Category.assoc, h', ← Category.assoc, ha, Category.assoc]
    · rw [Category.assoc, h', ← Category.assoc, hb, Category.assoc]
  exact ⟨{ semisimple := ss, Z := m.Z, i := m.i ≫ I.group.hom,
            represents := I.represents p.val m.represents, commutative := m.commutative,
            torus := m.torus }⟩

theorem transport_class (I : ChartIso φ φ) {p q : rationalPoints H}
    (h : geometricConjugate φ p q) : geometricConjugate φ (I.map p) (I.map q) := by
  rw [StableRepresentatives.geometricConjugate_iff] at h ⊢
  obtain ⟨x, hx⟩ := h
  refine ⟨rationalPoints.map I.baseChange.group.hom x, ?_⟩
  rw [← I.baseChange_map_ext, ← I.baseChange_map_ext, ← I.baseChange.map_conj, hx]

end OuterCharts

variable [IsAffineHom M.X.hom] {W : Type v} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}

/-- Geometric realization and representatives of the outer automorphisms, with
compatibility of the norm and composition up to geometric conjugacy (I.4.9). -/
structure OuterCharts (θ : M ≅ M) (D : {D : EndoscopicDatum L b // D.IsElliptic}) where
  group : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom group.X.hom]
  twist : group ≅ group
  quasiSplit : IsQuasiSplit group
  innerTwist : GeometricallyInner twist
  norm : NormData θ twist
  lift : D.val.Out → ChartIso twist twist
  preserves : ∀ (u : D.val.Out) (p : Regular twist) (g : Regular θ), norm.Related p.val g.val →
    norm.Related ((lift u).map p.val) g.val
  unit : ∀ p : Regular twist, geometricConjugate twist ((lift 1).map p.val) p.val
  product : ∀ (u v : D.val.Out) (p : Regular twist),
    geometricConjugate twist ((lift (u * v)).map p.val) ((lift u).map ((lift v).map p.val))

attribute [instance] OuterCharts.affine

namespace OuterCharts
variable {D : {D : EndoscopicDatum L b // D.IsElliptic}} (A : OuterCharts θ D) (g : Regular θ)

private theorem related_of_conjugate {p q : rationalPoints A.group} {x y : rationalPoints M}
    (hp : geometricConjugate A.twist p q) (hx : geometricConjugate θ x y)
    (h : A.norm.Related p x) : A.norm.Related q y := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hx
  obtain ⟨t, a, b, ha, hb⟩ := h
  exact ⟨t, a * v, b * u, by rw [TwistedSpace.conj_mul, ha, hv],
    by rw [TwistedSpace.conj_mul, hb, hu]⟩

/-- Matching depends only on the two geometric classes. -/
theorem related_congr {p q : rationalPoints A.group} {x y : rationalPoints M}
    (hp : geometricConjugate A.twist p q) (hx : geometricConjugate θ x y) :
    A.norm.Related p x ↔ A.norm.Related q y :=
  ⟨A.related_of_conjugate hp hx, A.related_of_conjugate hp.symm hx.symm⟩

/-- Rational points of the endoscopic space matching `g`, before division. -/
abbrev Points := {p : Regular A.twist // A.norm.Related p.val g.val}

def stableRel : Setoid (A.Points g) where
  r p q := geometricConjugate A.twist p.val.val q.val.val
  iseqv := by
    refine ⟨fun p => ?_, fun h => geometricConjugate.symm h,
      fun h k => geometricConjugate.trans h k⟩
    let b₀ := toAlgebraicClosure F
    let e := (GroupScheme.baseChange b₀).mapIso A.twist
    exact ⟨1, ((rationalTwist e).centralizer (baseChangeBasePoint b₀ A.group p.val.val)).one_mem⟩

/-- Downstairs stable classes over the fixed source point. -/
abbrev Classes := Quotient (A.stableRel g)

def move (u : D.val.Out) (p : A.Points g) : A.Points g :=
  ⟨transport (A.lift u) p.val, A.preserves u p.val g p.property⟩

instance action : MulAction D.val.Out (A.Classes g) where
  smul u := Quotient.map (A.move g u) (fun _ _ h => transport_class (A.lift u) h)
  one_smul z := by
    induction z using Quotient.inductionOn with
    | _ p => exact Quotient.sound (A.unit p.val)
  mul_smul u v z := by
    induction z using Quotient.inductionOn with
    | _ p => exact Quotient.sound (A.product u v p.val)

/-- The contribution of one elliptic datum to the endoscopic fibre. -/
abbrev Orbits := MulAction.orbitRel.Quotient D.val.Out (A.Classes g)

def orbitOf (p : A.Points g) : A.Orbits g :=
  Quotient.mk _ (Quotient.mk (A.stableRel g) p)

/-- On one fixed datum equivalence of pairs as in I.4.9 uses precisely the
images of automorphisms of the datum. -/
theorem orbitOf_eq_iff (p q : A.Points g) : A.orbitOf g p = A.orbitOf g q ↔
    ∃ z : D.val.aut, geometricConjugate A.twist
      ((A.lift (z : D.val.Out)).map p.val.val) q.val.val := by
  rw [eq_comm, orbitOf, orbitOf, Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (D.val.outKernel.subgroupOf D.val.aut) u
    exact ⟨z, Quotient.exact hu⟩
  · rintro ⟨z, hz⟩
    exact ⟨(z : D.val.Out), Quotient.sound hz⟩

/-- Freeness at a matching point, as used in I.4.17. -/
def Free : Prop := ∀ (u : D.val.Out) (p : A.Points g),
  geometricConjugate A.twist ((A.lift u).map p.val.val) p.val.val → u = 1

/-- The geometric fixed-point condition is precisely freeness on stable classes. -/
theorem free_iff : A.Free g ↔ ∀ (u : D.val.Out) (z : A.Classes g), u • z = z → u = 1 := by
  constructor
  · intro h u z
    induction z using Quotient.inductionOn with
    | _ p => exact fun he => h u p (Quotient.exact he)
  · exact fun h u p he => h u (Quotient.mk (A.stableRel g) p) (Quotient.sound he)

end OuterCharts

/-- A set of pairwise inequivalent elliptic data with chosen geometric realizations. -/
structure EllipticCharts (θ : M ≅ M) (L : TwistedMatrixLGroup W) (b : W → ComplexGL L.n) where
  data : Set {D : EndoscopicDatum L b // D.IsElliptic}
  separated : ∀ D ∈ data, ∀ E ∈ data, D.val.Equivalent E.val → D = E
  charts : ∀ D : ↥data, OuterCharts θ D.val

/-- `X^E(g)` relative to the chosen representatives of relevant elliptic data. -/
abbrev XE (A : EllipticCharts θ L b) (g : Regular θ) := Σ D : ↥A.data, (A.charts D).Orbits g

end Langlands.Stabilization.Local
