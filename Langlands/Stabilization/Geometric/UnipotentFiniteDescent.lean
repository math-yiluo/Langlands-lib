import Langlands.Stabilization.Geometric.UnipotentParabolicQuotients
import Langlands.Stabilization.Geometric.UnipotentRepresentativeMeasures

/-! # The finite place contribution of a measured parabolic transfer -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical NNReal CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open TransferRow TransferRow.OrbitMap GeometricTests LeviMeasuredPlaces
attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {A B C D : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d}

section Local
variable {v : Place F}
    {z : (N.locus v).regular} {q : (M.locus v).regular}

/-- Parabolic coordinates with a common Haar normalization on each
matched pair. The Jacobian can depend on the source point. -/
structure MeasuredRow (J : OrbitMap N M v z q) where
  chart : ∀ p hp, Parabolic (C v) (A v) p.1 (J.lift p hp).1
  common : ∀ p hp, (chart p hp).Common (c.atPlace v) (a.atPlace v) p.2 (J.lift p hp).2
  jac : ∀ p, (N.locus v).image z.val p → ℝ≥0
  jacobian : ∀ p hp, (chart p hp).Jacobian p.2 (jac p hp)

namespace MeasuredRow

variable {J : OrbitMap N M v z q} (R : MeasuredRow J)

/-- Ratio of the normalized source integrals, extended by zero away from the row. -/
def scale (p : (C v).Index) : ℂ :=
  if hp : (N.locus v).image z.val p then
    ((C v).weight p.1 p.2 : ℂ) * (((R.chart p hp).root p.2.val : ℂ) * (R.jac p hp : ℂ)) /
      ((A v).weight (J.lift p hp).1 (J.lift p hp).2 : ℂ)
  else 0

theorem scale_spec (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    ((C v).weight p.1 p.2 : ℂ) * (((R.chart p hp).root p.2.val : ℂ) * (R.jac p hp : ℂ)) =
      R.scale p * ((A v).weight (J.lift p hp).1 (J.lift p hp).2 : ℂ) := by
  rw [scale,dite_eq_left hp,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ((A v).weight_pos _ _).ne')]

theorem scale_one (p : (C v).Index) (hp : (N.locus v).image z.val p)
    (h : (A v).weight (J.lift p hp).1 (J.lift p hp).2 =
      (C v).weight p.1 p.2 * ((R.chart p hp).root p.2.val * (R.jac p hp : ℝ))) :
    R.scale p = 1 := by
  have h₀ := (A v).weight_pos (J.lift p hp).1 (J.lift p hp).2
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr h₀.ne')
  rw [← R.scale_spec p hp,one_mul,h]
  push_cast
  rfl

def ConstantTerm (f : (A v).Test) (u : (C v).Test) : Prop :=
  ∀ p hp y, (C v).eval p.1 y u = (R.chart p hp).constant f y

theorem source {f : (A v).Test} {u : (C v).Test} (hf : ∀ l, Continuous (f l).val)
    (hu : R.ConstantTerm f u) (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    (c.atPlace v).orbital p u = R.scale p * (a.atPlace v).orbital (J.lift p hp) f :=
  (R.common p hp).normalized (R.jacobian p hp) f u (hf _) (hu p hp) _ (R.scale_spec p hp)

/-- The change of transfer factors is required only on matching points. -/
def FactorLaw (k : ℂ) (r : ℂˣ) : Prop :=
  ∀ p hp, k * ((N.factors v).Δ z p * R.scale p) =
    (r : ℂ) * (M.factors v).Δ q (J.lift p hp) * ((D v).weight z.val.1 z.val.2 : ℂ)

theorem factorLaw_of_normalized (t : ℂ) (r : ℂˣ)
    (hw : ∀ p hp, (A v).weight (J.lift p hp).1 (J.lift p hp).2 =
      (C v).weight p.1 p.2 * ((R.chart p hp).root p.2.val * (R.jac p hp : ℝ)))
    (hΔ : ∀ p hp, t * (N.factors v).Δ z p = (r : ℂ) * (M.factors v).Δ q (J.lift p hp)) :
    R.FactorLaw (t * ((D v).weight z.val.1 z.val.2 : ℂ)) r := by
  intro p hp
  rw [R.scale_one p hp (hw p hp),mul_one,mul_right_comm,hΔ p hp]

def change (k : ℂ) (r : ℂˣ) (h : R.FactorLaw k r) : RowChange N M v z q where
  toOrbitMap := J
  k := R.scale
  t := k / ((D v).weight z.val.1 z.val.2 : ℂ)
  r := r
  factor p hp := by
    rw [div_mul_eq_mul_div,h p hp,div_eq_iff
      (Complex.ofReal_ne_zero.mpr ((D v).weight_pos _ _).ne')]

end MeasuredRow
end Local

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V} {x : G.Points V} {o : ↥δ.orbits} {U : L.FactorChoice δ}
    (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V)
    {w : FinitePlace F} (hw : Sum.inr w ∈ V)
    {z : (N.locus (.inr w)).regular} {q : (M.locus (.inr w)).regular}
    {J : OrbitMap N M (.inr w) z q} (R : MeasuredRow J)

def MeasuredRow.finitePath (h : U.OverPoint x) (hx : x ∈ o.val.val)
    {f : (A (.inr w)).Test} {u : (C (.inr w)).Test} {g : (D (.inr w)).Test}
    (hu : R.ConstantTerm f u) (hg : N.family.MatchesLocal (some w) u g)
    (k : ℂ) (r : ℂˣ) (hr : R.FactorLaw k r)
    (e : (D (.inr w)).C z.val.1 = (G.localGroup (.inr w)).component (x.1 ⟨.inr w,hw⟩))
    (hs : componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) e z.val.2.val =
      atPlace ⟨.inr w,hw⟩ x)
    (ha : ∀ t, (L.argument ⟨.inr w,hw⟩ (U.index ⟨.inr w,hw⟩ t)).UsesHaar
      (w := (⟨.inr w,hw⟩ : V)) e (d.atPlace (.inr w)).toOrbitalInputs)
    (φ : (L.places.tests ⟨.inr w,hw⟩).Test)
    (hφ : ∀ y, L.places.embed ⟨.inr w,hw⟩ φ (componentPoint (G := G)
      (w := (⟨.inr w,hw⟩ : V)) e y) = k * (D (.inr w)).eval z.val.1 y g) :
    FinitePath N M w q f
      (fun t : ↥(factors δ ⟨.inr w,hw⟩) =>
        (L.places.tests ⟨.inr w,hw⟩).orbital (U.index ⟨.inr w,hw⟩ t) φ) := by
  have hf (l) : Continuous (f l).val := (show IsLocallyConstant (f l).val from
    (f l).property.1).continuous
  let T := h.finiteValues hV hx (w := (⟨.inr w,hw⟩ : V)) (by simp) e hs
    (d.atPlace (.inr w)) ha φ g k hφ
  refine ⟨z,R.change k r hr,u,g,hg,R.source hf hu,T.choose,?_⟩
  intro t
  dsimp only [MeasuredRow.change]
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ((D (.inr w)).weight_pos _ _).ne')]
  exact T.choose_spec t

end Langlands.Stabilization.Geometric.RegularOrbit
