import Langlands.Stabilization.Geometric.UnipotentRegularProducts

/-! # Coherent regular lifts for the original tests -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit OrbitalLift
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V S : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V}

namespace LeviMeasuredPlaces.FactorChoice

variable (A : L.FactorChoice δ)

/-- The representatives of each local factor lie in the same geometric
class before dividing by the central torus. -/
def Coherent : Prop :=
  ∀ (i : V) (a b : ↥(factors δ i)),
    let u := L.argument i (A.index i a)
    let v := L.argument i (A.index i b)
    (M.localGroup i.val).toMultipleGroup.GeometricallyConjugate
      (i := u.j) (j := v.j) u.y v.y

theorem coherent_exists (h : L.CoversRegular) (R : DistributionBasis.RegularLifts δ) :
    ∃ A : L.FactorChoice δ, A.Coherent := by
  let t := fun c => (⟨R.component c,(R.point c).val⟩ : M.Points V)
  have ht (c : ↥δ.orbits) : t c ∈ c.val.val := by
    rw [← R.represents c]
    exact ⟨1,1,by simp [t]⟩
  have hp (i : V) (a : ↥(factors δ i)) :
      ∃ c : ↥δ.orbits, atPlace i (t c) ∈ a.val := by
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp a.property
    refine ⟨⟨b,hb⟩,?_⟩
    rw [← e]
    exact ⟨_,ht ⟨b,hb⟩,rfl⟩
  choose c hc using hp
  have hit (i : V) (a : ↥(factors δ i)) :=
    h i (R.component (c i a) i) ((R.point (c i a)).val i)
      (δ.regular _ (c i a).property _ (ht (c i a)) i).1
  choose k hk using hit
  refine ⟨⟨k,fun i a => (hk i a).symm ▸ hc i a⟩,?_⟩
  intro i a b
  let rel (x y : (M.localGroup i.val).toMultipleGroup.points) :=
    (M.localGroup i.val).toMultipleGroup.GeometricallyConjugate
      (i := x.1) (j := y.1) x.2 y.2
  change rel ⟨(L.argument i (k i a)).j,(L.argument i (k i a)).y⟩
    ⟨(L.argument i (k i b)).j,(L.argument i (k i b)).y⟩
  rw [hk i a,hk i b]
  exact R.stable (c i a) (c i b) i

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

def productLifts (h : A.Coherent) : DistributionBasis.RegularLifts δ where
  component c := L.components (A.indices (project δ c))
  point c := L.lift _ (A.argument hV (factorEquiv δ hV c)).property
  represents c := W.orbit_eq_of_point (A.mem_orbit c hV)
  stable c d i := h i (project δ c i) (project δ d i)
  measure c := productMeasure hV _ (L.measures _ (A.argument hV (factorEquiv δ hV c)).property)

theorem productLifts_value (h : A.Coherent) (c : ↥δ.orbits)
    (f : L.fullSpace) (hf : L.restrictHeight f ∈ T.space) :
    (A.productLifts hV h).value c (⟨_,hf⟩ : T.space) =
      L.fullIntegral (A.indices (project δ c)) f :=
  L.heightIntegral_restrict hV (A.argument hV (factorEquiv δ hV c)) f

end LeviMeasuredPlaces.FactorChoice

namespace LeviMeasuredPlaces.JointTest

variable {f g : L.fullSpace} (J : L.JointTest f) (A : L.FactorChoice δ)

def integrals : Factors δ where
  finite i a := (L.places.tests i.val).orbital (A.index i.val a) (J.finite i)
  joint a := J.infiniteIntegral (fun i => A.index i.val (a.val i))

theorem integral_sum (h : A.Coherent) (hf : L.restrictHeight f ∈ T.space) :
    ∑ c, (A.productLifts T.arch h).value c (⟨_,hf⟩ : T.space) =
      ∑ p, (J.integrals A).product p := by
  apply Fintype.sum_equiv (patternsEquiv δ T.arch)
  intro c
  rw [A.productLifts_value T.arch h c f hf]
  exact J.full _

theorem stable_sum (h : A.Coherent)
    (hn : D.CommonRatio (A.productLifts T.arch h)) (J' : L.JointTest g)
    (hf : L.restrictHeight f ∈ T.space) (hg : L.restrictHeight g ∈ T.space)
    (hm : (J.integrals A).Match (J'.integrals A)) :
    D.regularStableSum δ ⟨_,hf⟩ = D.regularStableSum δ ⟨_,hg⟩ := by
  have he := (J.integral_sum A h hf).trans (hm.sum_eq.trans (J'.integral_sum A h hg).symm)
  obtain ⟨a,ha⟩ := DistributionBasis.CommonRatio.value D _ hn
  simp_rw [ha] at he
  rw [← Finset.mul_sum,← Finset.mul_sum] at he
  rw [DistributionBasis.regularStableSum,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Finset.sum_attach δ.orbits,← Finset.sum_attach δ.orbits,Finset.attach_eq_univ]
  exact mul_left_cancel₀ (Units.ne_zero a) he

end LeviMeasuredPlaces.JointTest

namespace StableLeviLabel.OriginalTest

variable [DecidableEq (Place F)] {a b : StableLeviLabel.{0,0,0,0} F S}
    {s : a.OriginalTest V} {t : b.OriginalTest V}

theorem agree_of_products {c : Presentation V S} (P : s.data.TensorChange c)
    (Q : t.data.TensorChange c) (N : c.D.RegularNormalization)
    {K : ArchCompact c.Z V} {L : LeviMeasuredPlaces.{0,0} c.ζ K}
    {f g : L.fullSpace} (J : L.JointTest f) (J' : L.JointTest g)
    (hf : L.restrictHeight f = (P.old.test s.test).val)
    (hg : L.restrictHeight g = (Q.old.test t.test).val)
    (h : ∀ d : c.ζ.RegularStableClass V, ∃ (A : L.FactorChoice d) (ha : A.Coherent),
      c.D.CommonRatio (A.productLifts c.T.arch ha) ∧ (J.integrals A).Match (J'.integrals A)) :
    s.Agree t := by
  refine ⟨c,P,Q,?_⟩
  rw [N.kernel,c.D.mem_regularStableKernel]
  intro d
  obtain ⟨A,ha,hn,hm⟩ := h d
  rw [map_sub,sub_eq_zero]
  have hu : L.restrictHeight f ∈ c.T.space := hf.symm ▸ (P.old.test s.test).property
  have hv : L.restrictHeight g ∈ c.T.space := hg.symm ▸ (Q.old.test t.test).property
  have he := J.stable_sum A ha hn J' hu hv hm
  rwa [show (⟨_,hu⟩ : c.T.space) = P.old.test s.test from Subtype.ext hf,
    show (⟨_,hv⟩ : c.T.space) = Q.old.test t.test from Subtype.ext hg] at he

end StableLeviLabel.OriginalTest
end Langlands.Stabilization.Geometric
