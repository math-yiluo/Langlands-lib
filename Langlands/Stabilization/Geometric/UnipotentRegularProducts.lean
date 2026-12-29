import Langlands.Stabilization.Geometric.UnipotentRegularAgreement

/-! # Measured regular orbital integrals with joint infinite tests -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

private theorem integral_joint {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] (f : ∀ i : Subtype p, E i.val → ℂ)
    (g : (∀ i : {i // ¬ p i}, E i.val) → ℂ) :
    (∫ x, (∏ i, f i (x i.val)) * g (fun i => x i.val) ∂Measure.pi μ) =
      (∏ i, ∫ y, f i y ∂μ i.val) * ∫ z, g z ∂Measure.pi (fun i => μ i.val) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd E p
  have h := measurePreserving_piEquivPiSubtypeProd μ p
  refine (h.integral_comp e.measurableEmbedding
    (fun t => (∏ i, f i (t.1 i)) * g t.2)).trans ?_
  rw [integral_prod_mul (fun u : ∀ i : Subtype p, E i.val => ∏ i, f i (u i)) g,
    integral_fintype_prod_eq_prod]

namespace LeviMeasuredPlaces

open GeometricTests OrbitalLift Ordinary.RationalTest RegularOrbit
open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable orbitSnd orbitLC orbitT2 orbitBorelSpace

variable {F : Type} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} (L : LeviMeasuredPlaces.{0,0} ζ K)

/-- A factorization of a full test over the finite places and the
collection of all infinite places together. -/
structure JointTest (f : L.fullSpace) where
  finite : ∀ i : {i : V // i.val.isRight}, (L.places.tests i.val).Test
  joint : (∀ i : {i : V // ¬ i.val.isRight}, (M.localGroup i.val.val).toMultipleGroup.points) → ℂ
  product : ∀ x : M.Points V, f.val x =
    (∏ i, L.places.embed i.val (finite i) (atPlace i.val x)) * joint (fun i => atPlace i.val x)

namespace JointTest

variable {L} {f : L.fullSpace} (J : L.JointTest f)

def infiniteIntegral (a : ∀ i : {i : V // ¬ i.val.isRight}, (L.places.tests i.val).Index) : ℂ :=
  let t := fun i : {i : V // ¬ i.val.isRight} => L.argument i.val (a i)
  ∫ z, J.joint (fun i => ⟨(t i).j,twistedOrbitFunction (MonoidHom.id _) (t i).y id (z i)⟩)
    ∂Measure.pi (fun i => (t i).m.ν)

theorem full (q : ∀ i, (L.places.tests i).Index) :
    L.fullIntegral q f =
      (∏ i, (L.places.tests i.val).orbital (q i.val) (J.finite i)) *
        J.infiniteIntegral (fun i => q i.val) := by
  let t := fun i => L.argument i (q i)
  let m := fun i => (t i).m.ν
  have hreg : ∀ i, (m i).Regular := fun i => (t i).m.regular
  have hσ : ∀ i, SigmaFinite (m i) := fun i => inferInstance
  let e := piCentralizerQuotientHomeomorph (L.tuple q)
  let u := fun i : {i : V // i.val.isRight} =>
    twistedOrbitFunction (MonoidHom.id _) (t i.val).y
      (fun y => L.places.embed i.val (J.finite i) ⟨(t i.val).j,y⟩)
  let v := fun z : ∀ i : {i : V // ¬ i.val.isRight}, OrbitSpace (t i.val).y =>
    J.joint (fun i => ⟨(t i.val).j,twistedOrbitFunction (MonoidHom.id _) (t i.val).y id (z i)⟩)
  have he : L.fullPull q f.val = fun z =>
      (∏ i, u i (e z i.val)) * v (fun i => e z i.val) := by
    funext z
    refine Quotient.inductionOn z fun a => ?_
    exact J.product ⟨L.components q,a⁻¹ * L.tuple q * a⟩
  change (∫ z, L.fullPull q f.val z ∂(L.fullMeasure q).ν) = _
  rw [he]
  have hm := quotientProduct_preserving e id (fun i => (t i).m)
    (fun _ => rfl) (fun _ _ _ => rfl)
  refine (hm.integral_comp e.measurableEmbedding
    (fun z => (∏ i, u i (z i.val)) * v (fun i => z i.val))).trans ?_
  refine (integral_joint m (fun i => i.val.isRight) u v).trans ?_
  exact congrArg (· * J.infiniteIntegral (fun i => q i.val))
    (Finset.prod_congr rfl fun i _ => (L.local_value i.val (q i.val) (J.finite i)).2)

end JointTest

variable {L} {δ : ζ.RegularStableClass V}

/-- Measure ratios for ordinary orbits within one regular stable class.
The scalar at infinity can depend on the entire infinite pattern. -/
structure JointRatios (A : L.FactorChoice δ) (N : D.RegularNormalization) where
  finite : ∀ i : {i : V // i.val.isRight}, ↥(factors δ i.val) → ℂˣ
  joint : InfinitePatterns δ → ℂˣ
  ratio : ∀ p : FactorChoice.Allowed δ, A.ratio N p =
    (∏ i, finite i (p.val i.val)) * joint (allowedEquiv δ T.arch p).2

namespace JointTest

variable {A : L.FactorChoice δ} {N : D.RegularNormalization} {f g : L.fullSpace}
    (J : L.JointTest f) (U : JointRatios A N)

def normalized : Factors δ where
  finite i x := (U.finite i x : ℂ)⁻¹ *
    (L.places.tests i.val).orbital (A.index i.val x) (J.finite i)
  joint a := (U.joint a : ℂ)⁻¹ * J.infiniteIntegral (fun i => A.index i.val (a.val i))

theorem values_eq (hf : L.restrictHeight f ∈ T.space) :
    values δ D ⟨_,hf⟩ = (J.normalized U).product := by
  funext z
  obtain ⟨p,rfl⟩ := (allowedEquiv δ T.arch).surjective z
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  rw [measured_value δ A N (L.frame ⟨.inl w,T.arch w⟩) p f hf,U.ratio,J.full]
  rw [Units.val_mul,Units.coe_prod,mul_inv,← Finset.prod_inv_distrib,
    mul_mul_mul_comm,← Finset.prod_mul_distrib]
  rfl

theorem null_of_match (N : D.RegularNormalization)
    (C : ∀ d : ζ.RegularStableClass V, L.FactorChoice d)
    (R : ∀ d, JointRatios (C d) N) (J' : L.JointTest g)
    (hf : L.restrictHeight f ∈ T.space) (hg : L.restrictHeight g ∈ T.space)
    (hm : ∀ d, (J.normalized (R d)).Match (J'.normalized (R d))) :
    (⟨_,hf⟩ : T.space) - ⟨_,hg⟩ ∈ D.stablyNull := by
  apply null_of_differences N
  intro d
  rw [J.values_eq (R d) hf,J'.values_eq (R d) hg]
  exact Submodule.subset_span ⟨_,_,hm d,rfl⟩

end JointTest
end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
