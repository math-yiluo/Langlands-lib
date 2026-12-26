import Langlands.Endoscopy.TransferFactor.ArchCentralConorm
import Langlands.Stabilization.TwistedElliptic.SplitMeasureAmbient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # When simultaneous comparison forces cancellation on the split centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open GroupScheme Global Global.AdelicGroupPoints Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

universe u v w

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

/-- Exponentiation from the fixed space with the topology of pointwise convergence. -/
theorem continuous_centreExp (hG : IsConnectedReductive G) (θ : G ≅ G) :
    Continuous (fun X : fixedSpace θ => (centreLog hG θ).symm (Multiplicative.ofAdd X)) := by
  let f := fun X : fixedSpace θ => (centreLog hG θ).symm (Multiplicative.ofAdd X)
  let g := fun X : fixedSpace θ => (⟨(f X).val, (f X).property.1⟩ : positiveCentre G)
  have hg : Continuous g := by
    apply (isLogChart_centreLog hG).isInducing.continuous_iff.mpr
    have he : (fun a (χ : rationalCharacters G) =>
        Stabilization.TwistedElliptic.centreLog G a χ) ∘ g =
        (fun (X : fixedSpace θ) (χ : rationalCharacters G) => X.val χ) := by
      funext X
      exact congrArg (fun y : Multiplicative (fixedSpace θ) =>
        fun χ : rationalCharacters G => y.toAdd.val χ)
        ((centreLog hG θ).apply_symm_apply (Multiplicative.ofAdd X))
    rw [he]
    exact continuous_pi fun χ => (continuous_dualEval F G χ).comp continuous_subtype_val
  have hv : Continuous (fun X => (g X).val) := continuous_subtype_val.comp hg
  exact continuous_induced_rng.mpr hv

theorem connected_twistedCentre (hG : IsConnectedReductive G) (θ : G ≅ G) :
    ConnectedSpace (positiveTwistedCentre θ) := by
  apply Function.Surjective.connectedSpace _ (continuous_centreExp hG θ)
  exact fun z => ⟨((centreLog hG θ) z).toAdd, (centreLog hG θ).symm_apply_apply z⟩

private theorem parametric {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Z] [T2Space X] [FirstCountableTopology Z]
    [LocallyCompactSpace Z] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (dx : Measure X) [IsFiniteMeasureOnCompacts dx] (w : X → ℂ) (e : Z × X → Y)
    (f : Y → ℂ) (hw : Continuous w) (he : IsProperMap e) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Continuous (fun z => ∫ x, w x * f (e (z, x)) ∂dx) ∧
      HasCompactSupport (fun z => ∫ x, w x * f (e (z, x)) ∂dx) := by
  let K := e ⁻¹' tsupport f
  have hK : IsCompact K := he.isCompact_preimage hc.isCompact
  constructor
  · have hu : Continuous (Function.uncurry fun z x => w x * f (e (z, x))) :=
      (hw.comp continuous_snd).mul (hf.comp he.continuous)
    apply (continuous_parametric_integral_of_continuous («μ» := dx) hu
      (hK.image continuous_snd)).congr
    intro z
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : f (e (z, x)) = 0 := by
      by_contra hn
      exact hx ⟨(z,x), subset_tsupport f hn, rfl⟩
    exact mul_eq_zero_of_right _ hz
  · apply HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst)
    intro z hz
    by_contra hn
    apply hz
    have hzero : ∀ x : X, f (e (z, x)) = 0 := by
      intro x
      by_contra h
      exact hn ⟨(z,x), subset_tsupport f h, rfl⟩
    simp only [hzero, mul_zero, integral_zero]

set_option maxHeartbeats 1500000 in
/-- The original special orbital integral as a function of the central translate. -/
theorem special_translate (hm : SpecialMeasureStatement.{u}) (ho : SpecialOrbitalStatement.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (B : AdmissiblePair D) (f : Test G) (hf : IsTest hG f) :
    Continuous (fun z : positiveTwistedCentre θ => B.orbital (translate z f)) ∧
      HasCompactSupport (fun z : positiveTwistedCentre θ => B.orbital (translate z f)) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : LocallyCompactSpace (positiveTwistedCentre θ) :=
    (closed_twistedCentre splitCentreStatement hG θ).locallyCompactSpace
  let : SecondCountableTopology (positiveTwistedCentre θ) :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F G)
      (fun z : positiveTwistedCentre θ => z.val)
  let X := B.base
  let _ := X.dx.topology
  let _ := borel (X.P.Space D)
  let : BorelSpace (X.P.Space D) := ⟨rfl⟩
  have hx := ((hm hG D X.P X.special).2 X.dx X.normalized).1
  let _ := hx.1
  let _ := hx.2.1
  let _ := hx.2.2.2.2.1
  have hg := (ho hG D X.P X.special hθ hr X.dx X.normalized).1
  exact parametric X.dx.measure
    (fun a => ((X.P.sign D a).val : ℂ) * (X.P.pairing D B.character a : ℂ))
    (fun t : positiveTwistedCentre θ × X.P.Space D => t.1.val * X.P.endpoint D t.2) f
    ((hg.2.2.2.1.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
      (continuous_subtype_val.comp (hg.2.2.2.2 B.character))) hg.2.1 hf.1.1 hf.2.1

/-- The compactly supported function of the central variable in the split average. -/
def specialOrbitalFunction (hm : SpecialMeasureStatement.{u}) (ho : SpecialOrbitalStatement.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (B : AdmissiblePair D) (f : Test G) (hf : IsTest hG f) :
    CompactlySupportedContinuousMap (positiveTwistedCentre θ) ℂ :=
  let h := special_translate hm ho hG hθ hr B f hf
  ⟨⟨fun z => B.orbital (translate z f), h.1⟩, h.2⟩

/-- A character fixing a nonzero continuous function pointwise is trivial.
The character need not have been assumed continuous. -/
theorem trivial_of_fixing {Z : Type*} [Group Z] [TopologicalSpace Z]
    [SeparatelyContinuousMul Z] [PreconnectedSpace Z] (a : Z →* ℂˣ)
    (b : Z → ℂ) (hb : Continuous b) {x : Z} (hx : b x ≠ 0)
    (h : ∀ y, (a y : ℂ) * b y = b y) : a = 1 := by
  have ho : IsOpen (a.ker : Set Z) := by
    apply a.ker.isOpen_of_mem_nhds (g := x)
    filter_upwards [hb.continuousAt.eventually_ne hx] with y hy
    change a y = 1
    exact Units.ext (mul_right_cancel₀ hy ((h y).trans (one_mul _).symm))
  have hc : IsClopen (a.ker : Set Z) := ⟨a.ker.isClosed_of_isOpen ho, ho⟩
  have hu := hc.eq_univ ⟨1, a.ker.one_mem⟩
  ext z : 1
  change z ∈ (a.ker : Set Z)
  rw [hu]
  exact Set.mem_univ _

namespace Coordinates

variable {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)} {m : A.Measures D ha}
  (e : Coordinates P m)

/-- A single linked orbital that is nonzero at any translate detects cancellation. -/
theorem matchesTranslates_iff (h : e.PureMatching)
    (hm : SpecialMeasureStatement.{u}) (ho : SpecialOrbitalStatement.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) :
    MatchesTranslates m e.f₀ e.g₀ ↔ multiplier (fun i => (P i).a) = 1 ∨
      ∀ (x : positiveTwistedCentre θ) (U : AdmissibleTriple D) (q : A.M.FPoints D),
        U.A.Links A D U.point q → ∀ _ : A.OrbitalData D q,
          U.pair.orbital (translate x e.f₀) = 0 := by
  constructor
  · intro ht
    by_cases hc : multiplier (fun i => (P i).a) = 1
    · exact Or.inl hc
    right
    intro x U q link r
    by_contra hx
    let _ := hG.isAffineHom
    let _ := hG.smooth
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let _ := connected_twistedCentre hG θ
    let b := specialOrbitalFunction hm ho hG hθ hr U.pair e.f₀ hf
    exact hc (trivial_of_fixing _ b b.continuous hx
      (fun y => (e.weighted h y U q link r).symm.trans (ht y U q link r)))
  · rintro (hc | hv)
    · exact e.matchesTranslates h hc
    intro x U q link r
    rw [e.weighted h x U q link r, hv x U q link r, mul_zero]

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
