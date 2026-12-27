import Langlands.Endoscopy.TransferFactor.ArchCentralFixed
import Langlands.Endoscopy.TransferFactor.ArchCentralUniformizer

/-! # Detecting central cancellation on one nonzero linked orbital -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open GroupScheme Global Global.AdelicGroupPoints Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

universe u v w

open private parametric from Langlands.Endoscopy.TransferFactor.ArchCentralRigidity

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 3200000 in
/-- Continuity and compact support of the stable integral as the test moves. -/
theorem stable_shift (H : Inputs.{u}) {q : A.M.FPoints D} (r : A.OrbitalData D q)
    {g : A.FunctionSpace D} (hg : A.TestFunction D g) :
    Continuous (fun z => r.orbital (shift A D z g)) ∧
      HasCompactSupport (fun z => r.orbital (shift A D z g)) := by
  let _ := A.M.reductive.isAffineHom
  let _ := A.M.reductive.smooth
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  have hcl := closed_twistedCentre H.centre A.M.reductive r.origin.φ
  rw [r.origin.fixed] at hcl
  let : LocallyCompactSpace (positiveCentre A.M.group) := hcl.locallyCompactSpace
  let : SecondCountableTopology (positiveCentre A.M.group) :=
    TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints F A.M.group)
      (fun z : positiveCentre A.M.group => z.val)
  let : FirstCountableTopology (positiveCentre A.M.group) :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  let _ := r.dx.topology
  let _ := borel (Kappa.Space r.unitPoint)
  let : BorelSpace (Kappa.Space r.unitPoint) := ⟨rfl⟩
  have hx := ((H.homogeneous A.M.reductive r.origin.φ 1 r.origin.elliptic.1).2
    r.dx r.normalized).1
  let _ := hx.1
  let _ := hx.2.1
  let _ := hx.2.2.2.2.1
  have hk := H.kappa A.M.reductive r.origin.φ r.origin.elliptic.1 r.origin.regular
    r.unitPoint r.dx r.normalized
  have he := hk.1.2.1
  rw [r.origin.fixed] at he
  have hw : Continuous (Kappa.weight r.unitPoint r.R 1) :=
    (hk.1.2.2.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
      (continuous_subtype_val.comp (hk.2 r.R 1).1)
  have eq : (fun z => r.orbital (shift A D z g)) = fun z : positiveCentre A.M.group =>
      ∫ a, Kappa.weight r.unitPoint r.R 1 a *
        A.pull D q g (z.val * Kappa.endpoint r.unitPoint a) ∂r.dx.measure := by
    funext z
    unfold EllipticEndoscopy.OrbitalData.orbital Kappa.orbital
    apply integral_congr_ae
    exact Eventually.of_forall fun a => congrArg (Kappa.weight r.unitPoint r.R 1 a * ·)
      (congrArg g (A.chart_mul D (A.diagonalPoint D q) z.val (Kappa.endpoint r.unitPoint a)))
  rw [eq]
  exact parametric (X := Kappa.Space r.unitPoint) (Z := positiveCentre A.M.group)
    r.dx.measure (Kappa.weight r.unitPoint r.R 1)
    (fun t : positiveCentre A.M.group × Kappa.Space r.unitPoint =>
      t.1.val * Kappa.endpoint r.unitPoint t.2) (A.pull D q g) hw he
        (hg (A.diagonalPoint D q)).1.1 (hg (A.diagonalPoint D q)).2.1

theorem continuous_flow (hG : IsConnectedReductive G) (X : fixedSpace θ) :
    Continuous (flow hG X) :=
  (continuous_centreExp hG θ).comp (continuous_id.smul continuous_const)

namespace Coordinates
variable {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)}
  {m : A.Measures D ha} (e : Coordinates P m)

/-- A linked orbital with a chosen point of nonvanishing on the source. -/
structure Observation where
  U : AdmissibleTriple D
  q : A.M.FPoints D
  link : U.A.Links A D U.point q
  r : A.OrbitalData D q
  x : positiveTwistedCentre θ
  ne : U.pair.orbital (translate x e.f₀) ≠ 0

namespace Observation
variable {e} (o : e.Observation)

def special (y : positiveTwistedCentre θ) : ℂ :=
  o.U.pair.orbital (translate y e.f₀)

def stable (y : positiveTwistedCentre θ) : ℂ :=
  o.r.orbital (shift A D (m.n y) e.g₀)

def ratio (y : positiveTwistedCentre θ) : ℂ := o.stable y / o.special y

theorem ratio_eq (h : e.Weighted) {y : positiveTwistedCentre θ} (hy : o.special y ≠ 0) :
    o.ratio y = (multiplier (fun i => (P i).a) y : ℂ) := by
  rw [ratio, div_eq_iff hy]
  exact h y o.U o.q o.link o.r

theorem continuous_special (H : Inputs.{u}) (hG : IsConnectedReductive G)
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ) (hf : IsTest hG e.f₀) :
    Continuous o.special :=
  (special_translate H.measure H.orbital hG hθ hr o.U.pair e.f₀ hf).1

include o in
set_option maxHeartbeats 600000 in
/-- A single nonzero orbital forces continuity of the product character. -/
theorem continuous_multiplier (h : e.Weighted) (H : Inputs.{u}) (hG : IsConnectedReductive G)
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀) :
    Continuous (multiplier (fun i => (P i).a)) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hs := o.continuous_special H hG hθ hr hf
  have ht : Continuous o.stable := (stable_shift H o.r hg).1.comp m.n.continuous
  have hx : o.special o.x ≠ 0 := o.ne
  have hq : ContinuousAt o.ratio o.x := ht.continuousAt.div hs.continuousAt hx
  let a := multiplier (fun i => (P i).a)
  have hax : ContinuousAt a o.x := by
    apply Units.isEmbedding_val₀.isInducing.continuousAt_iff.mpr
    apply hq.congr
    filter_upwards [hs.continuousAt.eventually_ne hx] with y hy
    exact o.ratio_eq h hy
  apply continuous_of_continuousAt_one a
  have hx' : ContinuousAt a (o.x * 1) := by simpa only [mul_one] using hax
  have h' : ContinuousAt (fun y => (a o.x)⁻¹ * a (o.x * y)) 1 :=
    continuousAt_const.mul (hx'.comp (continuousAt_const.mul continuousAt_id))
  simpa only [map_mul, inv_mul_cancel_left] using h'

/-- The ratio of the stable and special integrals changes by a root of unity,
with the special integral still nonzero at the new point. -/
def TorsionChange (z : positiveTwistedCentre θ) : Prop :=
  o.special (o.x * z) ≠ 0 ∧ IsOfFinOrder (o.ratio (o.x * z) / o.ratio o.x)

theorem torsionChange_iff (h : e.Weighted) (z : positiveTwistedCentre θ) :
    o.TorsionChange z ↔ o.special (o.x * z) ≠ 0 ∧
      IsOfFinOrder (multiplier (fun i => (P i).a) z) := by
  unfold TorsionChange
  refine and_congr_right fun hz => ?_
  rw [o.ratio_eq h hz, o.ratio_eq h o.ne, map_mul, Units.val_mul, mul_comm,
    mul_div_cancel_right₀ _ (Units.ne_zero _), Units.isOfFinOrder_val]

/-- Two samples along every direction, with a common positive scale for
the two logarithms in that direction. -/
def TwoSamples (hG : IsConnectedReductive G) (S : Set (fixedSpace θ)) : Prop :=
  ∀ X ∈ S, ∃ ε : ℝ, 0 < ε ∧
    o.TorsionChange (flow hG X (ε * Real.log 2)) ∧
    o.TorsionChange (flow hG X (ε * Real.log 3))

theorem twoSamples_of_cancel (h : e.Weighted) (hG : IsConnectedReductive G)
    (hs : Continuous o.special) (hc : multiplier (fun i => (P i).a) = 1)
    (S : Set (fixedSpace θ)) : o.TwoSamples hG S := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro X _
  have near (t : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, o.TorsionChange (flow hG X (ε * t)) := by
    have h₀ : Continuous (fun ε : ℝ => o.special (o.x * flow hG X (ε * t))) :=
      hs.comp (continuous_const.mul ((continuous_flow hG X).comp
        (continuous_id.mul continuous_const)))
    have hx : o.special (o.x * flow hG X (0 * t)) ≠ 0 := by
      simpa only [zero_mul, flow_zero, mul_one] using (show o.special o.x ≠ 0 from o.ne)
    filter_upwards [(h₀.continuousAt.eventually_ne hx).filter_mono nhdsWithin_le_nhds]
      with ε hε
    exact (o.torsionChange_iff h _).mpr ⟨hε, by rw [hc]; exact IsOfFinOrder.one⟩
  exact ((eventually_mem_nhdsWithin.and
    ((near (Real.log 2)).and (near (Real.log 3))))).exists

theorem cancel_of_twoSamples (h : e.Weighted) (hG : IsConnectedReductive G)
    (ha' : Continuous (multiplier (fun i => (P i).a)))
    {S : Set (fixedSpace θ)} (hS : Submodule.span ℝ S = ⊤)
    (ht : o.TwoSamples hG S) : multiplier (fun i => (P i).a) = 1 := by
  let a := multiplier (fun i => (P i).a)
  have hall (X : fixedSpace θ) : ∀ t, a (flow hG X t) = 1 := by
    have hX : X ∈ Submodule.span ℝ S := by rw [hS]; exact Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨ε, hε, h₂, h₃⟩ := ht X hX
      have ht' := trivial_of_two_primes (fun t => a (flow hG X (ε * t)))
        (ha'.comp ((continuous_flow hG X).comp (continuous_const.mul continuous_id)))
        (by simp) (fun t s => by rw [mul_add, flow_add, map_mul])
        ((o.torsionChange_iff h _).mp h₂).2 ((o.torsionChange_iff h _).mp h₃).2
      intro t
      simpa only [mul_div_cancel₀ _ hε.ne'] using ht' (t / ε)
    | zero => simp [flow]
    | add X Y _ _ hx hy =>
      intro t
      have hxy : flow hG (X + Y) t = flow hG X t * flow hG Y t := by
        simp [flow, smul_add]
      rw [hxy, map_mul, hx, hy, one_mul]
    | smul r X _ hx =>
      intro t
      simpa only [flow, mul_smul] using hx (t * r)
  apply MonoidHom.ext
  intro z
  simpa [flow, a] using hall ((centreLog hG θ) z).toAdd 1

include o in
theorem matchesTranslates_iff_cancel (h : e.Weighted) (H : Inputs.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) :
    MatchesTranslates m e.f₀ e.g₀ ↔ multiplier (fun i => (P i).a) = 1 := by
  refine ⟨fun ht => ?_, h.matchesTranslates⟩
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ := connected_twistedCentre hG θ
  exact trivial_of_fixing _ o.special (o.continuous_special H hG hθ hr hf) (x := o.x) o.ne
    (fun y => (h y o.U o.q o.link o.r).symm.trans (ht y o.U o.q o.link o.r))

/-- The ratios for this one orbital suffice for matching every linked pair. -/
theorem matchesTranslates_iff_twoSamples (h : e.Weighted) (H : Inputs.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀)
    {S : Set (fixedSpace θ)} (hS : Submodule.span ℝ S = ⊤) :
    MatchesTranslates m e.f₀ e.g₀ ↔ o.TwoSamples hG S := by
  rw [o.matchesTranslates_iff_cancel h H hG hθ hr hf]
  exact ⟨fun hc => o.twoSamples_of_cancel h hG (o.continuous_special H hG hθ hr hf) hc S,
    o.cancel_of_twoSamples h hG (o.continuous_multiplier h H hG hθ hr hf hg) hS⟩

open Global.PositiveRealTorus Langlands.Endoscopy.TransferFactor.ArchCentral.Dilation

include o in
/-- The finite-place version when the product is identified with the positive
restriction of an adelic character. -/
theorem matchesTranslates_iff_uniformizers (h : e.Weighted) (H : Inputs.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) {B : Type u} [Fintype B] [DecidableEq B]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (b : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) B)
    [IsAffine T.toGrp.X.left] (χ : AdelicGroupPoints F T.toGrp →ₜ* ℂˣ)
    {j : T.toGrp ⟶ G} (hj : IsTwistedSplitComponent θ j)
    (hχ : ∀ q, χ (rational F T.toGrp q) = 1)
    (he : ∀ x : intrinsicSubgroup F T, χ x.val = ∏ i, (P i).a (intoCentre T hj x)) :
    MatchesTranslates m e.f₀ e.g₀ ↔ ∀ k, uniformizerProduct T b χ k 2 (by decide) = 1 ∧
      uniformizerProduct T b χ k 3 (by decide) = 1 :=
  (o.matchesTranslates_iff_cancel h H hG hθ hr hf).trans
    (cancel_iff_uniformizers T b χ hG hj _ hχ he)

end Observation

variable {e}

/-- In the absence of any nonvanishing observation, the weighted comparison
already makes every linked target integral zero. -/
theorem Weighted.matchesTranslates_of_isEmpty (h : e.Weighted) [IsEmpty e.Observation] :
    MatchesTranslates m e.f₀ e.g₀ := by
  intro x U q link r
  have hz : U.pair.orbital (translate x e.f₀) = 0 := by
    by_contra hx
    exact isEmptyElim (⟨U, q, link, r, x, hx⟩ : e.Observation)
  rw [h x U q link r, hz, mul_zero]

theorem averaged_of_twoSamples (o : e.Observation) (hp : e.OrbitalPieces)
    (H : Inputs.{u}) {hG : IsConnectedReductive G} (hθ : IsQuasiSemisimple θ 1)
    (hr : SplitRegular θ) (M : EllipticMeasures hG θ)
    (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀)
    {S : Set (fixedSpace θ)} (hS : Submodule.span ℝ S = ⊤) (ht : o.TwoSamples hG S) :
    m.AveragedMatching M e.g₀ e.f₀ :=
  averaged H hθ hr M m hf hg
    ((o.matchesTranslates_iff_twoSamples (e.weighted_of_pieces hp H hG hθ hr hf hg)
      H hG hθ hr hf hg hS).mpr ht)

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
