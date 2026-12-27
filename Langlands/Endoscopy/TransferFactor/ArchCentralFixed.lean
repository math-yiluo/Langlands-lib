import Langlands.Endoscopy.TransferFactor.ArchCentralOrbitalPieces
import Langlands.Endoscopy.TransferFactor.ArchCentralRigidity

/-! # Comparison of the translates of one fixed product -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open GroupScheme Global Global.AdelicGroupPoints Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

universe u v w

theorem Interpolates.scale_eq {X R : Type*} {E : X → R → ℂ} {d : X → ℂ}
    (h : Interpolates E d) {x y : X} {z : ℂ} (he : ∀ r, E x r = z * E y r) :
    d x = z * d y := by
  classical
  obtain ⟨c, hc⟩ := h {x, y}
  rw [← hc x (by simp), ← hc y (by simp)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

private theorem weighted_pull {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y]
    (dx : Measure X) [IsFiniteMeasureOnCompacts dx] (w : X → ℂ) (p : X → Y)
    (z : Y) (f : Y → ℂ) (hw : Continuous w) (hp : IsProperMap p)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun a => w a * f (z * p a)) ∧
    HasCompactSupport (fun a => w a * f (z * p a)) ∧
    Integrable (fun a => w a * f (z * p a)) dx := by
  have he : IsProperMap (fun a => z * p a) :=
    (Homeomorph.mulLeft z).isProperMap.comp hp
  have h₁ : Continuous (fun a => w a * f (z * p a)) := hw.mul (hf.comp he.continuous)
  have h₂ : HasCompactSupport (fun a => w a * f (z * p a)) := by
    refine HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hc.isCompact) ?_
    intro x hx
    exact subset_tsupport f (right_ne_zero_of_mul hx)
  exact ⟨h₁, h₂, h₁.integrable_of_hasCompactSupport h₂⟩

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}

set_option maxHeartbeats 1000000 in
theorem good_translate (H : Inputs.{u}) (hG : IsConnectedReductive G)
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ) (B : AdmissiblePair D)
    {f : Test G} (hf : IsTest hG f) (z : positiveTwistedCentre θ) :
    B.base.dx.Good B.character (translate z f) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let X := B.base
  let _ := X.dx.topology
  let _ := borel (X.P.Space D)
  let : BorelSpace (X.P.Space D) := ⟨rfl⟩
  have hx := ((H.measure hG D X.P X.special).2 X.dx X.normalized).1
  let _ := hx.1
  let _ := hx.2.2.2.2.1
  have hg := (H.orbital hG D X.P X.special hθ hr X.dx X.normalized).1
  exact weighted_pull X.dx.measure
    (fun a => ((X.P.sign D a).val : ℂ) * (X.P.pairing D B.character a : ℂ))
    (X.P.endpoint D) z.val f
    ((hg.2.2.2.1.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
      (continuous_subtype_val.comp (hg.2.2.2.2 B.character))) hg.1 hf.1.1 hf.2.1

set_option maxHeartbeats 1000000 in
theorem good_shift (H : Inputs.{u}) {q : A.M.FPoints D} (r : A.OrbitalData D q)
    {g : A.FunctionSpace D} (hg : A.TestFunction D g) (z : positiveCentre A.M.group) :
    r.Good (shift A D z g) := by
  let _ := A.M.reductive.isAffineHom
  let _ := A.M.reductive.smooth
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  let _ := r.dx.topology
  let _ := borel (Kappa.Space r.unitPoint)
  let : BorelSpace (Kappa.Space r.unitPoint) := ⟨rfl⟩
  have hx := ((H.homogeneous A.M.reductive r.origin.φ 1 r.origin.elliptic.1).2
    r.dx r.normalized).1
  let _ := hx.1
  let _ := hx.2.2.2.2.1
  have hk := H.kappa A.M.reductive r.origin.φ r.origin.elliptic.1 r.origin.regular
    r.unitPoint r.dx r.normalized
  have hw : Continuous (Kappa.weight r.unitPoint r.R 1) :=
    (hk.1.2.2.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
      (continuous_subtype_val.comp (hk.2 r.R 1).1)
  have hp : A.pull D q (shift A D z g) = fun x => A.pull D q g (z.val * x) := by
    funext x
    exact congrArg g (A.chart_mul D (A.diagonalPoint D q) z.val x)
  unfold EllipticEndoscopy.OrbitalData.Good
  rw [hp]
  exact weighted_pull r.dx.measure _ (Kappa.endpoint r.unitPoint) z.val (A.pull D q g)
    hw hk.1.1 (hg _).1.1 (hg _).2.1

open Langlands.Analysis SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Coordinates
variable {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)}
  {m : A.Measures D ha} (e : Coordinates P m)

theorem target_shift (x : positiveTwistedCentre θ) :
    e.target (fun i => translatedAux (P i).C.S (P i).C.W ((P i).w x) (P i).C.g) =
      shift A D (m.n x) e.g₀ := by
  funext y
  simp only [OrbitalAverage.shift, g₀, target, e.tgt_fixed, e.tgt_mul]
  rfl

/-- The comparison for the translates of this one pair, retaining the multiplier. -/
def Weighted : Prop :=
  ∀ (x : positiveTwistedCentre θ) (U : AdmissibleTriple D) (q : A.M.FPoints D),
    U.A.Links A D U.point q → ∀ r : A.OrbitalData D q,
      r.orbital (shift A D (m.n x) e.g₀) =
        (multiplier (fun i => (P i).a) x : ℂ) * U.pair.orbital (translate x e.f₀)

set_option maxHeartbeats 1200000 in
/-- Only the original two global products need to be test functions. -/
theorem weighted_of_pieces (h : e.OrbitalPieces) (H : Inputs.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀) : e.Weighted := by
  intro x U q link r
  obtain ⟨n, s, t, hs, ht, he, hb⟩ := h U q link r
  let f : Sources P := fun i => Central.pull (P i).C.V ((P i).z x) (P i).C.f
  let g : Targets P := fun i => translatedAux (P i).C.S (P i).C.W ((P i).w x) (P i).C.g
  have hfx : e.source f = translate x e.f₀ := e.source_pull x
  have hgx : e.target g = shift A D (m.n x) e.g₀ := e.target_shift x
  have h₁ := good_translate H hG hθ hr U.pair hf x
  have h₂ := good_shift H r hg (m.n x)
  rw [← hfx] at h₁
  rw [← hgx] at h₂
  have hv (j : Fin n) (i : I) : (t j).value i (g i).val =
      ((P i).a x : ℂ) * (s j).value i (f i).val :=
    (hb j i).scale_eq (x := Sum.inr (g i)) (y := Sum.inl (f i)) (z := ((P i).a x : ℂ))
      fun R => (P i).target_eq R x
  rw [← hfx, ← hgx, e.special_expansion hs f h₁, e.stable_expansion ht g h₂,
    multiplier_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hv, he, Finset.prod_mul_distrib]
  exact mul_left_comm _ _ _

variable {e}

theorem Weighted.at_one (h : e.Weighted) : MatchesAtConorms A D e.f₀ e.g₀ := by
  intro U q link r
  simpa only [map_one, Units.val_one, one_mul, translate_one, shift_one] using h 1 U q link r

theorem Weighted.matchesTranslates (h : e.Weighted) (hc : multiplier (fun i => (P i).a) = 1) :
    MatchesTranslates m e.f₀ e.g₀ := by
  intro x U q link r
  rw [h x U q link r, hc, MonoidHom.one_apply, Units.val_one, one_mul]

theorem averaged_of_pieces (h : e.OrbitalPieces) (H : Inputs.{u})
    {hG : IsConnectedReductive G} (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (M : EllipticMeasures hG θ) (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀)
    (hc : multiplier (fun i => (P i).a) = 1) :
    m.AveragedMatching M e.g₀ e.f₀ :=
  averaged H hθ hr M m hf hg ((e.weighted_of_pieces h H hG hθ hr hf hg).matchesTranslates hc)

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
