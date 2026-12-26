import Langlands.Endoscopy.TransferFactor.ArchCentralProductInterpolation
import Mathlib.MeasureTheory.Integral.Pi

/-! # Product measures for special and stable orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

universe u v w z

/-- A product of local weighted parameter spaces together with the remaining factors. -/
structure Piece {I : Type w} (V : I → Type v) where
  Y : Type z
  Z : I → Type z
  [my : MeasurableSpace Y]
  [mz : ∀ i, MeasurableSpace (Z i)]
  ν : Measure Y
  localMeasure : ∀ i, Measure (Z i)
  [sy : SigmaFinite ν]
  [sz : ∀ i, SigmaFinite (localMeasure i)]
  tail : Y → ℂ
  weight : ∀ i, Z i → ℂ
  point : ∀ i, Z i → V i

attribute [local instance] Piece.my Piece.mz Piece.sy Piece.sz

namespace Piece
variable {I : Type w} {V : I → Type v} (p : Piece V)

def scalar : ℂ := ∫ y, p.tail y ∂p.ν

def value (i : I) (f : V i → ℂ) : ℂ :=
  ∫ x, p.weight i x * f (p.point i x) ∂p.localMeasure i

abbrev Space := p.Y × (∀ i, p.Z i)

variable [Fintype I]

def volume : Measure p.Space := p.ν.prod (Measure.pi p.localMeasure)

def density (t : p.Space) : ℂ := p.tail t.1 * ∏ i, p.weight i (t.2 i)

theorem integral (f : ∀ i, V i → ℂ) :
    (∫ t, p.density t * ∏ i, f i (p.point i (t.2 i)) ∂p.volume) =
      p.scalar * ∏ i, p.value i (f i) := by
  simp only [density, mul_assoc, ← Finset.prod_mul_distrib, volume]
  rw [integral_prod_mul p.tail (fun t : ∀ i, p.Z i =>
      ∏ i, p.weight i (t i) * f i (p.point i (t i))),
    integral_fintype_prod_eq_prod (fun i t => p.weight i t * f i (p.point i t))]
  rfl

variable {X : Type u} [MeasurableSpace X] {J : Type*} [Fintype J]

/-- A finite decomposition of the underlying measure. The weight and each
coordinate agree almost everywhere after pulling back to every piece. -/
def Covers (b : J → Piece V) (dx : Measure X) (w : X → ℂ) (π : ∀ i, X → V i) : Prop :=
  ∃ φ : ∀ j, (b j).Space → X, (∀ j, AEMeasurable (φ j) (b j).volume) ∧
    dx = ∑ j, (b j).volume.map (φ j) ∧
    ∀ j, ∀ᵐ t ∂(b j).volume, w (φ j t) = (b j).density t ∧
      ∀ i, π i (φ j t) = (b j).point i (t.2 i)

theorem Covers.expand {b : J → Piece V} {dx : Measure X} {w : X → ℂ} {π : ∀ i, X → V i}
    (h : Covers b dx w π) (f : ∀ i, V i → ℂ)
    (hf : Integrable (fun a => w a * ∏ i, f i (π i a)) dx) :
    (∫ a, w a * ∏ i, f i (π i a) ∂dx) =
      ∑ j, (b j).scalar * ∏ i, (b j).value i (f i) := by
  obtain ⟨φ, hφ, rfl, he⟩ := h
  have hi := integrable_finsetSum_measure.mp hf
  rw [integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_map (hφ j) (hi j hj).aestronglyMeasurable, ← (b j).integral f]
  apply integral_congr_ae
  filter_upwards [he j] with t ht
  simp only [ht.1, ht.2]

end Piece

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open Global Centralizer GaloisH1 StableIndexCount OrbitalAverage
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Coordinates
variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)}
  {m : A.Measures D ha} (e : Coordinates P m)
  {J : Type*} [Fintype J]

/-- The special orbital measure, with its Kottwitz sign, character and fixed tail. -/
def SpecialCover (U : AdmissibleTriple D)
    (b : J → Piece (fun i => rationalPoints (P i).C.G)) : Prop :=
  letI := U.pair.base.dx.topology
  letI := borel (U.pair.base.P.Space D)
  Piece.Covers b U.pair.base.dx.measure
    (fun a => ((U.pair.base.P.sign D a).val : ℂ) *
      (U.pair.base.P.pairing D U.pair.character a : ℂ) *
        e.srcTail (U.pair.base.P.endpoint D a))
    (fun i a => e.src i (U.pair.base.P.endpoint D a))

/-- The stable homogeneous measure, using the origin chart at the rational conorm. -/
def StableCover {q : A.M.FPoints D} (r : A.OrbitalData D q)
    (b : J → Piece (fun i => rationalPoints (P i).C.J)) : Prop :=
  letI := r.dx.topology
  letI := borel (Kappa.Space r.unitPoint)
  Piece.Covers b r.dx.measure
    (fun a => Kappa.weight r.unitPoint r.R 1 a *
      e.tgtTail (A.chart D (A.diagonalPoint D q) (Kappa.endpoint r.unitPoint a)))
    (fun i a => e.tgt i (A.chart D (A.diagonalPoint D q) (Kappa.endpoint r.unitPoint a)))

set_option maxHeartbeats 600000 in
theorem special_expansion {U : AdmissibleTriple D}
    {b : J → Piece (fun i => rationalPoints (P i).C.G)}
    (h : e.SpecialCover U b) (f : Sources P)
    (hf : U.pair.base.dx.Good U.pair.character (e.source f)) :
    U.pair.orbital (e.source f) =
      ∑ j, (b j).scalar * ∏ i, (b j).value i (f i).val := by
  let := U.pair.base.dx.topology
  let := borel (U.pair.base.P.Space D)
  dsimp only [SpecialCover] at h
  unfold AdmissiblePair.orbital Enlargement.Volume.orbital
  simp only [Enlargement.integrand, source, ← mul_assoc]
  apply h.expand (fun i => (f i).val)
  apply hf.2.2.congr
  exact Filter.Eventually.of_forall fun a => by
    simp only [Enlargement.integrand, source, mul_assoc]

set_option maxHeartbeats 600000 in
theorem stable_expansion {q : A.M.FPoints D} {r : A.OrbitalData D q}
    {b : J → Piece (fun i => rationalPoints (P i).C.J)}
    (h : e.StableCover r b) (g : Targets P) (hg : r.Good (e.target g)) :
    r.orbital (e.target g) =
      ∑ j, (b j).scalar * ∏ i, (b j).value i (g i).val := by
  let := r.dx.topology
  let := borel (Kappa.Space r.unitPoint)
  dsimp only [StableCover] at h
  unfold EllipticEndoscopy.OrbitalData.orbital Kappa.orbital
  simp only [Kappa.integrand, EllipticEndoscopy.pull, Function.comp_apply, target, ← mul_assoc]
  apply h.expand (fun i => (g i).val)
  simp only [mul_assoc]
  exact hg.2.2

/-- Product measure descriptions on both sides, with equal integrated tail
weights and simultaneous regular interpolation of each pair of local integrals. -/
def OrbitalPieces : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q, ∃ (n : ℕ)
      (s : Fin n → Piece.{_,_,z} (fun i => rationalPoints (P i).C.G))
      (t : Fin n → Piece.{_,_,z} (fun i => rationalPoints (P i).C.J)),
      e.SpecialCover U s ∧ e.StableCover r t ∧
      (∀ j, (s j).scalar = (t j).scalar) ∧
      ∀ j i, Interpolates (P i).regular
        (Sum.elim (fun f => (s j).value i f.val) (fun g => (t j).value i g.val))

set_option maxHeartbeats 800000 in
theorem localExpansion_of_orbitalPieces (h : e.OrbitalPieces)
    (ho : SpecialOrbitalStatement.{u}) (hk : KappaOrbitalStatement.{u})
    (hG : IsConnectedReductive G) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hf : ∀ f, IsTest hG (e.source f)) (hg : ∀ g, A.TestFunction D (e.target g)) :
    e.LocalExpansion := by
  intro U q link r
  obtain ⟨n, s, t, hs, ht, he, hb⟩ := h U q link r
  refine ⟨n, fun j => (s j).scalar, fun j i =>
    Sum.elim (fun f => (s j).value i f.val) (fun g => (t j).value i g.val), hb, ?_, ?_⟩
  · intro f
    apply e.special_expansion hs f
    exact ((ho hG D U.pair.base.P U.pair.base.special hθ hr U.pair.base.dx
      U.pair.base.normalized).2 U.pair.character _ (hf f)).1
  · intro g
    simp_rw [he]
    exact e.stable_expansion ht g (r.good hk (hg g))

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
