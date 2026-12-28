import Langlands.Endoscopy.Real.ProductRealRotationConeSupport

/-! # The support pairing determined by a cone witness -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticClifford (specialOrbit_differential_eq)
attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {d : ℝˣ} {e : Chart d z} {ρ : ℂ}

universe u v w r p
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure]
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a)) (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
  {n : ℕ} {B : OrthogonalBlocks φ.toFull (Fin n)} (Q : RealPacketProjection B)
  (y : φ.dualCentralizer)
  (T : TraceModel C a (Subtype.val : Pos (chamberSigns hn (S.E.symm y)) → Index s))
  (U : TraceModel C a (Subtype.val : Neg (chamberSigns hn (S.E.symm y)) → Index s))

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
local notation "ho" => OrderedPresentation.nonempty h hx ha hn

variable [NeZero m] (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ)
  (h0 : C.weight (chamberOrder hn none) = 0)
  (hw : ∃ X : F.OrientedClasses.{u,v,w} μ φ, InRotationCone hn ρ E X)

/-- Use the signs of a class satisfying the cone test as the origin. -/
def conePairing (B' : OrthogonalBlocks φ.toFull (Fin n))
    (hw : ∃ X : F.OrientedClasses.{u,v,w} μ φ, InRotationCone hn ρ E X)
    (hp : Nonempty (OrderedPresentation hn φ)) (X : F.OrientedClasses.{u,v,w} μ φ) :
    AddChar (B'.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B'))) ℂ :=
  supportPairingAt B' (supportSigns hn z hw.choose).property hp X

include hP hind h hx ha M hr hreal h0 hw in
theorem exists_alternating_chart :
    ∃ (j : Chart d (alternating m)) (J : ComplexChart j), E.Stable J := by
  have hz := ((exists_inRotationCone_iff hc ht hP hind h hx ha M E hr hreal h0).mp hw).1
  exact (realEllipticStable.range E realEllipticComplexification realEllipticSignature
    (alternating m)).mpr (by rw [hz]; exact ((realEllipticSignature m d).1 z).mp ⟨e⟩)

include hP hind h hx ha M hr hreal h0 hw in
theorem coneReference_of_alternating {j : Chart d (alternating m)} (J : ComplexChart j) :
    C.ConeReference hn ρ J := by
  have hc' := ((exists_inRotationCone_iff hc ht hP hind h hx ha M E hr hreal h0).mp hw).2
  exact ⟨h0, by rw [specialOrbit_differential_eq hr hreal]; exact hc'⟩

include hP hind h hx ha M hr hreal h0 in
set_option maxHeartbeats 800000 in
theorem conePairing_eq (B' : OrthogonalBlocks φ.toFull (Fin n))
    (hz : positivePlanes (alternating m) = positivePlanes z)
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    conePairing E B' hw ho X = supportPairingAt B' hz ho X := by
  have he : supportSigns hn z hw.choose = ⟨alternating m,hz⟩ := Subtype.ext
    (InRotationCone.signs hc ht hP hind h hx ha M E hr hreal h0 hw.choose hw.choose_spec)
  change supportPairingAt B' (supportSigns hn z hw.choose).property ho X = _
  rw [he]

include hP hind h hx ha M hr hreal h0 in
theorem conePairing_one_iff (B' : OrthogonalBlocks φ.toFull (Fin n))
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    conePairing E B' hw ho X = 1 ↔ InRotationCone hn ρ E X := by
  obtain ⟨j,J,_⟩ := exists_alternating_chart hc ht hP hind h hx ha M E hr hreal h0 hw
  have hJ := coneReference_of_alternating hc ht hP hind h hx ha M E hr hreal h0 hw J
  rw [conePairing_eq hc ht hP hind h hx ha M E hr hreal h0 hw B' (chart_signature e j),
    supportPairingAt_one_iff_cone h hx ha hr hreal hJ B' (e := e),
    inRotationCone_iff_chart hc ht hP hind h hx ha M E hr hreal h0]

include hP hind h hx ha M hr hreal h0 hw in
theorem unique_inRotationCone : ∃! X : F.OrientedClasses.{u,v,w} μ φ, InRotationCone hn ρ E X := by
  refine ⟨hw.choose,hw.choose_spec,fun X hX => ?_⟩
  apply (supportSigns_bijective hc ht hP hind h hx ha M E).1
  exact Subtype.ext ((InRotationCone.signs hc ht hP hind h hx ha M E hr hreal h0 X hX).trans
    (InRotationCone.signs hc ht hP hind h hx ha M E hr hreal h0 hw.choose hw.choose_spec).symm)

set_option maxHeartbeats 1600000 in
include hP hind h hx ha M hr hreal h0 in
theorem conePairing_ordinary_iff (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ {j : Chart d (alternating m)} (J : ComplexChart j), E.Stable J →
      ∀ p : RotationSigns (S.E.symm y) → Equiv.Perm (Index s),
        (∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn (S.E.symm y)) →
      ∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.ordinarySum T U p) ↔
      c = fun X => conePairing E B hw ho X (Q.p₀ (specialEquiv φ y)).toAdd := by
  have hiff (j : Chart d (alternating m)) (J : ComplexChart j) (hs : E.Stable J)
      (p : RotationSigns (S.E.symm y) → Equiv.Perm (Index s))
      (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn (S.E.symm y)) :=
    supportPairingAt_ordinary_iff hc ht hP hind h hx ha M E S Q y T U hs hr hreal
      (coneReference_of_alternating hc ht hP hind h hx ha M E hr hreal h0 hw J) p hp c
  constructor
  · intro hall
    obtain ⟨j,J,hs⟩ := exists_alternating_chart hc ht hP hind h hx ha M E hr hreal h0 hw
    obtain ⟨p,hp⟩ := exists_matching_permutations hn (S.E.symm y)
    simp_rw [conePairing_eq hc ht hP hind h hx ha M E hr hreal h0 hw B (chart_signature e j)]
    exact (hiff j J hs p hp).mp (hall J hs p hp)
  · intro he j J hs p hp
    apply (hiff j J hs p hp).mpr
    simp_rw [conePairing_eq hc ht hP hind h hx ha M E hr hreal h0 hw B (chart_signature e j)] at he
    exact he

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
