import Langlands.Endoscopy.Real.ProductRealRotationOrigin
import Langlands.Endoscopy.Real.ProductRealRotationReference
import Langlands.Endoscopy.Real.RealEllipticOrbitFrame

/-! # Ordered cone references and the ordinary sum of joint traces -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating position)
open EllipticClifford (OrbitFrame whittakerCovector asymptoticCone specialOrbit)

attribute [local instance] RotationDatum.galoisAction
variable {s : Shape} {m : ℕ} {z z' : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
  {d : ℝˣ} {e : Chart d z} {j : Chart d z'} {J : ComplexChart j} {ρ : ℂ}
  {δ : EvenOrthogonal.full m d} {b : Points m}

namespace Chamber

/-- Read all but the smallest chamber weight in decreasing order. -/
def descending (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (i : Fin m) : ℕ :=
  C.weight (chamberOrder hn (some i))

theorem descending_strictAnti (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) :
    StrictAnti (C.descending hn) := by
  intro i j hij
  exact C.weight.strictMono ((chamberOrder_lt_iff hn (some j) (some i)).mpr hij)

theorem descending_pos (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (i : Fin m) :
    0 < C.descending hn i :=
  lt_of_le_of_lt (Nat.zero_le _) (C.weight.strictMono
    ((chamberOrder_lt_iff hn none (some i)).mpr i.isLt))

theorem stableWeight_descending_iff :
    stableWeight (C.descending hn) = C.weight ∘ chamberOrder hn ↔
      C.weight (chamberOrder hn none) = 0 := by
  constructor
  · exact fun h => (congrFun h none).symm
  · intro h
    funext i
    cases i with
    | none => exact h.symm
    | some i => rfl

/-- The weights end in zero and the special orbit of the ordered differential
has the specified Whittaker covector in its real asymptotic cone. -/
def ConeReference (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (ρ : ℂ) (J : ComplexChart j) : Prop :=
  C.weight (chamberOrder hn none) = 0 ∧ whittakerCovector m ∈ asymptoticCone
    (specialOrbit (EllipticFrame.differential ρ J (fun i => (C.descending hn i : ℝ))))

theorem ConeReference.frame [NeZero m] (h : C.ConeReference hn ρ J) (hr : ρ ^ 2 = d.val)
    (hreal : star ρ = if Even m then -ρ else ρ) :
    stableWeight (C.descending hn) = C.weight ∘ chamberOrder hn ∧ z' = alternating m ∧
      OrbitFrame d z' ρ (C.descending hn)
        (EllipticFrame.differential ρ J (fun i => (C.descending hn i : ℝ))) :=
  ⟨stableWeight_descending_iff.mpr h.1, EllipticClifford.orbitFrame
    (C.descending_strictAnti hn) (C.descending_pos hn) hr hreal h.2⟩

end Chamber

namespace IsRotationInvariant

variable {u : PairSigns m}
  (T : TraceModel C a (Subtype.val : Pos (chamberSigns hn u) → Index s))
  (U : TraceModel C a (Subtype.val : Neg (chamberSigns hn u) → Index s))
  (hb : IsRotationInvariant hn J l δ b)

/-- Weight the two simultaneous orientations by the ordinary pairing times the
ratio of the ordered denominators, with the assignments placed by `p`. -/
def ordinarySum (p : RotationSigns u → Equiv.Perm (Index s)) : ℂ :=
  ∑ v : RotationSigns u, hb.ordinaryFactor v.val *
    jointTrace (chamberSigns hn u) T.trace U.trace (l ∘ p v)

theorem jointSum_eq_ordinarySum [NeZero m] (hr : ρ ^ 2 = d.val)
    (hreal : star ρ = if Even m then -ρ else ρ) (h : C.ConeReference hn ρ J)
    (hl : denominator (coords l) ≠ 0) (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u) :
    hb.jointSum T U = hb.ordinarySum T U p := by
  rw [hb.jointSum_eq T U hl p hp, ordinarySum]
  exact Finset.sum_congr rfl fun v _ => congrArg (· * _)
    (hb.assignmentFactor_eq_ordinaryFactor hl (Or.inl (h.frame hr hreal).2.1) v)

end IsRotationInvariant

namespace Frame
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
  (hJ : E.Stable J)

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
local notation "ho" => OrderedPresentation.nonempty h hx ha hn

/-- Test the ordered signs read from a supporting exponent by allowing any
real chart of that signature and its complexification. -/
def HasConeChart (hn : s.NO = 2 * (m + 1)) (z : PairSigns m) (C : Chamber s k) (d : ℝˣ) (ρ : ℂ)
    (X : F.OrientedClasses.{u,v,w} μ φ) : Prop :=
  ∃ (f : Chart d (supportSigns hn z X).val) (L : ComplexChart f), C.ConeReference hn ρ L

variable [NeZero m] (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ)
  (hcone : C.ConeReference hn ρ J)

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsHaarMeasure] in
include hr hreal hcone in
theorem supportPairingAt_one_iff_cone (B' : OrthogonalBlocks φ.toFull (Fin n))
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    supportPairingAt B' (chart_signature e j) ho X = 1 ↔ HasConeChart hn z C d ρ X := by
  rw [supportPairingAt_one, HasConeChart]
  constructor
  · intro he
    rw [he]
    exact ⟨j,J,hcone⟩
  · rintro ⟨f,L,hl⟩
    exact (hl.frame hr hreal).2.1.trans (hcone.frame hr hreal).2.1.symm

include hP hind h hx ha M E hr hreal hcone in
theorem unique_cone_chart_row (B' : OrthogonalBlocks φ.toFull (Fin n)) :
    ∃! X : F.OrientedClasses.{u,v,w} μ φ, HasConeChart hn z C d ρ X := by
  simp_rw [← supportPairingAt_one_iff_cone h hx ha hr hreal hcone B' (e := e)]
  exact supportPairingAt_unique hc ht hP hind h hx ha M E B' (chart_signature e j)

set_option maxHeartbeats 1600000 in
include hP hind h hx ha M hJ hr hreal hcone in
theorem supportPairingAt_ordinary_iff (p : RotationSigns (S.E.symm y) → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn (S.E.symm y))
    (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.ordinarySum T U p) ↔
      c = fun X => supportPairingAt B (chart_signature e j) ho X (Q.p₀ (specialEquiv φ y)).toAdd := by
  rw [← supportPairingAt_iff hc ht hP hind h hx ha M E S Q y T U hJ c]
  constructor <;> intro hall l δ b hl hb t ht' <;> have hsum :=
    hb.jointSum_eq_ordinarySum T U hr hreal hcone hl.1 p hp
  · rw [hsum]
    exact hall l hl hb t ht'
  · rw [← hsum]
    exact hall l hl hb t ht'

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
