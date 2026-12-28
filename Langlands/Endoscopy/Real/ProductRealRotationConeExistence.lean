import Langlands.Endoscopy.Real.ProductRealRotationConeComparison
import Langlands.Endoscopy.Real.RealEllipticAlternatingCone

/-! # The alternating origin for a real rotation model -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticCorner

open EllipticPlanes

/-- The positive planes occupy positions `0, 2, …` up to and including `m` when even. -/
theorem positivePlanes_alternating (m : ℕ) : positivePlanes (alternating m) = m / 2 + 1 := by
  have parity (i : Option (Fin m)) : alternating m i = 1 ↔ Even (position i) := by
    unfold alternating
    rcases Nat.even_or_odd (position i) with he | ho
    · simp [he, he.neg_one_pow]
    · rw [ho.neg_one_pow]
      simp [Nat.not_even_iff_odd.mpr ho]
  let f : {i // alternating m i = 1} → Fin (m / 2 + 1) := fun i =>
    ⟨position i.val / 2, by
      have hi : position i.val ≤ m := by cases i.val <;> simp [position]
      omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      apply Subtype.ext
      apply position_injective
      have hij : position i.val / 2 = position j.val / 2 := congrArg Fin.val h
      obtain ⟨a,ha⟩ := (parity i.val).mp i.property
      obtain ⟨b,hb⟩ := (parity j.val).mp j.property
      omega
    · intro j
      obtain ⟨i,hi⟩ : ∃ i : Option (Fin m), position i = j.val + j.val := by
        by_cases h : j.val + j.val < m
        · exact ⟨some ⟨_,h⟩,rfl⟩
        · exact ⟨none,show m = _ by omega⟩
      exact ⟨⟨i,(parity i).mpr ⟨_,hi⟩⟩,Fin.ext (show position i / 2 = j.val by omega)⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).trans (Fintype.card_fin _)

/-- The chart forces the positive index to be the even number among `m+1` and `m+2`. -/
theorem alternating_signature {m : ℕ} {z : PairSigns m} {d : ℝˣ} (e : Chart d z) :
    positivePlanes (alternating m) = positivePlanes z := by
  have hz := ((realEllipticSignature m d).1 z).mp ⟨e⟩
  rw [positivePlanes_alternating]
  unfold positiveIndex at hz
  split at hz <;> omega

end Langlands.Endoscopy.Real.EllipticCorner

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating alternating_signature)
open EllipticClifford (alternating_cone)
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

theorem stable_alternating_chart :
    ∃ (j : Chart d (alternating m)) (J : ComplexChart j), E.Stable J := by
  apply (realEllipticStable.range E realEllipticComplexification realEllipticSignature _).mpr
  rw [alternating_signature e]
  exact ((realEllipticSignature m d).1 z).mp ⟨e⟩

variable [NeZero m] (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ)
  (h0 : C.weight (chamberOrder hn none) = 0)

include hP hind h hx ha M hr hreal h0 in
theorem inRotationCone_iff_alternating (X : F.OrientedClasses.{u,v,w} μ φ) :
    InRotationCone hn ρ E X ↔ (supportSigns hn z X).val = alternating m := by
  refine ⟨InRotationCone.signs hc ht hP hind h hx ha M E hr hreal h0 X,fun hz => ?_⟩
  rw [inRotationCone_iff_signed hc ht hP hind h hx ha M E hr hreal h0,hz]
  exact alternating_cone (fun _ _ hij => Nat.cast_lt.mpr (C.descending_strictAnti hn hij))
    (fun i => Nat.cast_pos.mpr (C.descending_pos hn i))

include hP hind h hx ha M hr hreal h0 in
theorem existsUnique_inRotationCone :
    ∃! X : F.OrientedClasses.{u,v,w} μ φ, InRotationCone hn ρ E X := by
  apply unique_inRotationCone hc ht hP hind h hx ha M E hr hreal h0
  obtain ⟨X,hX⟩ := (supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E).2
    ⟨alternating m,alternating_signature e⟩
  exact ⟨X,(inRotationCone_iff_alternating hc ht hP hind h hx ha M E hr hreal h0 X).mpr
    (congrArg Subtype.val hX)⟩

/-- Use the alternating signs in chamber order as the origin of the support pairing. -/
def alternatingPairing (e : Chart d z) (B' : OrthogonalBlocks φ.toFull (Fin n))
    (hp : Nonempty (OrderedPresentation hn φ)) (X : F.OrientedClasses.{u,v,w} μ φ) :
    AddChar (B'.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B'))) ℂ :=
  supportPairingAt B' (alternating_signature e) hp X

include hP hind h hx ha M hr hreal h0 in
theorem alternatingPairing_one_iff (B' : OrthogonalBlocks φ.toFull (Fin n))
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    alternatingPairing e B' ho X = 1 ↔ InRotationCone hn ρ E X := by
  rw [alternatingPairing,supportPairingAt_one,
    inRotationCone_iff_alternating hc ht hP hind h hx ha M E hr hreal h0]

set_option maxHeartbeats 1600000 in
omit [NeZero m] in
include hP hind h hx ha M in
theorem alternatingPairing_ordinary_iff_of_chart {j : Chart d (alternating m)} {J : ComplexChart j}
    (hs : E.Stable J) (p : RotationSigns (S.E.symm y) → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn (S.E.symm y))
    (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.ordinarySum T U p) ↔
      c = fun X => alternatingPairing e B ho X (Q.p₀ (specialEquiv φ y)).toAdd := by
  unfold alternatingPairing
  rw [← supportPairingAt_iff hc ht hP hind h hx ha M E S Q y T U hs c]
  constructor <;> intro hall l δ b hl hb t ht' <;>
    have hsum : hb.jointSum T U = hb.ordinarySum T U p := by
      rw [hb.jointSum_eq T U hl.1 p hp,IsRotationInvariant.ordinarySum]
      exact Finset.sum_congr rfl fun v _ => congrArg (· * _)
        (hb.assignmentFactor_eq_ordinaryFactor hl.1 (Or.inl rfl) v)
  · rw [hsum]
    exact hall l hl hb t ht'
  · rw [← hsum]
    exact hall l hl hb t ht'

set_option maxHeartbeats 1600000 in
omit [NeZero m] in
include hP hind h hx ha M in
theorem alternatingPairing_ordinary_iff (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ {j : Chart d (alternating m)} (J : ComplexChart j), E.Stable J →
      ∀ p : RotationSigns (S.E.symm y) → Equiv.Perm (Index s),
        (∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn (S.E.symm y)) →
      ∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.ordinarySum T U p) ↔
      c = fun X => alternatingPairing e B ho X (Q.p₀ (specialEquiv φ y)).toAdd := by
  constructor
  · intro hall
    obtain ⟨j,J,hs⟩ := stable_alternating_chart E
    obtain ⟨p,hp⟩ := exists_matching_permutations hn (S.E.symm y)
    exact (alternatingPairing_ordinary_iff_of_chart hc ht hP hind h hx ha M E S Q y T U
      hs p hp c).mp (hall J hs p hp)
  · intro he j J hs p hp
    exact (alternatingPairing_ordinary_iff_of_chart hc ht hP hind h hx ha M E S Q y T U
      hs p hp c).mpr he

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
