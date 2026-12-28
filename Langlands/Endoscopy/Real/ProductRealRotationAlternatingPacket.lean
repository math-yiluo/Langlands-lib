import Langlands.Endoscopy.Real.ProductRealRotationConeExistence

/-! # The paired family at the alternating origin and its determinant comparison -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating alternating_signature)
attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {d : ℝˣ} {e : Chart d z} {ρ : ℂ}

universe u v w r p
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
open Packet
variable {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))

/-- The oriented discrete series representatives paired using their support, with
alternating signs as the origin. The support bijection supplies finiteness. -/
def alternatingPacket (e : Chart d z) (hp : Nonempty (OrderedPresentation hn φ))
    (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X)) :
    PairedPacket (HilbertRepresentation.{v,w} G) Ω where
  Occ := F.OrientedClasses.{u,v,w} μ φ
  fintypeOcc := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  label X := X.out.val
  pairing X := alternatingPairing e B hp X

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure]
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a)) (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
local notation "ho" => OrderedPresentation.nonempty h hx ha hn
local notation "hs" => supportSigns_bijective (μ := μ) hc ht hP hind h hx ha M E
local notation "W" => alternatingPacket B e ho hs
local notation "V" => Equiv.trans (spectralSigns (μ := μ) hc ht hP hind h hx ha M E)
    (RotationSigns.changeBase (alternating_signature e))

include h hx ha in
theorem alternatingPairing_label (X : F.OrientedClasses.{u,v,w} μ φ) :
    alternatingPairing e B ho X = S.label B (V X) := by
  rw [alternatingPairing,supportPairingAt,OrderedPresentation.label_eq h hx ha _ S,
    Equiv.trans_apply,spectralSigns_eq_supportSigns]

theorem alternatingPacket_eq : alternatingPacket.{u,v,w} B e ho hs = rotationPacket S B V := by
  unfold alternatingPacket rotationPacket
  congr 1
  · exact Subsingleton.elim _ _
  · exact funext (alternatingPairing_label B hc ht hP hind h hx ha M E S)

theorem alternatingPacket_series (X : F.OrientedClasses.{u,v,w} μ φ) :
    R.IsDiscreteSeriesModuloSplit μ 1 ((W).label X) := X.out.property.series

theorem alternatingPacket_character (X : F.OrientedClasses.{u,v,w} μ φ) :
    IsRegularCharacterFunction ((W).label X) 1 μ (classCharacter X) := by
  have hX := classCharacter_spec X.out
  rw [Quotient.out_eq] at hX
  exact hX

theorem alternatingPacket_equivalent (X Y : F.OrientedClasses.{u,v,w} μ φ) :
    ((W).label X).IsEquivalent ((W).label Y) ↔ X = Y := by
  change (F.orientedSetoid μ φ).r X.out Y.out ↔ _
  rw [← Quotient.eq, Quotient.out_eq, Quotient.out_eq]

theorem alternatingPacket_multiplicityFree : (alternatingPacket.{u,v,w} B e ho hs).MultiplicityFree := by
  intro X Y he
  apply (alternatingPacket_equivalent B hc ht hP hind h hx ha M E X Y).mp
  rw [he]
  exact ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩

theorem alternatingPacket_injective : Function.Injective (alternatingPacket.{u,v,w} B e ho hs).pairing := by
  intro X Y he
  let L := Classical.choice ho
  apply (supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E).1
  apply (RotationSigns.changeBase (alternating_signature e)).injective
  exact componentLabel_injective L.isLift B L.data.E L.data.signs he

theorem alternatingPacket_unique : ∃! X : F.OrientedClasses.{u,v,w} μ φ, (W).pairing X = 1 :=
  supportPairingAt_unique hc ht hP hind h hx ha M E B (alternating_signature e)

theorem alternatingPacket_one_iff [NeZero m] (hr : ρ ^ 2 = d.val)
    (hreal : star ρ = if Even m then -ρ else ρ) (h0 : C.weight (chamberOrder hn none) = 0)
    (X : F.OrientedClasses.{u,v,w} μ φ) : (W).pairing X = 1 ↔ InRotationCone hn ρ E X :=
  alternatingPairing_one_iff hc ht hP hind h hx ha M E hr hreal h0 B X

variable {j : Chart d (alternating m)} {J : ComplexChart j} (hJ : E.Stable J)
  {l : Torus s} {δ : EvenOrthogonal.full m d} {b : Points m}

set_option maxHeartbeats 1200000 in
include hJ in
theorem alternatingPacket_quotientSum (hl : StrongRotation (coords l))
    (hb : IsRotationInvariant hn J l δ b) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) (i : Ω) :
    weightedCharacter (fun X : F.OrientedClasses.{u,v,w} μ φ => (W).pairing X i) t.val =
      q * hb.quotientSum S B i := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn J hl hb.geometric
  have hr' := (RotationMark.rebase_iff hJ).mpr hr
  have he (X : F.OrientedClasses.{u,v,w} μ φ) : (W).pairing X = S.label B (V X) :=
    alternatingPairing_label B hc ht hP hind h hx ha M E S X
  simp_rw [he]
  rw [hb.quotientSum_marked S B hl ⟨r,hr.signature⟩ hr i,← mul_div_assoc]
  exact weightedCharacter_of_rotationLift hc ht hP hind h hx ha M E
    (fun y => S.label B (RotationSigns.changeBase (alternating_signature e) y) i)
    hl.1 ⟨r,hr'.signature⟩ hr' ht'

set_option maxHeartbeats 1600000 in
include hJ in
theorem alternatingPacket_iff (c : F.OrientedClasses.{u,v,w} μ φ → Ω → ℂ) :
    (∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        ∀ i : Ω, weightedCharacter (fun X => c X i) t.val = q * hb.quotientSum S B i) ↔
    c = fun X i => (W).pairing X i := by
  constructor
  · intro hall
    have hcol (i : Ω) : (fun X => c X i) = fun X => (W).pairing X i := by
      apply (weightedCharacter_strong_iff hc ht hP hind h hx _ _).mp
      intro t hl
      let δ := (F.realRotation hc ht hn e t).val
      have hr : RotationMark hn E (F.toTorus hc ht t) δ z :=
        ⟨e,E,⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩,rfl⟩
      have hb : IsRotationInvariant hn E (F.toTorus hc ht t) δ 1 :=
        (hr.invariant_iff hl).mpr ⟨1,by simp⟩
      have ht' : t ∈ F.rotationLifts hc ht hn e δ := ⟨1,(one_mul _).trans (mul_one _).symm⟩
      have hb' := hb.rebase hJ hl
      exact (hall _ hl hb' t ht' i).trans
        (alternatingPacket_quotientSum B hc ht hP hind h hx ha M E S hJ hl hb' ht' i).symm
    exact funext fun X => funext fun i => congrFun (hcol i) X
  · rintro rfl l δ b hl hb t ht' i
    exact alternatingPacket_quotientSum B hc ht hP hind h hx ha M E S hJ hl hb ht' i

set_option maxHeartbeats 1600000 in
include hJ in
theorem alternatingPacket_inversion (hl : StrongRotation (coords l))
    (hb : IsRotationInvariant hn J l δ b) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ)
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    (∑ᶠ i : Ω, (W).pairing X i * (q * hb.quotientSum S B i)) / (2 : ℂ) ^ m = classCharacter X t.val := by
  have he (Y : F.OrientedClasses.{u,v,w} μ φ) : (W).pairing Y = S.label B (V Y) :=
    alternatingPairing_label B hc ht hP hind h hx ha M E S Y
  simp_rw [← alternatingPacket_quotientSum.{u,v,w,r} (μ := μ) B hc ht hP hind h hx ha M E S hJ hl hb ht',he]
  exact componentCharacter_inversion S B V X t.val

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
