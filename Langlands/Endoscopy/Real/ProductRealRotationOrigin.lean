import Langlands.Endoscopy.Real.ProductRealRotationRebase

/-! # The occurrence pairing with an independently chosen reference chart -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction
variable {s : Shape} {m : ℕ} {z z' : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
  {d : ℝˣ} {e : Chart d z} {j : Chart d z'} {δ : EvenOrthogonal.full m d} {b : Points m}

universe u v w r p
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

section
variable {ι : Type p} [Fintype ι] (B : OrthogonalBlocks φ.toFull ι)
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))

/-- Sort the support in the model chart, then take the relative signs from `z'`. -/
def supportPairingAt (hz : positivePlanes z' = positivePlanes z)
    (ho : Nonempty (OrderedPresentation hn φ)) (X : F.OrientedClasses.{u,v,w} μ φ) : AddChar Ω ℂ :=
  (Classical.choice ho).label B (RotationSigns.changeBase hz (supportSigns hn z X))

theorem supportPairingAt_one (hz : positivePlanes z' = positivePlanes z)
    (ho : Nonempty (OrderedPresentation hn φ)) (X : F.OrientedClasses.{u,v,w} μ φ) :
    supportPairingAt B hz ho X = 1 ↔ (supportSigns hn z X).val = z' := by
  let T := Classical.choice ho
  have he : T.label B (⟨z',rfl⟩ : RotationSigns z') = 1 := by
    apply AddChar.ext
    intro x
    obtain ⟨u,hu⟩ := (planeProjection_surjective B T.data.E) (Multiplicative.ofAdd x)
    have hx : (componentMap B (specialEquiv φ (T.data.E u))).toAdd = x := congrArg Multiplicative.toAdd hu
    rw [← hx,OrderedPresentation.label,componentLabel_apply,rotationLabel_apply]
    change (signLabel m (z' / z') u : ℂ) = 1
    rw [div_self',map_one]
    rfl
  rw [← he,supportPairingAt,OrderedPresentation.label,OrderedPresentation.label,
    (componentLabel_injective T.isLift B T.data.E T.data.signs).eq_iff,← Subtype.val_inj]
  rfl

end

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
  {J : ComplexChart j} (hJ : E.Stable J)

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
local notation "ho" => OrderedPresentation.nonempty h hx ha hn

include hP hind M E in
theorem supportPairingAt_unique (B' : OrthogonalBlocks φ.toFull (Fin n))
    (hz : positivePlanes z' = positivePlanes z) :
    ∃! X : F.OrientedClasses.{u,v,w} μ φ, supportPairingAt B' hz ho X = 1 := by
  obtain ⟨hi,hs⟩ := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  obtain ⟨X,hX⟩ := hs ⟨z',hz⟩
  simp_rw [supportPairingAt_one]
  exact ⟨X,congrArg Subtype.val hX,fun Y hY => hi ((Subtype.ext hY).trans hX.symm)⟩

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsHaarMeasure] in
include h hx ha in
theorem supportPairingAt_apply (hz : positivePlanes z' = positivePlanes z)
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    supportPairingAt B hz ho X (Q.p₀ (specialEquiv φ y)).toAdd = (signLabel m (z / z') (S.E.symm y) : ℂ) *
      supportPairing B hn z ho X (Q.p₀ (specialEquiv φ y)).toAdd := by
  rw [supportPairingAt,supportPairing,packetProjection_eq Q,
    OrderedPresentation.label_eq h hx ha _ S, OrderedPresentation.label_eq h hx ha _ S,
    S.label_apply,S.label_apply,rotationLabel_changeBase,Units.val_mul]

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsHaarMeasure] in
private theorem weightedCharacter_mul (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) (a : ℂ)
    (t : R.zeroGroup) : weightedCharacter (fun X => a * c X) t = a * weightedCharacter c t := by
  simp only [weightedCharacter,mul_finsum,mul_assoc]

include hP hind h hx ha M hJ in
theorem supportPairingAt_jointSum (hl : StrongRotation (coords l))
    (hb : IsRotationInvariant hn J l δ b) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter (fun X : F.OrientedClasses.{u,v,w} μ φ =>
      supportPairingAt B (chart_signature e j) ho X (Q.p₀ (specialEquiv φ y)).toAdd) t.val = q * hb.jointSum T U := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn J hl hb.geometric
  have hr' := (RotationMark.rebase_iff hJ).mpr hr
  have hb' : IsRotationInvariant hn E l δ (ellipticSigns m (r / z)) :=
    (hr'.invariant_iff hl).mpr ⟨1,by simp⟩
  simp_rw [supportPairingAt_apply h hx ha S Q y]
  rw [weightedCharacter_mul,supportPairing_jointSum hc ht hP hind h hx ha M E S Q y T U hl hb' ht',
    hb'.jointSum_rebase hJ hl T U hb,mul_left_comm]

set_option maxHeartbeats 1600000 in
include hP hind h hx ha M hJ in
theorem supportPairingAt_iff (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn J l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.jointSum T U) ↔
      c = fun X => supportPairingAt B (chart_signature e j) ho X (Q.p₀ (specialEquiv φ y)).toAdd := by
  constructor
  · intro hall
    apply (weightedCharacter_strong_iff hc ht hP hind h hx _ _).mp
    intro t hl
    let δ := (F.realRotation hc ht hn e t).val
    have hr : RotationMark hn E (F.toTorus hc ht t) δ z :=
      ⟨e,E,⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩,rfl⟩
    have hb : IsRotationInvariant hn E (F.toTorus hc ht t) δ 1 :=
      (hr.invariant_iff hl).mpr ⟨1,by simp⟩
    have ht' : t ∈ F.rotationLifts hc ht hn e δ := ⟨1,(one_mul _).trans (mul_one _).symm⟩
    exact (hall _ hl (hb.rebase hJ hl) t ht').trans
      (supportPairingAt_jointSum hc ht hP hind h hx ha M E S Q y T U hJ hl (hb.rebase hJ hl) ht').symm
  · rintro rfl l δ b hl hb t ht'
    exact supportPairingAt_jointSum hc ht hP hind h hx ha M E S Q y T U hJ hl hb ht'

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
