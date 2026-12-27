import Langlands.Endoscopy.Real.ProductRealRotationRestrictedTrace
import Langlands.Endoscopy.Real.ProductRealRotationSupport

/-! # Joint class sums and the relative pairing on the occurrence quotient -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
  {d : ℝˣ} {e : Chart d z} {E : ComplexChart e} {δ : EvenOrthogonal.full m d} {b : Points m}

namespace SignBlock

universe u v w r

/-- A model over the Weil group and the two class sums of the projected parameter. -/
structure TraceModel {ι : Type} [LinearOrder ι] [Fintype ι] [DecidableEq ι]
    (C : Chamber s k) (a : Move s) (p : ι → Index s) where
  G : Type
  [group : Group G]
  model : BlockModel ι G
  trace : (ι → Circle) → Bool → ℂ
  realizes : IsRestrictedTrace.{u,v,w,r} C a p model trace

attribute [instance] TraceModel.group

theorem TraceModel.nonempty_iff {ι : Type} [LinearOrder ι] [Fintype ι] [DecidableEq ι]
    (C : Chamber s k) (a : Move s) (p : ι → Index s) :
    Nonempty (TraceModel.{u,v,w,r} C a p) ↔ ∃ L, IsClassTrace.{u,v,w,r} (C.weight ∘ p) L := by
  rw [← exists_restrictedTrace_iff C a p]
  constructor
  · rintro ⟨T⟩
    exact ⟨T.G,T.group,T.model,T.trace,T.realizes⟩
  · rintro ⟨H,hH,M,T,hT⟩
    exact ⟨{ G := H, group := hH, model := M, trace := T, realizes := hT }⟩

end SignBlock

variable {u : PairSigns m}
  (L : TraceModel C a (Subtype.val : Pos (chamberSigns hn u) → Index s))
  (J : TraceModel C a (Subtype.val : Neg (chamberSigns hn u) → Index s))

theorem Chamber.blockValue_eq_jointTrace (p : Equiv.Perm (Index s)) (hl : denominator (coords l) ≠ 0) :
    C.blockValue hn a u p (coords l) = jointTrace (chamberSigns hn u) L.trace J.trace (l ∘ p) := by
  obtain ⟨h₁,h₂,_⟩ := block_denominators_ne (show s.NO % 2 = 0 by omega) p (chamberSigns hn u) hl
  exact (jointTrace_eq_ratioSum L.realizes J.realizes (l ∘ p) h₁ h₂).symm

namespace IsRotationInvariant

variable (hb : IsRotationInvariant hn E l δ b)

/-- Sum the two simultaneous orientations over assignments of the sign planes. -/
def jointSum : ℂ :=
  ∑ v : RotationSigns u, hb.assignmentFactor u v.val *
    jointTrace (chamberSigns hn u) L.trace J.trace (l ∘ (exists_matching_permutations hn u).choose v)

theorem jointSum_eq (hl : denominator (coords l) ≠ 0)
    (p : RotationSigns u → Equiv.Perm (Index s)) (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u) :
    hb.jointSum L J = ∑ v : RotationSigns u, hb.assignmentFactor u v.val *
      jointTrace (chamberSigns hn u) L.trace J.trace (l ∘ p v) := by
  refine Finset.sum_congr rfl fun v _ => congrArg (hb.assignmentFactor u v.val * ·) ?_
  rw [← Chamber.blockValue_eq_jointTrace L J _ hl,← Chamber.blockValue_eq_jointTrace L J _ hl]
  exact C.blockValue_eq hn a u v.val _ _ ((exists_matching_permutations hn u).choose_spec v) (hp v) hl

theorem jointSum_eq_determinantSum (hl : denominator (coords l) ≠ 0) :
    hb.jointSum L J = hb.determinantSum C a u := by
  exact Finset.sum_congr rfl fun v _ => congrArg (_ * ·)
    (Chamber.blockValue_eq_jointTrace L J ((exists_matching_permutations hn u).choose v) hl).symm

variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
  {n : ℕ} {B : OrthogonalBlocks φ.toFull (Fin n)} (Q : RealPacketProjection B)
  (y : φ.dualCentralizer)
  (T : TraceModel C a (Subtype.val : Pos (chamberSigns hn (S.E.symm y)) → Index s))
  (U : TraceModel C a (Subtype.val : Neg (chamberSigns hn (S.E.symm y)) → Index s))

theorem jointSum_eq_quotientSum (hl : StrongRotation (coords l)) :
    hb.jointSum T U = hb.quotientSum S B (Q.p₀ (specialEquiv φ y)).toAdd := by
  rw [packetProjection_eq Q,hb.quotientSum_apply S B hl y,hb.jointSum_eq_determinantSum T U hl.1]

end IsRotationInvariant

namespace Frame

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ha : OrientedSpectrum φ (C.exponent a))
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
  {n : ℕ} {B : OrthogonalBlocks φ.toFull (Fin n)} (Q : RealPacketProjection B)
  (y : φ.dualCentralizer)
  (T : TraceModel C a (Subtype.val : Pos (chamberSigns hn (S.E.symm y)) → Index s))
  (U : TraceModel C a (Subtype.val : Neg (chamberSigns hn (S.E.symm y)) → Index s))

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
local notation "ho" => OrderedPresentation.nonempty h hx ha hn

include hP hind h hx ha M in
theorem supportPairing_jointSum (hl : StrongRotation (coords l))
    (hb : IsRotationInvariant hn E l δ b) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter (fun X : F.OrientedClasses.{u,v,w} μ φ =>
      supportPairing B hn z ho X (Q.p₀ (specialEquiv φ y)).toAdd) t.val =
      q * hb.jointSum T U := by
  rw [hb.jointSum_eq_quotientSum S Q y T U hl]
  have hrow (X : F.OrientedClasses.{u,v,w} μ φ) :=
    rotationPairing_eq_supportPairing hc ht hP hind B h hx ha M E S ho X
  simp_rw [← hrow]
  exact componentCharacter_quotientSum hc ht hP hind h hx ha M E S B hl hb ht' (Q.p₀ (specialEquiv φ y)).toAdd

set_option maxHeartbeats 1600000 in
include hP hind h hx ha M in
/-- Use the same two blocks for the Weil factorization and for the identities
characterizing the column at a centralizer element. -/
theorem jointComparison (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ w, SemidirectProduct.inl S.g * φ.val w = blockEmbedding hn hf T.model U.model
      (blockParameter T.model U.model (ofWeights (C.exponent (unpermuted a))).corrected w) *
        SemidirectProduct.inl S.g) ∧
    (∀ x, SemidirectProduct.inl (S.g * y.val * S.g⁻¹) * blockEmbedding hn hf T.model U.model x =
      blockEmbedding hn hf T.model U.model x * SemidirectProduct.inl (S.g * y.val * S.g⁻¹)) ∧
    ((∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn E l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.jointSum T U) ↔
      c = fun X => supportPairing B hn z ho X (Q.p₀ (specialEquiv φ y)).toAdd) := by
  have hpair := S.factorization y T.model U.model
  refine ⟨hpair.1,hpair.2,?_,?_⟩
  · intro hall
    apply (weightedCharacter_strong_iff hc ht hP hind h hx _ _).mp
    intro t hl
    let δ := (F.realRotation hc ht hn e t).val
    have hr : RotationMark hn E (F.toTorus hc ht t) δ z :=
      ⟨e,E,⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩,rfl⟩
    have hb : IsRotationInvariant hn E (F.toTorus hc ht t) δ 1 :=
      (hr.invariant_iff hl).mpr ⟨1,by simp⟩
    have ht' : t ∈ F.rotationLifts hc ht hn e δ := ⟨1,(one_mul _).trans (mul_one _).symm⟩
    exact (hall _ hl hb t ht').trans
      (supportPairing_jointSum hc ht hP hind h hx ha M E S Q y T U hl hb ht').symm
  · rintro rfl l δ b hl hb t ht'
    exact supportPairing_jointSum hc ht hP hind h hx ha M E S Q y T U hl hb ht'

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
