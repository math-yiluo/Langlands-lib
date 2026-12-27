import Langlands.Endoscopy.Real.ProductRealRotationPacket

/-! # Determination of the occurrence pairing by two-block character sums -/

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

/-- The sum over assignments of the two sign blocks at a marked geometric orbit. -/
def IsRotationInvariant.assignmentSum (hb : IsRotationInvariant hn E l δ b)
    (a : Move s) (u : PairSigns m)
    (L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ)
    (J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ) : ℂ :=
  ∑ v : RotationSigns u, hb.assignmentFactor u v.val * assignedTrace hn a u L J l v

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

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc

include h hx ha in
theorem comparison_data (hn : s.NO = 2 * (m + 1)) :
    ∃ (f : EllipticLift m χ) (hf : IsEllipticLift f),
      Nonempty (Presentation hn hf φ (C.exponent (unpermuted a))) ∧
      ∃ (n : ℕ) (B : OrthogonalBlocks φ.toFull (Fin n)), Nonempty (RealPacketProjection B) := by
  obtain ⟨_,f,hf,_⟩ := show OrientedSpectrum φ (C.exponent a) from ha
  exact ⟨f,hf,exists_presentation hn hf h hx (ha.unpermuted h hx)⟩

/-- For the spectral indexing the trivial row is the unpermuted placement. -/
theorem rotationPacket_trivial_iff (X : F.OrientedClasses.{u,v,w} μ φ) :
    (rotationPacket S B (spectralSigns hc ht hP hind h hx ha M E)).pairing X = 1 ↔
      X = placementClass hc ht hP hind h hx ha ⟨unpermuted a,rfl⟩ := by
  rw [rotationPacket_pairing_one]
  let U := spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  rw [← U.injective.eq_iff]
  unfold U
  rw [spectralSigns_placementClass]
  have hv : placementSigns hn z (unpermuted a) = ⟨z,rfl⟩ :=
    Subtype.ext ((pushSigns_eq_iff hn _ _ _).mp (pushSigns_unpermuted hn a z))
  rw [hv]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- With the matching signature, the packet row agrees with the ordinary invariant. -/
theorem rotationPacket_geometric (X : F.OrientedClasses.{u,v,w} μ φ) (y : φ.dualCentralizer)
    (hl : StrongRotation (coords l)) (hb : IsRotationInvariant hn E l δ b)
    (hr : RotationMark hn E l δ (spectralSigns hc ht hP hind h hx ha M E X).val) :
    (rotationPacket S B (spectralSigns hc ht hP hind h hx ha M E)).pairing X
        (Q.p₀ (specialEquiv φ y)).toAdd = (Ordinary.pairing m hb.ordinaryClass (S.E.symm y) : ℂ) := by
  rw [packetProjection_eq Q, rotationPacket_pairing_apply, hb.pairing_eq hl hr]

variable (y : φ.dualCentralizer)
  {L : (Pos (chamberSigns hn (S.E.symm y)) → Circle) → ℂ → ℂ}
  {J : (Neg (chamberSigns hn (S.E.symm y)) → Circle) → ℂ → ℂ}
  (hL : IsClassTrace (fun i : Pos (chamberSigns hn (S.E.symm y)) => C.weight i) L)
  (hJ : IsClassTrace (fun i : Neg (chamberSigns hn (S.E.symm y)) => C.weight i) J)

include hL hJ in
theorem componentCharacter_transfer (hl : StrongRotation (coords l))
    (hb : IsRotationInvariant hn E l δ b) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    componentCharacter S B (spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E)
        (Q.p₀ (specialEquiv φ y)).toAdd t.val = q * hb.assignmentSum a (S.E.symm y) L J := by
  rw [packetProjection_eq Q, componentCharacter_apply]
  exact weightedCharacter_transfer hc ht hP hind h hx ha M (S.E.symm y) hL hJ hl hb ht'

include hL hJ in
/-- The assignment formula for all strong rotations determines every coefficient at `y`. -/
theorem comparison_iff (c : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ (l : Torus s) {δ : EvenOrthogonal.full m d} {b : Points m}, StrongRotation (coords l) →
      ∀ (hb : IsRotationInvariant hn E l δ b) (t : H), t ∈ F.rotationLifts hc ht hn e δ →
        weightedCharacter c t.val = q * hb.assignmentSum a (S.E.symm y) L J) ↔
    c = fun X => (rotationPacket S B (spectralSigns hc ht hP hind h hx ha M E)).pairing X
      (Q.p₀ (specialEquiv φ y)).toAdd := by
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
    exact (hall _ hl hb t ht').trans
      (componentCharacter_transfer hc ht hP hind h hx ha M E S Q y hL hJ hl hb ht').symm
  · rintro rfl l δ b hl hb t ht'
    exact componentCharacter_transfer hc ht hP hind h hx ha M E S Q y hL hJ hl hb ht'

set_option maxHeartbeats 800000 in
include hL hJ in
/-- Factor the parameter and evaluate the projected character at the same centralizer element. -/
theorem componentComparison {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (P₁ : BlockModel (Pos (chamberSigns hn (S.E.symm y))) G₁)
    (P₂ : BlockModel (Neg (chamberSigns hn (S.E.symm y))) G₂)
    (hl : StrongRotation (coords l)) (hb : IsRotationInvariant hn E l δ b)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    (∀ w, SemidirectProduct.inl S.g * φ.val w = blockEmbedding hn hf P₁ P₂
      (blockParameter P₁ P₂ (ofWeights (C.exponent (unpermuted a))).corrected w) *
        SemidirectProduct.inl S.g) ∧
    (∀ x, SemidirectProduct.inl (S.g * y.val * S.g⁻¹) * blockEmbedding hn hf P₁ P₂ x =
      blockEmbedding hn hf P₁ P₂ x * SemidirectProduct.inl (S.g * y.val * S.g⁻¹)) ∧
    componentCharacter S B (spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E)
      (Q.p₀ (specialEquiv φ y)).toAdd t.val = q * hb.assignmentSum a (S.E.symm y) L J := by
  have hh := S.factorization y P₁ P₂
  exact ⟨hh.1,hh.2,componentCharacter_transfer hc ht hP hind h hx ha M E S Q y hL hJ hl hb ht'⟩

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
