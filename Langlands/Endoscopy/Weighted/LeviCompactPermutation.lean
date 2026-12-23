import Langlands.Endoscopy.Weighted.LeviWeightedComparison
import Langlands.Endoscopy.Weighted.ShiftedCompactCharacter
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement

/-! # Compact conjugation of refined transfer coefficients on a covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

open LocalGalois LocalGalois.Separable

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

namespace PinnedLieTarget

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)
  {N : DiagramPinned F (SeparableClosure F)} [IsAffine N.group.X.left]
  (V : LiePinnedCover M N) {O : LocalField.TopologicalData F D.L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

/-- The compact character for the covering Levi with its given ambient group. -/
def multiplier : N.integralPoints H₀ →* ℂˣ :=
  D.m.leviCoverTorusCharacter D.c D.q D.h D.J D.Z V.levi I

variable [IsAffine M.group.X.left] (B : V.Face)

include B in
/-- Compact conjugation acts on rational orbits through the ambient differential. -/
theorem permutes {J : Type*} (p : J → Space M.group)
    (hp : LieOrbitRepresentatives (rationalPoints M.group)
      (rationalStableOrbit (extend (SeparableClosure F) M.group X)) p)
    (g : N.integralPoints H₀) :
    ∃ e : Equiv.Perm J, ∀ c,
      g.val • V.differential (p c) ∈ MulAction.orbit V.rationalImage (V.differential (p (e c))) ∧
      D.orbit.rationalFactor (p (e c)) = (D.multiplier V I g : ℂ) * D.orbit.rationalFactor (p c) := by
  let A := D.m.leviPinnedChart D.c D.q D.h D.J D.Z
  let R := I.coverRoots V.levi D.Z.pin_weights
  have hc := center_isotropy M.pin.isConnectedReductive (extend (SeparableClosure F) M.group X)
  obtain ⟨t, ht⟩ := A.projectRoots_lift R _
    (coordinates_fixed O H₀ I.torus R.action I.basis I.closed I.equivariant (I.fromPinned g))
  have he : D.multiplier V I g = D.orbit.adjointCharacter hc t :=
    character_eq A R O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g) t ht
  have hP := extend_representatives hp
  refine ⟨classPermutation hc t hP, fun c => ⟨?_, ?_⟩⟩
  · rw [← D.m.differential_leviTorusConjugation D.c D.q D.h D.J D.Z V B I,
      V.differential_mem_orbit_iff, ← extend_mem_orbit_iff (SeparableClosure F)]
    have h := classIndex_spec hc t hP c
    rw [← extend_conjugation M.pin.isConnectedReductive A R O H₀ I.torus I.basis I.closed
      I.equivariant (I.fromPinned g) t.val ht] at h
    exact h
  · rw [he]
    exact D.orbit.factor_permutation hc t hP c

end PinnedLieTarget

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)

variable (N : W.Measures X₀ m)

/-- The group coefficient at the class indexed by `c`, including the
    refining transporter in the same fiber as the Lie integral. -/
def coefficient (y : Fin n) (c : X₀.I) : ℂ :=
  let u := (B₀.index y).symm c
  (R.descent N).factor ⟨y,u.1⟩ * (B₀.ω ((B₀.R y).transporter u.1 u.2) : ℂ)

theorem coefficient_eq (y : Fin n) (c : X₀.I) :
    R.coefficient N y c = (R.aligned.κ y : ℂ) * R.factor c := by
  obtain ⟨⟨x,a⟩, rfl⟩ := (B₀.index y).surjective c
  unfold coefficient
  rw [Equiv.symm_apply_apply]
  exact R.expansion N y x a ⟨_, self_mem_leviSpaces A.rootSet A.leviSpace⟩

theorem normalized (y : Fin n) (h : R.Normalization y) (hF : (R.matched y).E.FrobeniusTest)
    (x : J y) (a : (B₀.R y).orbit x) (t : A.faceIndices) :
    (R.descent N).factor ⟨y,x⟩ * (B₀.ω ((B₀.R y).transporter x a) : ℂ) =
      Δ.orbit.rationalFactor (R.read N t
        (((N.family (fun _ => R.factor)).W t).D.point (B₀.index y ⟨x,a⟩))) := by
  rw [R.compare, R.scalar_one y h hF, Units.val_one, one_mul]

namespace ShiftedMatch

variable {R} {y : Fin n} (B₂ : R.ShiftedMatch y)

include B₂ in
/-- The shifted presentation supplies the lift from the entire stable orbit.
    The matched transporter proves membership for each refined point. -/
theorem representatives :
    LieOrbitRepresentatives (rationalPoints M₀.group)
      (rationalStableOrbit (extend (SeparableClosure F) M₀.group Y₀)) R.point := by
  have hp := (B₀.R y).representatives ((R.group y).trans (rationalPoints.mapEquiv R.iso))
    ((B₀.incl y).trans R.vector) (by
      intro g v
      change Lie.targetMapLieHom R.iso.hom F (B₀.incl y ((B₀.R y).π g • v)) =
        rationalPoints.map R.iso.hom (R.group y g) • Lie.targetMapLieHom R.iso.hom F (B₀.incl y v)
      rw [R.action, LeviDescentActual.smul_targetMapLieHom])
    (B₀.index y) R.point (fun c => congrArg R.vector (B₀.point y c))
  refine ⟨?_, ?_, hp.separates⟩
  · intro c
    obtain ⟨r, rfl⟩ := (B₀.index y).surjective c
    obtain ⟨t, ht⟩ := (R.matched y).transporter r
    refine ⟨(R.transport y).group t.val, ?_⟩
    unfold PinnedAlignment.point
    rw [B₀.point]
    refine ((R.transport y).point_smul t.val).symm.trans ?_
    rw [← ht]
    exact (R.compatible y _).symm
  · intro Y hY
    obtain ⟨z, hz, rfl⟩ := B₂.presentation.lift B₂.shift Y hY
    exact hp.covers _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

include B₂ in
theorem target : Y₀ ∈ stableToralClass M₀.pin Δ.m.coverPoint :=
  B₂.point ▸ B₂.shift.origin

include B₂ in
theorem nonzero (c : X₀.I) : R.factor c ≠ 0 := by
  apply (Δ.m.rationalFactor_ne_zero_of_levi Δ.c Δ.q Δ.h Δ.J Δ.Z B₂.target (R.point c)).mpr
  rw [M₀.stableToralClass_eq _ B₂.target]
  exact B₂.representatives.mem c

include B₂ in
theorem unique (y' : Fin n) (c : X₀.I) (z : ℂ)
    (h : R.coefficient N y' c = z * R.factor c) : z = (R.aligned.κ y' : ℂ) :=
  mul_right_cancel₀ (B₂.nonzero c) (h.symm.trans (R.coefficient_eq N y' c))

include B₂ in
theorem normalized_iff (y' : Fin n) (c : X₀.I) :
    R.aligned.κ y' = 1 ↔ R.coefficient N y' c = R.factor c := by
  constructor
  · intro h
    rw [R.coefficient_eq, h, Units.val_one, one_mul]
  · intro h
    exact Units.ext (B₂.unique N y' c 1 (h.trans (one_mul _).symm)).symm

variable {N₀ : DiagramPinned F (SeparableClosure F)} [IsAffine N₀.group.X.left]
  (V : LiePinnedCover M₀ N₀) {O : LocalField.TopologicalData F Δ.L}
  {H₀ : LocalFieldIntegralModel F N₀.group} (I : LiePinnedIntegral O N₀ H₀)

theorem nontrivial (hf : HasDiagramFirstRoots Δ.C (Δ.R.point Δ.m.ε) Δ.q.s)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar B₂.shift.h.pin σ).val ≠ 1) :
    Δ.multiplier V I ≠ 1 := by
  apply Δ.m.leviCoverTorusCharacter_ne_one Δ.c Δ.q Δ.h Δ.J Δ.Z V.levi I hf
  rw [Δ.J.barredInertia_ne_one_iff]
  obtain ⟨τ, hτ, ht⟩ := hr
  refine ⟨⟨τ.restrictNormal Δ.L, (LiePinnedModel.embedded_inertia O _).mpr ⟨τ, hτ, rfl⟩⟩, ?_⟩
  change Δ.J.b (τ.restrictNormal Δ.L) ≠ 1
  rw [B₂.barred, ← map_one B₂.identify]
  exact fun he => ht (B₂.identify.injective he)

variable [IsAffine M₀.group.X.left] (face : V.Face)

include B₂ face in
/-- A single permutation transforms the coefficients for all twists. -/
theorem permutes (g : N₀.integralPoints H₀) :
    ∃ e : Equiv.Perm X₀.I, ∀ c,
      g.val • V.differential (R.point c) ∈
        orbit V.rationalImage (V.differential (R.point (e c))) ∧
      R.factor (e c) = (Δ.multiplier V I g : ℂ) * R.factor c ∧
      ∀ y', R.coefficient N y' (e c) = (Δ.multiplier V I g : ℂ) * R.coefficient N y' c := by
  obtain ⟨e, he⟩ := Δ.permutes V I face R.point B₂.representatives g
  refine ⟨e, fun c => ⟨(he c).1, (he c).2, fun y' => ?_⟩⟩
  have hf : R.factor (e c) = (Δ.multiplier V I g : ℂ) * R.factor c := (he c).2
  rw [R.coefficient_eq, R.coefficient_eq, hf, mul_left_comm]

end ShiftedMatch
end PinnedAlignment
end Langlands.Endoscopy.Weighted.CoveringLevi
