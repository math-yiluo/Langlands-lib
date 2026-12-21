import Langlands.Endoscopy.Weighted.PinnedCoverTransfer

/-! # The integral torus on the common covering Levi representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace PinnedLieTarget

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M N : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : PinnedLieTarget M X T₀) [IsAffine N.group.X.left]
  (V : LiePinnedCover M N) {O : LocalField.TopologicalData F D.L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

/-- The character on the integral points of the ambient pinned torus. -/
def multiplier : N.integralPoints H₀ →* ℂˣ :=
  D.m.coverTorusCharacter D.c D.q D.h D.J D.Z V.levi I

theorem nontrivial (hf : HasDiagramFirstRoots D.C (D.R.point D.m.ε) D.q.s)
    (hr : D.J.barredInertia O ≠ 1) : D.multiplier V I ≠ 1 :=
  D.m.coverTorusCharacter_ne_one D.c D.q D.h D.J D.Z V.levi I hf hr

variable [IsAffine M.group.X.left] (B : V.Face)

include B in
/-- A single permutation works for every integral in which these
    representatives occur. The orbit condition is in the ambient Lie algebra. -/
theorem permutes {J : Type*} (p : J → Space M.group)
    (hp : LieOrbitRepresentatives (rationalPoints M.group)
      (rationalStableOrbit (extend (SeparableClosure F) M.group X)) p)
    (g : N.integralPoints H₀) :
    ∃ e : Equiv.Perm J, ∀ c,
      g.val • V.differential (p c) ∈ MulAction.orbit V.rationalImage (V.differential (p (e c))) ∧
      D.orbit.rationalFactor (p (e c)) = (D.multiplier V I g : ℂ) * D.orbit.rationalFactor (p c) := by
  let A := D.m.pinnedChart D.c D.q D.h D.J D.Z
  let R := I.coverRoots V.levi D.Z.pin_weights
  have hc := center_isotropy M.pin.isConnectedReductive (extend (SeparableClosure F) M.group X)
  obtain ⟨t, ht⟩ := A.projectRoots_lift R _
    (coordinates_fixed O H₀ I.torus R.action I.basis I.closed I.equivariant (I.fromPinned g))
  have he : D.multiplier V I g = D.orbit.adjointCharacter hc t :=
    character_eq A R O H₀ I.torus I.basis I.closed I.equivariant (I.fromPinned g) t ht
  have hP := extend_representatives hp
  refine ⟨classPermutation hc t hP, fun c => ⟨?_, ?_⟩⟩
  · rw [← D.m.differential_torusConjugation D.c D.q D.h D.J D.Z V B I,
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

namespace CentralizerArrangement.CoverCells.Heights.Measures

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

def point (c : X₀.I) := R.vector (X₀.point c)

/-- To exhaust the stable orbit it suffices to lift its rational vectors
    to the unrefined class of a single twist. -/
def LiftsAt (y : Fin n) : Prop :=
  ∀ Y ∈ rationalStableOrbit (extend (SeparableClosure F) M₀.group Y₀),
    ∃ z ∈ (B₀.R y).C, R.vector (B₀.incl y ((B₀.R y).pr z)) = Y

theorem representatives (y : Fin n) (h : R.LiftsAt y) :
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
    unfold point
    rw [B₀.point]
    refine ((R.transport y).point_smul t.val).symm.trans ?_
    rw [← ht]
    exact (R.compatible y _).symm
  · intro Y hY
    obtain ⟨z, hz, rfl⟩ := h Y hY
    exact hp.covers _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

variable {N₀ : DiagramPinned F (SeparableClosure F)}
  [IsAffine N₀.group.X.left] [IsAffine M₀.group.X.left]
  (V : LiePinnedCover M₀ N₀) (B₁ : V.Face) {O : LocalField.TopologicalData F Δ.L}
  {H₀ : LocalFieldIntegralModel F N₀.group} (I : LiePinnedIntegral O N₀ H₀)
  (hf : HasDiagramFirstRoots Δ.C (Δ.R.point Δ.m.ε) Δ.q.s) (hr : Δ.J.barredInertia O ≠ 1)

include B₁ hf hr in
theorem detecting_permutation (y : Fin n) (h : R.LiftsAt y) :
    ∃ (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I), Δ.multiplier V I g ≠ 1 ∧
      ∀ c, g.val • V.differential (R.point c) ∈ orbit V.rationalImage (V.differential (R.point (e c))) ∧
        R.factor (e c) = (Δ.multiplier V I g : ℂ) * R.factor c := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp (Δ.nontrivial V I hf hr)
  obtain ⟨e, he⟩ := Δ.permutes V I B₁ R.point (R.representatives y h) g
  exact ⟨g, e, hg, he⟩

variable (N : W.Measures X₀ m)

/-- The group coefficient at the class indexed by `c`, including the
    refining transporter in the same fiber as the Lie integral. -/
def coefficient (y : Fin n) (c : X₀.I) : ℂ :=
  let u := (B₀.index y).symm c
  (R.descent N).factor ⟨y,u.1⟩ * (B₀.ω ((B₀.R y).transporter u.1 u.2) : ℂ)

omit [IsAffine M₀.group.X.left] in
theorem coefficient_eq (y : Fin n) (c : X₀.I) :
    R.coefficient N y c = (R.aligned.κ y : ℂ) * R.factor c := by
  obtain ⟨⟨x,t⟩, rfl⟩ := (B₀.index y).surjective c
  unfold coefficient factor
  rw [Equiv.symm_apply_apply, B₀.point]
  exact (R.comparison N).pointwise y x t

include B₁ hf hr in
theorem coefficient_permutation (y : Fin n) (h : R.LiftsAt y) :
    ∃ (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I), Δ.multiplier V I g ≠ 1 ∧
      ∀ c, g.val • V.differential (R.point c) ∈ orbit V.rationalImage (V.differential (R.point (e c))) ∧
        ∀ y', R.coefficient N y' (e c) = (Δ.multiplier V I g : ℂ) * R.coefficient N y' c := by
  obtain ⟨g, e, hg, he⟩ := R.detecting_permutation V B₁ I hf hr y h
  refine ⟨g, e, hg, fun c => ⟨(he c).1, fun y' => ?_⟩⟩
  rw [R.coefficient_eq, R.coefficient_eq, (he c).2, mul_left_comm]

/-- Transport the quotient integrals only for pairs related by the
    ambient action modulo rational points of the covering Levi. -/
def PreservesTerms : Prop :=
  ∀ (g : N₀.integralPoints H₀) (c c' : X₀.I),
    g.val • V.differential (R.point c) ∈ orbit V.rationalImage (V.differential (R.point c')) →
    ∀ t, let W₀ := (N.family (fun _ => R.factor)).W t
         Nonempty (W₀.D.TermTransport W₀.m c c')

include B₁ I hf hr in
theorem vanishes [∀ y, Fintype (J y)] (hq : Q.Comparison)
    (hJ : (R.descent N).IntegralExpansion) (y : Fin n) (h : R.LiftsAt y)
    (ht : R.PreservesTerms V N (H₀ := H₀)) : (Q.sums q).transferred = 0 := by
  obtain ⟨g, e, hg, he⟩ := R.detecting_permutation V B₁ I hf hr y h
  let z := (Δ.multiplier V I g : ℂ)
  have hz : z ≠ 1 := fun h₁ => hg (Units.ext h₁)
  have hG := (classDescentStatement (R.descent N) hq hJ (R.expansion N)).1
  refine (LieDescentRow.sum_eq (R.descent N).scaled hG).trans (Finset.sum_eq_zero fun p _ => ?_)
  let W₀ := (R.descent N).scaled p
  let _ : Fintype X₀.I := Fintype.ofFinite _
  let J₀ : X₀.I → ℂ := fun c => W₀.D.term W₀.m c
  have hi (c : X₀.I) : J₀ (e c) = J₀ c := (ht g c (e c) (he c).1 p.2).some.term_eq
  have hs : (∑ c, R.factor c * J₀ c) = z * (∑ c, R.factor c * J₀ c) := by
    refine (Equiv.sum_comp e (fun c => R.factor c * J₀ c)).symm.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [(he c).2, hi, mul_assoc]
  change W₀.scalar * (∑ c, R.factor c * J₀ c) = 0
  have hz' := sub_ne_zero.mpr hz
  have he' : (z - 1) * (∑ c, R.factor c * J₀ c) = 0 := by rw [sub_mul, one_mul, ← hs, sub_self]
  rw [(mul_eq_zero.mp he').resolve_left hz', mul_zero]

end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
