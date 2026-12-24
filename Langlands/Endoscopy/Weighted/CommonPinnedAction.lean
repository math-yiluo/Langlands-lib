import Langlands.Endoscopy.Weighted.CommonRefinement
import Langlands.Endoscopy.Weighted.DiagramPlacedInertia

/-! # The pinned Lie factor on the common refined representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open StableOrbit LieTorusTwist LocalDuality DiagramParameter
open Langlands.Ngo ClassFieldTheory.Local LocalGalois LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
universe u

namespace Refined

variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {D₁ K₁ B₁ : BasedDatum.{0,0,0}} {Γ₁ : Type} [Group Γ₁]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S₁ : EllipticRootBase D₁ K₁ B₁ Γ₁ V} {Y₁ : EllipticRootFamily S₁}
  {L₁ : S₁.Bar} {q : S₁.Lift}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The ambient comparison of the full cover is a bijection on roots as
    soon as the placed cover and the base have the same number of roots. -/
theorem full (P₁ : I.Placed Y₁ L₁ q) (idx : B₁.I ≃ K₁.I) : Function.Surjective I.ambient := by
  let e := (P₁.cover.indexEquiv.symm.trans idx).trans P₁.base.indexEquiv
  have H : Function.Surjective (I.ambient ∘ e.symm) :=
    Finite.surjective_of_injective (I.ambient.injective.comp e.symm.injective)
  exact Function.Surjective.of_comp H

section Chart
variable {K : Type} [NormedField K] [Algebra F K] [CharZero K] [IsUltrametricDist K]
  [CompleteSpace K] [FiniteDimensional F K] [IsGalois F K]
  [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {R₁ : DiagramRootChart D₀.face.small.lattice K T}
  {U₁ : LieTorusTwist D₀.upper.datum (K ≃ₐ[F] K)}

/-- Build the pinned chart over the toral coordinates of the original shift.
    It is enough to match its derived and central barred coordinates. -/
def chart (P₁ : I.Placed Y₁ L₁ q) (idx : B₁.I ≃ K₁.I)
    (t : DiagramTorusMatch R₁) (Q₁ : DiagramTransferRoots R₁)
    (fold : DiagramFolding D₀.face.small.lattice)
    (Z₁ : LiePinnedSplitting D₀.upper U₁ J.X₀ T₀) (B₂ : DiagramMatchingTori R₁ Z₁.coord)
    (V₁ : D₀.face.small.diagram.PinnedTransport R₁)
    (based : L.T.θ.indexEquiv '' L.D.simple = L.D.simple)
    (parameter : ∀ σ i, i ∈ L.D.simple → Q₁.s (orbitSum (D := L.D) L.T.θ i) =
      Q₁.s ((V₁.ambient σ).coweightEquiv.symm (orbitSum (D := L.D) L.T.θ i)))
    (derived : ShiftedClass.extendCoordinates K (SeparableClosure F) b₀.datum.Y (t.u t.x) = J.u)
    (center : ShiftedClass.extendCoordinates K (SeparableClosure F) (centralLattice h.datum)
      (t.v t.y).1 = J.v) : J.toShift.shifted.PinnedChart T₀ where
  L := K
  S := T
  R := R₁
  m := t
  q := Q₁
  fold := fold
  coroot := D₀.face.small_coroot (full P₁ idx)
  centralizer := D₀.face.small_centralizer (full P₁ idx) (Z₁.pin_star D₀.face.face.chamber) B₂
  U := U₁
  Z := Z₁
  V := V₁
  based := based
  parameter := parameter
  matching := B₂
  derived := derived
  center := center

end Chart

variable (C₁ : J.toShift.shifted.PinnedChart T₀)

/-- The Lie factor indexed by the original class and its refining transporter. -/
def lieFactor (c : J.Index) : ℂ := C₁.target.orbit.rationalFactor (J.point c)

theorem lieFactor_ne (c : J.Index) : J.lieFactor C₁ c ≠ 0 := by
  apply (C₁.support (J.point c)).mpr
  change J.point c ∈ stableToralClass D₀.upper.pin (D₀.face.small.point (L.barredPoint J.u J.v))
  rw [D₀.upper.stableToralClass_eq _ J.origin, ← J.toShift.stable_eq]
  exact J.reps.mem c

variable [Finite Γ₁] [FiniteDimensional ℝ V] (P₁ : I.Placed Y₁ L₁ q)
  (idx : B₁.I ≃ K₁.I)
  (hs : QuotientGroup.mk ((P₁.coordinates (full P₁ idx)).point C₁.q.s) = q.val)

include hs in
theorem neutralRoots : C₁.target.NeutralRoots :=
  ((P₁.coordinates (full P₁ idx)).liftAt C₁.q.s hs).matches_of_neutral D₀.face (full P₁ idx)

variable {N : DiagramPinned F (SeparableClosure F)} [IsAffine N.group.X.left]
  (W₁ : LiePinnedCover D₀.upper N) {O₁ : LocalField.TopologicalData F C₁.L}
  {H₁ : LocalFieldIntegralModel F N.group} (T₁ : LiePinnedIntegral O₁ N H₁)

include hs in
theorem nontrivial (hr : P₁.Ramified) : C₁.multiplier W₁ T₁ ≠ 1 :=
  C₁.detects W₁ T₁ (J.neutralRoots C₁ P₁ idx hs) (P₁.ramified_iff.mp hr)

variable [IsAffine D₀.upper.group.X.left] (face : W₁.Face)

include face in
theorem permutes (z : N.integralPoints H₁) :
    ∃ e : Equiv.Perm J.Index, ∀ c,
      z.val • W₁.differential (J.point c) ∈ MulAction.orbit W₁.rationalImage
        (W₁.differential (J.point (e c))) ∧
      J.lieFactor C₁ (e c) = (C₁.multiplier W₁ T₁ z : ℂ) * J.lieFactor C₁ c := by
  have hr := J.reps
  rw [J.toShift.stable_eq] at hr
  exact C₁.target.permutes W₁ T₁ face J.point hr z

include face hs in
/-- One element of the compact torus works on all the refined classes
    simultaneously, and no class is fixed by its permutation. -/
theorem detects (hr : P₁.Ramified) :
    ∃ (z : N.integralPoints H₁) (e : Equiv.Perm J.Index), C₁.multiplier W₁ T₁ z ≠ 1 ∧
      ∀ c, z.val • W₁.differential (J.point c) ∈ MulAction.orbit W₁.rationalImage
        (W₁.differential (J.point (e c))) ∧
      J.lieFactor C₁ (e c) = (C₁.multiplier W₁ T₁ z : ℂ) * J.lieFactor C₁ c ∧ e c ≠ c := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp (J.nontrivial C₁ P₁ idx hs W₁ T₁ hr)
  obtain ⟨e, he⟩ := J.permutes C₁ W₁ T₁ face z
  refine ⟨z, e, hz, fun c => ⟨(he c).1, (he c).2, fun hc => ?_⟩⟩
  have hχ := (he c).2
  rw [hc] at hχ
  exact hz (Units.ext (mul_right_cancel₀ (J.lieFactor_ne C₁ c) (hχ.symm.trans (one_mul _).symm)))

include face hs T₁ in
theorem sum_zero (hr : P₁.Ramified) (w : J.Index → ℂ)
    (hw : ∀ (z : N.integralPoints H₁) c c', z.val • W₁.differential (J.point c) ∈
       MulAction.orbit W₁.rationalImage (W₁.differential (J.point c')) → w c' = w c) :
    letI := J.finite_index
    letI := Fintype.ofFinite J.Index
    ∑ c, J.lieFactor C₁ c * w c = 0 := by
  let _ := J.finite_index
  let _ := Fintype.ofFinite J.Index
  obtain ⟨z, e, hz, he⟩ := J.detects C₁ P₁ idx hs W₁ T₁ face hr
  let t := (C₁.multiplier W₁ T₁ z : ℂ)
  have ht : t ≠ 1 := fun h => hz (Units.ext h)
  have hv : (∑ c, J.lieFactor C₁ c * w c) = t * ∑ c, J.lieFactor C₁ c * w c := by
    refine (Equiv.sum_comp e (fun c => J.lieFactor C₁ c * w c)).symm.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [(he c).2.1, hw z c _ (he c).1, mul_assoc]
  have hm : (t - 1) * (∑ c, J.lieFactor C₁ c * w c) = 0 := by
    rw [sub_mul, one_mul, ← hv, sub_self]
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr ht)

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
