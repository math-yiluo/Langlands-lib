import Langlands.Endoscopy.GenericIntertwining.InducedStep
import Langlands.Representation.Plancherel.NestedStandardIntertwiningStages

/-! # Weyl intertwining integrals in a common outer Levi -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Plancherel.StandardIntertwining HarmonicAnalysis.SmoothWeakIntegral

universe u v

section Integral

variable {G : Type u} [Group G]

/-- `w N w⁻¹`, defined by the membership test on the source side. -/
abbrev movedRadical (N : Subgroup G) (w : G) : Subgroup G :=
  N.comap (MulAut.conj w⁻¹).toMonoidHom

/-- The possibly nonnormal left quotient `(w N w⁻¹ ∩ N') \ N'`. -/
abbrev WeylQuotient (N N' : Subgroup G) (w : G) :=
  QuotientSpace (U := movedRadical N w) N'

/-- Descent, scalar absolute convergence on smooth dual tests and the representing
vector for the unnormalized Weyl integral at `x`. -/
def HasWeylIntegral {M : Type*} [Group M] [TopologicalSpace M]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ M V)
    (N N' : Subgroup G) (w : G) [MeasurableSpace (WeylQuotient N N' w)]
    (μ : Measure (WeylQuotient N N' w)) (f : G → V) (x : G) (a : V) : Prop :=
  ∃ F : WeylQuotient N N' w → V,
    (∀ y : N', F (Quotient.mk _ y) = f (w⁻¹ * y * x)) ∧
      HarmonicAnalysis.SmoothWeakIntegral.HasIntegral ρ μ F a

theorem hasWeylIntegral_iff_of_formula {M : Type*} [Group M] [TopologicalSpace M]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V}
    {N N' : Subgroup G} {w : G} [MeasurableSpace (WeylQuotient N N' w)]
    {μ : Measure (WeylQuotient N N' w)} {f : G → V} {x : G} {a : V}
    (F : WeylQuotient N N' w → V) (hF : ∀ y : N', F (Quotient.mk _ y) = f (w⁻¹ * y * x)) :
    HasWeylIntegral ρ N N' w μ f x a ↔
      HarmonicAnalysis.SmoothWeakIntegral.HasIntegral ρ μ F a := by
  constructor
  · rintro ⟨H, hH, h⟩
    have he : F = H := by
      funext q
      induction q using Quotient.inductionOn with
      | h y => exact (hF y).trans (hH y).symm
    exact he.symm ▸ h
  · exact fun h => ⟨F, hF, h⟩

end Integral

namespace Refinement

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
  (S T : Refinement D) (w : L)

theorem le_movedRadical : U ≤ movedRadical S.N (w : G) := by
  intro y hy
  exact NestedParabolic.unipotent_le S.radical
    ((Subgroup.mem_normalizer_iff.mp (D.split.levi_le_normalizer (L.inv_mem w.property)) y).mp hy)

/-- Projection to the outer Levi gives the comparison of the two Weyl quotients. -/
def weylQuotientEquiv : WeylQuotient S.N T.N (w : G) ≃ₜ
    WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w :=
  nestedRadicalQuotientHomeomorph D.split (T.split.unipotent_le.trans T.parabolic_le)
    (S.le_movedRadical w) (NestedParabolic.unipotent_le T.radical) D.continuous

@[simp] theorem weylQuotientEquiv_symm_mk (y : T.N.subgroupOf L) :
    (S.weylQuotientEquiv T w).symm (Quotient.mk _ y) =
      Quotient.mk _ (nestedTargetRadicalSection y) := rfl

/-- Source radical invariance for normalized induction. -/
theorem direct_invariant (A : SmoothRep.{0,u,v} ℂ S.M) (f : S.direct A) (y : S.N) (x : G) :
    f.1.1 ((y : G) * x) = f.1.1 x := by
  have h := normalizedInductionFunctor_covariant S.split S.closed A f
    ⟨y, S.split.unipotent_le y.property⟩ x
  rw [closedHalfCharacter_unipotent S.split S.closed S.unimodular y,
    S.split.projection_unipotent, map_one, Units.val_one, one_smul] at h
  exact h

/-- The actual function integrated on the ambient quotient. -/
def weylIntegrand (A : SmoothRep.{0,u,v} ℂ S.M) (f : S.direct A) (x : G) :
    WeylQuotient S.N T.N (w : G) → A :=
  QuotientIntegration.descend ((movedRadical S.N (w : G)).subgroupOf T.N)
    (fun y : T.N => f.1.1 ((w : G)⁻¹ * y * x)) (by
      intro a y
      let n : S.N := ⟨(w : G)⁻¹ * (a.val : G) * ((w : G)⁻¹)⁻¹, a.property⟩
      change f.1.1 ((w : G)⁻¹ * ((a.val : G) * y) * x) = _
      rw [show (w : G)⁻¹ * ((a.val : G) * y) * x =
        (n : G) * ((w : G)⁻¹ * y * x) by simp [n, mul_assoc], S.direct_invariant])

theorem half_of_compact (K : Subgroup L) [CompactSpace K] (hw : w ∈ K) : D.half w = 1 :=
  closedHalfCharacter_eq_one_of_compact U L D.closedRadical D.split.levi_le_normalizer
    K.subtype continuous_subtype_val ⟨w, hw⟩

variable [SecondCountableTopology G] (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
  (A : SmoothRep.{0,u,v} ℂ S.M)

include hT in
/-- The outer half modulus on the target radical drops out. The remaining factor
is the half modulus of the lift, since the section is evaluated at its inverse. -/
theorem weylIntegrand_slice (f : S.direct A) (x : G) (y : T.N.subgroupOf L) :
    (D.half w : ℂ) • S.weylIntegrand T w A f x
      ((S.weylQuotientEquiv T w).symm (Quotient.mk _ y)) =
      (S.slice A x f).1.1 (w⁻¹ * y * 1) := by
  have hy : D.half y.val = 1 := outerHalfCharacter_one_on_innerTargetRadical
    D.split D.closedRadical (T.split.unipotent_le.trans T.parabolic_le) hT y
  rw [mul_one, slice_eval, map_mul, hy, mul_one, map_inv, inv_inv]
  rfl

local notation "qG" => WeylQuotient S.N T.N (w : G)
local notation "qL" => WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w

variable [MeasurableSpace (WeylQuotient S.N T.N (w : G))]
  [BorelSpace (WeylQuotient S.N T.N (w : G))]
  [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
  [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
  (μ : Measure (WeylQuotient S.N T.N (w : G)))

local notation "Ew" => S.weylQuotientEquiv T w

omit [SecondCountableTopology G] in
theorem weylMeasure_rightInvariant
    (hμ : ∀ x : T.N, MeasurePreserving
      (QuotientIntegration.rightTranslate ((movedRadical S.N (w : G)).subgroupOf T.N) x) μ μ)
    (y : T.N.subgroupOf L) :
    MeasurePreserving (QuotientIntegration.rightTranslate
      ((movedRadical (S.N.subgroupOf L) w).subgroupOf (T.N.subgroupOf L)) y)
      (μ.map Ew) (μ.map Ew) := by
  let : MeasurableSpace (QuotientSpace (U := (movedRadical S.N (w : G)).subgroupOf L)
    (T.N.subgroupOf L)) := inferInstanceAs (MeasurableSpace qL)
  let : BorelSpace (QuotientSpace (U := (movedRadical S.N (w : G)).subgroupOf L)
    (T.N.subgroupOf L)) := inferInstanceAs (BorelSpace qL)
  exact nestedRadicalQuotientHomeomorph_map_right_invariant D.split
    (T.split.unipotent_le.trans T.parabolic_le) (S.le_movedRadical w)
    (NestedParabolic.unipotent_le T.radical) D.continuous μ hμ y

include hT in
/-- Exact comparison of weak integrals with the pushforward measure, including
absolute convergence of all smooth dual tests. -/
theorem hasWeylIntegral_slice_iff (f : S.direct A) (x : G) (a : A) :
    HasWeylIntegral (SmoothRep.pullback (subgroupOfContinuousEquiv S.levi_le) A).representation
      (S.N.subgroupOf L) (T.N.subgroupOf L) w (μ.map Ew) (S.slice A x f).1.1 1 a ↔
    HasWeylIntegral A.representation S.N T.N (w : G) μ f.1.1 x
      ((↑(D.half w)⁻¹ : ℂ) • a) := by
  let F := S.weylIntegrand T w A f x
  let H : qL → A := fun y => (D.half w : ℂ) • F ((Ew).symm y)
  refine (hasWeylIntegral_iff_of_formula H (S.weylIntegrand_slice T w hT A f x)).trans ?_
  refine Iff.trans ?_ (hasWeylIntegral_iff_of_formula F (fun _ => rfl)).symm
  refine (hasIntegral_comp_continuousMulEquiv_iff A.representation
    (subgroupOfContinuousEquiv S.levi_le) (μ.map Ew) H a).trans ?_
  refine (hasIntegral_map_equiv_iff (ρ := A.representation) (Ew).toMeasurableEquiv μ H a).trans ?_
  have he : (fun y : qG => H ((Ew).toMeasurableEquiv y)) = (D.half w : ℂ) • F := by
    funext y
    change (D.half w : ℂ) • F ((Ew).symm (Ew y)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [he]
  constructor
  · intro h
    simpa only [smul_smul, Units.inv_mul, one_smul] using h.smul (↑(D.half w)⁻¹ : ℂ)
  · intro h
    simpa only [smul_smul, Units.mul_inv, one_smul] using h.smul (D.half w : ℂ)

variable (e : T.M ≃ₜ* S.M)

local notation "Ai" => SmoothRep.pullback (subgroupOfContinuousEquiv S.levi_le) A
local notation "B" => SmoothRep.pullback e A

include hT in
/-- Testing the inner intertwiner at the identity is equivalent to the full
ambient integral formula for the scalar-corrected induced intertwiner. -/
theorem hasWeylIntegral_induce_iff
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation) :
    (∀ φ : S.inside A, HasWeylIntegral (Ai).representation (S.N.subgroupOf L)
      (T.N.subgroupOf L) w (μ.map Ew) φ.1.1 1 ((J φ).1.1 1)) ↔
    ∀ (f : S.direct A) (x : G), HasWeylIntegral A.representation S.N T.N (w : G) μ f.1.1 x
      ((((↑(D.half w)⁻¹ : ℂ) • induce J) f).1.1 x) := by
  have h (f : S.direct A) (x : G) :=
    S.hasWeylIntegral_slice_iff T w hT A μ f x ((J (S.slice A x f)).1.1 1)
  constructor
  · intro hj f x
    change HasWeylIntegral _ _ _ _ _ _ _ ((↑(D.half w)⁻¹ : ℂ) • (induce J f).1.1 x)
    rw [induce_eval]
    exact (h f x).mp (hj _)
  · intro hj φ
    obtain ⟨f, rfl⟩ := S.slice_surjective A φ
    apply (h f 1).mpr
    rw [← induce_eval]
    exact hj f 1

include hT in
/-- For a compact lift, any ambient operator satisfying the weak integral
formula equals induction of the inner operator, with no scalar correction. -/
theorem eq_induce_of_hasWeylIntegral (K : Subgroup L) [CompactSpace K] (hw : w ∈ K)
    (hM : IsClosed (S.M : Set G))
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (R : (S.direct A).representation.IntertwiningMap (T.direct B).representation)
    (hJ : ∀ φ : S.inside A, HasWeylIntegral (Ai).representation (S.N.subgroupOf L)
      (T.N.subgroupOf L) w (μ.map Ew) φ.1.1 1 ((J φ).1.1 1))
    (hR : ∀ (f : S.direct A) (x : G), HasWeylIntegral A.representation S.N T.N (w : G) μ
      f.1.1 x ((R f).1.1 x)) : R = induce J := by
  have hi := (S.hasWeylIntegral_induce_iff T w hT A μ e J).mp hJ
  rw [half_of_compact (D := D) w K hw, inv_one, Units.val_one, one_smul] at hi
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have h (a : A) := hasWeylIntegral_iff_of_formula (V := ↥A) (ρ := A.representation)
    (μ := μ) (f := f.1.1) (x := x) (S.weylIntegrand T w A f x) (fun _ => rfl) (a := a)
  have heq := ((h _).mp (hR f x)).unique (compactCofinal hM) A.property ((h _).mp (hi f x))
  exact heq

end Refinement
end Langlands.Endoscopy.GenericIntertwining
