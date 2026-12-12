import Langlands.Representation.NormalizedIntertwining.Archimedean.KPComplexPolarIwasawa
import Langlands.Covering.GenuineConstantTerms
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPRealRankOneAngleLift
import Langlands.Global.ArchimedeanPlaceRootFactors

/-! # The real angle chart in the adelic cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Set Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic RealSwapLandingRankOne
open scoped Classical ContDiff Matrix.Norms.Operator Manifold

namespace Langlands.Global.ArchimedeanPlaceModel

variable {K : Type*} [Field K] [NumberField K] {L : Type} [RCLike L] {r : ℕ}
  (P : ArchimedeanPlaceModel K L)

/-- Insertion at an archimedean place gives a homeomorphism onto its image. -/
def inclusionHomeomorph : GeneralLinear r L ≃ₜ Set.range (P.inclusion r) where
  toFun x := ⟨P.inclusion r x, ⟨x, rfl⟩⟩
  invFun x := P.component x
  left_inv := P.component_inclusion
  right_inv := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact Subtype.ext (congrArg (P.inclusion r) (P.component_inclusion x))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (AdelicGL.ofInfinite K r).continuous.comp
      ((archimedeanGLCoordinates K r).symm.continuous.comp P.contMDiff_mixedInclusion.continuous)
  continuous_invFun := by
    have h : Continuous (evaluate (F := K) P.place) := continuous_apply P.place
    exact P.isometry_ringEquiv.continuous.generalLinearGroup_map.comp
      (h.generalLinearGroup_map.comp ((AdelicGL.infinite K r).continuous.comp continuous_subtype_val))

variable {E : Type*} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}

/-- Restricting an adelic covering map to the preimage of one archimedean factor gives
a covering map of that factor. -/
theorem isCoveringMap_component_comap (hp : IsCoveringMap p) :
    IsCoveringMap ((P.component (n := r)).comp (p.comp ((P.inclusion r).range.comap p).subtype)) :=
  (hp.restrictPreimage (Set.range (P.inclusion r))).homeomorph_comp P.inclusionHomeomorph.symm

end Langlands.Global.ArchimedeanPlaceModel

namespace Langlands.KazhdanPatterson

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}
  {σ : RationalGL K r →* E}

private theorem blockUnipotent_single_val {R : Type*} [CommRing R] {b e : ℕ}
    (h : b + e = r) (i : Fin b) (j : Fin e) (t : R) :
    (blockUnipotent h (Matrix.single i j t)).val =
      Matrix.transvection ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i))
        ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j)) t := by
  let q := finSumFinEquiv.trans (finCongr h)
  ext k l
  obtain ⟨k', rfl⟩ := q.surjective k
  obtain ⟨l', rfl⟩ := q.surjective l
  change (blockUnipotent h (Matrix.single i j t)).val (q k') (q l') =
    Matrix.transvection (q (Sum.inl i)) (q (Sum.inr j)) t (q k') (q l')
  simp only [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply,
    show (finSumFinEquiv.trans (finCongr h)) = q from rfl, Equiv.symm_apply_apply,
    Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases k' with k | k <;> rcases l' with l | l <;> simp [Matrix.one_apply, Matrix.single_apply]

/-- At a real place, the lift of the adjacent upper root from `U` extends to the lifted
cotangent factorization. The rotation and positive coroot start at the identity. -/
def KPAdelicRealAngleChartStatement
    {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {p : E →* AdelicGL K r} {σ : RationalGL K r →* E}
    (P : ArchimedeanPlaceModel K ℝ) (U : UnipotentLiftFamily p σ) (i j : Fin r) : Prop :=
  IsCoveringMap p → ∀ (_hij : (j : ℕ) = i + 1),
  ∃ (k x a : ℝ → E), Continuous k ∧ k 0 = 1 ∧ (∀ s t, k (s + t) = k s * k t) ∧
    (∀ t, p (k t) = P.inclusion r (blockRotation r i t)) ∧
    Continuous x ∧ x 0 = 1 ∧
    (∀ t, p (x t) = P.inclusion r (Matrix.GeneralLinearGroup.transvection i j (by omega) t)) ∧
    (∀ t, ∃ (b e : ℕ) (h : b + e = r)
      (y : AdelicBlockUnipotent K b e), x t = U.lift h y) ∧
    Continuous a ∧ a 0 = 1 ∧ (∀ s t, a (s + t) = a s * a t) ∧
    (∀ t, p (a t) = P.inclusion r (realAnglePositiveCoroot i j t)) ∧
    ∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)

theorem kpAdelicRealAngleChart (P : ArchimedeanPlaceModel K ℝ) (U : UnipotentLiftFamily p σ)
    {i j : Fin r} :
    KPAdelicRealAngleChartStatement P U i j := by
  intro hp hij
  have hne : i ≠ j := by omega
  let b := i.val + 1
  let e := r - b
  have h : b + e = r := by dsimp [e, b]; omega
  let i' : Fin b := ⟨i.val, Nat.lt_succ_self _⟩
  let j' : Fin e := ⟨0, by dsimp [e, b]; omega⟩
  have hi : (finSumFinEquiv.trans (finCongr h)) (Sum.inl i') = i := Fin.ext rfl
  have hj : (finSumFinEquiv.trans (finCongr h)) (Sum.inr j') = j := by
    apply Fin.ext
    change b + 0 = j.val
    simpa only [add_zero, b] using hij.symm
  let C (t : ℝ) : Matrix (Fin b) (Fin e) (Adeles K) :=
    Matrix.single i' j' (P.rootAdele t)
  let x (t : ℝ) := U.lift h (Multiplicative.ofAdd (C t))
  have hx : Continuous x := by
    refine (U.continuous_lift h).comp (continuous_ofAdd.comp ?_)
    refine continuous_pi fun a => continuous_pi fun q => ?_
    by_cases ha : i' = a ∧ j' = q
    · simpa [C, Matrix.single_apply, ha] using P.continuous_rootAdele
    · simpa [C, Matrix.single_apply, ha] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : Adeles K)))
  have hx₀ : x 0 = 1 := by
    have hroot : P.rootAdele (0 : ℝ) = 0 := by
      simp [ArchimedeanPlaceModel.rootAdele]
      rfl
    have hC : C 0 = 0 := by simp [C, hroot]
    exact (congrArg (fun z => U.lift h (Multiplicative.ofAdd z)) hC).trans (map_one _)
  have hproj (t : ℝ) : p (x t) = P.inclusion r (Matrix.GeneralLinearGroup.transvection i j hne t) := by
    change p (U.lift h (Multiplicative.ofAdd (C t))) = _
    rw [U.isUnipotentLift h]
    have heq : blockUnipotent h (C t) =
        Geometry.Building.GeneralLinearParahoric.transvectionUnit hne (P.rootAdele t) := by
      apply Units.ext
      change (blockUnipotent h (Matrix.single i' j' (P.rootAdele t))).val = _
      rw [blockUnipotent_single_val, hi, hj, Geometry.Building.GeneralLinearParahoric.coe_transvectionUnit]
    rw [heq, ← P.inclusion_transvectionUnit]
    exact congrArg (P.inclusion r) (Units.ext rfl)
  let H := (P.inclusion r).range.comap p
  let q : H →* GeneralLinear r ℝ := P.component.comp (p.comp H.subtype)
  have hq : IsCoveringMap q := P.isCoveringMap_component_comap hp
  have hsub (y : H) : P.inclusion r (q y) = p y := by
    obtain ⟨z, hz⟩ := y.property
    change P.inclusion r (P.component (p y)) = p y
    rw [← hz, P.component_inclusion]
  let X (t : ℝ) : H := ⟨x t, ⟨_, (hproj t).symm⟩⟩
  have hXproj (t : ℝ) : q (X t) = Matrix.GeneralLinearGroup.transvection i j hne t := by
    change P.component (p (x t)) = _
    rw [hproj, P.component_inclusion]
  obtain ⟨k, a, hk, hk₀, hkproj, hkadd, ha, ha₀, haproj, haadd, hchart⟩ :=
    kpRealRankOneAngleLift r hij H q hq X (hx.subtype_mk _) (Subtype.ext hx₀) hXproj
  exact ⟨fun t => (k t : E), x, fun t => (a t : E),
    continuous_subtype_val.comp hk, congrArg Subtype.val hk₀,
    fun s t => congrArg Subtype.val (hkadd s t),
    fun t => (hsub (k t)).symm.trans (congrArg (P.inclusion r) (hkproj t)),
    hx, hx₀, hproj, fun t => ⟨b, e, h, Multiplicative.ofAdd (C t), rfl⟩,
    continuous_subtype_val.comp ha, congrArg Subtype.val ha₀,
    fun s t => congrArg Subtype.val (haadd s t),
    fun t => (hsub (a t)).symm.trans (congrArg (P.inclusion r) (haproj t)),
    fun θ hθ => congrArg Subtype.val (hchart θ hθ)⟩

end Langlands.KazhdanPatterson
