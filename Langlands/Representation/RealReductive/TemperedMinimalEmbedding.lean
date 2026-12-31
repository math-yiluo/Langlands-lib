import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.RealReductive.TemperedDiscreteSeriesEmbedding
import Langlands.Representation.RealReductive.ParabolicInductionCongruence
import Langlands.Representation.RealReductive.FullLeviRefinement
import Langlands.Representation.RealReductive.StandardFaceRestrictedRoots
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Representation.RealReductive.CartanConjugateCompact

/-! # Tempered embeddings with prescribed minimal pair and abelian zero Levi -/

set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

open MeasureTheory ParabolicPair
universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- An isometric intertwiner from a nonzero Hilbert representation into an
irreducible one has closed, nonzero invariant range. -/
theorem HilbertRepresentation.surjective_of_isometry_intertwines
    {σ : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,z} G}
    (hs : Nontrivial σ.Space) (ht : τ.IsIrreducible) (e : σ.Space →ₗᵢ[ℂ] τ.Space)
    (he : ∀ g x, e (σ.action g x) = τ.action g (e x)) : Function.Surjective e := by
  have hne : LinearMap.range e.toLinearMap ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : σ.Space)
    exact (Submodule.ne_bot_iff _).mpr ⟨e x, ⟨x, rfl⟩, (map_ne_zero_iff e e.injective).mpr hx⟩
  refine LinearMap.range_eq_top.mp (show LinearMap.range e.toLinearMap = ⊤ from ?_)
  refine (ht.2 _ e.isometry.isClosedEmbedding.isClosed_range ?_).resolve_left hne
  rintro g _ ⟨x, rfl⟩
  exact ⟨_, he g x⟩

/-- A unitary irreducible Hilbert representation of an abelian group is
isometrically equivalent to the action by a continuous character. -/
theorem HilbertRepresentation.exists_character_isometry (σ : HilbertRepresentation.{v,w} G)
    (hab : ∀ x y : G, x * y = y * x) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) :
    ∃ (χ : G →* ℂˣ) (hχ : Continuous χ)
      (e : σ.Space ≃ₗᵢ[ℂ] (HilbertRepresentation.ofCharacter χ hχ).Space),
      ∀ g x, e (σ.action g x) = (HilbertRepresentation.ofCharacter χ hχ).action g (e x) := by
  let : Nontrivial σ.Space := hi.1
  have hscalar (a : G) : ∃ c : ℂ, ∀ x, σ.action a x = c • x := by
    obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute σ.action hu hi (σ.action a)
      fun b => (show Commute a b from hab a b).map σ.action
    exact ⟨c, fun x => DFunLike.congr_fun hc x⟩
  have : Nontrivial σ.toFrechet.Space := hi.1
  obtain ⟨χ, hχ, ha⟩ := σ.toFrechet.exists_units_character_of_scalar
    (MonoidHom.id G) continuous_id hscalar
  let τ := HilbertRepresentation.ofCharacter χ hχ
  obtain ⟨y, hy⟩ := exists_norm_eq σ.Space (c := 1) zero_le_one
  let j : ℂ →ₗᵢ[ℂ] σ.Space :=
    { toLinearMap := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight y
      norm_map' := by intro a; change ‖a • y‖ = ‖a‖; rw [norm_smul, hy, mul_one] }
  have hj (g : G) (x : τ.Space) : j (τ.action g x) = σ.action g (j x) := by
    exact (j.map_smul (χ g : ℂ) x).trans (ha g (j x)).symm
  let f := LinearIsometryEquiv.ofSurjective j
    (surjective_of_isometry_intertwines (σ := τ) (inferInstanceAs (Nontrivial ℂ)) hi j hj)
  refine ⟨χ, hχ, f.symm, fun g x => f.injective ?_⟩
  refine (f.apply_symm_apply (σ.action g x)).trans ?_
  exact (congrArg (σ.action g) (f.apply_symm_apply x)).symm.trans (hj g (f.symm x)).symm

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- A minimal standard face of the opposite chamber gives back the
original split component and nilradical on taking its opposite. -/
theorem ParabolicPair.minimal_opposite_standardFace {B P : ParabolicPair R}
    (h : B.opposite.StandardFace P) (hp : P.opposite.IsMinimal) :
    P.opposite.splitPart = B.splitPart ∧ P.opposite.nilradical = B.nilradical := by
  have hle : B.opposite.splitPart ≤ P.splitPart := by
    intro X hX
    exact hp X (B.splitPart_le hX) (B.dagger_eq X hX)
      (fun H hH => B.commute _ (h.splitPart_le hH) _ hX)
  have hs : P.opposite.splitPart = B.splitPart := le_antisymm h.splitPart_le hle
  let H : B.splitPart := -h.inclusion P.regularElement
  have hH (α : Module.Dual ℝ B.splitPart) (ha : α ∈ B.positiveRoots) : 0 < α H := by
    have hn : -α ∈ B.opposite.positiveRoots := by
      change B.IsRoot (-α) ∧ 0 < (-α) (-B.regularElement)
      exact ⟨B.isRoot_neg ha.1, by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using ha.2⟩
    rcases h.restrictRoot_eq_zero_or_mem_positiveRoots hn with hz | hpos
    · apply (hn.1.1 _).elim
      ext x
      exact DFunLike.congr_fun hz (⟨x, hle x.2⟩ : P.splitPart)
    · exact lt_of_lt_of_eq hpos.2 (α.map_neg (h.inclusion P.regularElement)).symm
  refine ⟨hs, ?_⟩
  have hreg : (P.opposite.regularElement : A) = H := rfl
  rw [P.opposite.nilradical_eq_positiveLieAdEigenspaces_of_openChamber
    (H := P.opposite.regularElement) (fun _ ha => ha.2),
    B.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH, hreg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- If every cuspidal pair is minimal and the prescribed minimal pair has
abelian zero Levi, the tempered embedding uses a unitary character of this
zero Levi and an imaginary split parameter. -/
theorem temperedCharacterEmbedding (B : ParabolicPair R) (hB : B.IsMinimal)
    (hR : R.IsInnerType) (hc : ∀ P : ParabolicPair R, P.IsCuspidal → P.IsMinimal)
    (hab : ∀ x y : B.zeroLeviSubgroup, x * y = y * x)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (π : HilbertRepresentation.{v,w} G) (hirr : π.IsIrreducible)
    (hu : π.IsUnitary) (htemp : IsTempered R π μ) :
    ∃ (χ : B.zeroLeviSubgroup →* ℂˣ) (hχ : Continuous χ) (ν : B.ComplexDual),
      (∀ x, ‖(χ x : ℂ)‖ = 1) ∧ (∀ a, (ν a).re = 0) ∧
      let I := B.normalizedInduction (HilbertRepresentation.ofCharacter χ hχ) ν
      ∃ e : π.Space →ₗᵢ[ℂ] I.Space, ∀ g x, e (π.action g x) = I.action g (e x) := by
  obtain ⟨P, h, σ, ν, hcusp, hs, hunit, hν, e, he⟩ :=
    temperedDiscreteSeriesEmbeddingAt (fun _ _ _ _ _ _ _ _ _ _ S hS => Or.inr
      ⟨discreteCoefficientCuspidality (S.zeroReductive hS), cuspidalVanishing (S.zeroReductive hS)⟩)
      B.opposite hB μ π hR hirr hu htemp
  obtain ⟨hsplit, hn⟩ := minimal_opposite_standardFace h (hc _ hcusp)
  let δ := sameLeviCoefficient hsplit σ
  let η := sameSplitParameter hsplit ν
  have hδ : δ.IsIrreducible := by
    refine ⟨hs.1.1, fun W hW hstable => hs.1.2 W hW ?_⟩
    exact fun g => hstable ⟨g, (zeroLeviSubgroup_eq_of_splitPart_eq hsplit).le g.2⟩
  have huδ : δ.IsUnitary := fun g => hunit ⟨g, (zeroLeviSubgroup_eq_of_splitPart_eq hsplit).ge g.2⟩
  obtain ⟨χ, hχ, j, hj⟩ := δ.exists_character_isometry hab hδ huδ
  have := B.compactSpace_zeroLeviSubgroup hB
  let E := normalizedInductionCongr hsplit hn σ ν
  let F := B.normalizedInductionCoeffEquiv η j hj
  refine ⟨χ, hχ, η, RealReductiveGroup.norm_eq_one_of_compactSpace χ hχ,
    fun a => hν (LinearEquiv.ofEq _ _ hsplit.symm a),
    F.toLinearIsometry.comp (E.toLinearIsometry.comp e), ?_⟩
  intro g x
  change F (E (e (π.action g x))) = _
  rw [he]
  exact (congrArg F (normalizedInductionCongr_intertwines hsplit hn σ ν g (e x))).trans
    (B.normalizedInductionCoeffEquiv_intertwines η j hj g (E (e x)))

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

/-- Combine the character and imaginary differential into one unitary
character of the full Levi by the split decomposition. -/
theorem ParabolicPair.exists_unitary_leviCharacter (B : ParabolicPair R)
    (χ : B.zeroLeviSubgroup →* ℂˣ) (hχ : Continuous χ) (ν : B.ComplexDual)
    (hunit : ∀ x, ‖(χ x : ℂ)‖ = 1) (him : ∀ a, (ν a).re = 0) :
    ∃ ψ : B.leviSubgroup →* ℂˣ, Continuous ψ ∧ (∀ z, ‖(ψ z : ℂ)‖ = 1) ∧
      (∀ m : B.zeroLeviSubgroup, ψ ⟨m, m.2.1⟩ = χ m) ∧
      ∀ a : B.splitPart, (ψ (B.splitPartExp a) : ℂ) = Complex.exp (ν a) := by
  have h0 : B.splitCoord 1 = 0 := B.splitCoord_of_mem B.zeroLeviSubgroup.one_mem
  let ψ : B.leviSubgroup →* ℂˣ :=
    { toFun := fun z => χ (B.zeroLeviPart z) * Units.mk0 _ (Complex.exp_ne_zero (ν (B.splitCoord z)))
      map_one' := Units.ext (by simp [h0])
      map_mul' := fun z z' => Units.ext (by
        simp only [map_mul, Units.val_mul, Units.val_mk0, B.splitCoord_mul, map_add,
          Complex.exp_add]
        ring) }
  have hψ (z : B.leviSubgroup) :
      (ψ z : ℂ) = (χ (B.zeroLeviPart z) : ℂ) * Complex.exp (ν (B.splitCoord z)) := rfl
  refine ⟨ψ, Units.isEmbedding_val₀.continuous_iff.mpr ?_, ?_, ?_, ?_⟩
  · exact (Units.continuous_val.comp (hχ.comp B.continuous_zeroLeviPart)).mul
      (Complex.continuous_exp.comp (ν.continuous_of_finiteDimensional.comp B.continuous_splitCoord))
  · intro z
    rw [hψ, norm_mul, hunit, Complex.norm_exp, him, Real.exp_zero, one_mul]
  · intro m
    let z : B.leviSubgroup := ⟨m, m.2.1⟩
    have hz : B.splitCoord z = 0 := B.splitCoord_of_mem m.2
    have hm : B.zeroLeviPart z = m := by
      apply Subtype.ext
      rw [B.coe_zeroLeviPart, hz, B.splitPartExp_zero, inv_one, mul_one]
    apply Units.ext
    change (ψ z : ℂ) = (χ m : ℂ)
    rw [hψ, hm, hz, map_zero, Complex.exp_zero, mul_one]
  · intro a
    have hm : B.zeroLeviPart (B.splitPartExp a) = 1 := by
      apply Subtype.ext
      rw [B.coe_zeroLeviPart, B.splitCoord_splitPartExp, mul_inv_cancel]
      rfl
    rw [hψ, hm, map_one, Units.val_one, one_mul, B.splitCoord_splitPartExp]

end Langlands.RealReductive
