import Langlands.Representation.RealReductive.VoganMaximalCompactTorus
import Langlands.Representation.RealReductive.VoganCompactRegular

/-! # Common compact Cartans for theta-stable parabolics -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- Restriction of the Levi inclusion to the real compact Lie algebras. -/
def realCompactInclusion : Q.levi.group.realKAlgebra →ₗ⁅ℝ⁆ R.realKAlgebra where
  toLinearMap := (Q.levi.lieInclusion.toLinearMap.comp
    Q.levi.group.realKAlgebra.toSubmodule.subtype).codRestrict R.realKAlgebra.toSubmodule fun X => by
      change Q.levi.lieInclusion X ∈ R.realKAlgebra
      rw [R.mem_realKAlgebra]
      simpa [Q.levi.dagger_eq, RealReductiveSubgroup.lieInclusion] using
        (Q.levi.group.mem_realKAlgebra.mp X.property)
  map_lie' := fun {X Y} => Subtype.ext (LieHom.map_lie Q.levi.lieInclusion X Y)

theorem realCompactInclusion_injective : Function.Injective Q.realCompactInclusion :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun Z : R.realKAlgebra =>
    ((Z : R.lieAlgebra) : A)) h))

theorem grading_commutes_iff (X : R.lieAlgebra) :
    ⁅(Q.compactGrading.choose : R.lieAlgebra), X⁆ = 0 ↔ (X : A) ∈ Q.levi.group.lieAlgebra := by
  have he : ⁅Q.gradingElement, (1 : ℂ) ⊗ₜ[ℝ] X⁆ =
      Complex.I ⊗ₜ[ℝ] ⁅(Q.compactGrading.choose : R.lieAlgebra), X⁆ := by
    rw [gradingElement, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  have hr := Q.grading_zero
  constructor
  · intro h
    have hm : (1 : ℂ) ⊗ₜ[ℝ] X ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap := by
      rw [hr, LinearMap.mem_ker, LieAlgebra.ad_apply, he, h, TensorProduct.tmul_zero]
    obtain ⟨Y, hy⟩ := hm
    change Q.levi.complexInclusion Y = _ at hy
    obtain ⟨U, V, rfl⟩ := Q.levi.group.exists_eq_one_tmul_add_I_tmul Y
    rw [map_add, RealReductiveSubgroup.complexInclusion_tmul,
      RealReductiveSubgroup.complexInclusion_tmul] at hy
    have hm := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hy
    simp only [map_add, RealReductiveGroup.complexLieAlgebraCoefficient_tmul] at hm
    change (1 : ℝ) • Q.levi.lieInclusion U + (0 : ℝ) • Q.levi.lieInclusion V = (1 : ℝ) • X at hm
    simp only [one_smul, zero_smul, add_zero] at hm
    rw [← hm]
    exact U.property
  · intro hx
    have hm : (1 : ℂ) ⊗ₜ[ℝ] X ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap :=
      ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨X, hx⟩ : Q.levi.group.lieAlgebra), rfl⟩
    rw [hr, LinearMap.mem_ker, LieAlgebra.ad_apply, he] at hm
    have h := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hm
    rw [RealReductiveGroup.complexLieAlgebraCoefficient_tmul, map_zero,
      show Complex.imLm Complex.I = 1 from rfl, one_smul] at h
    exact h

variable (T : LieSubalgebra ℝ R.realKAlgebra) (hab : IsLieAbelian T)
  (hz : Q.compactGrading.choose ∈ T)

include hab hz in
theorem exists_realCompactInclusion (Y : R.realKAlgebra) (hy : Y ∈ T) :
    ∃ X : Q.levi.group.realKAlgebra, Q.realCompactInclusion X = Y := by
  have h := (Q.grading_commutes_iff Y).mp
    (congrArg (fun Z : T => ((Z : R.realKAlgebra) : R.lieAlgebra)) (hab.trivial ⟨_, hz⟩ ⟨_, hy⟩))
  let X : Q.levi.group.lieAlgebra := ⟨Y.val, h⟩
  have hx : X ∈ Q.levi.group.realKAlgebra := by
    rw [Q.levi.group.mem_realKAlgebra, Q.levi.dagger_eq]
    exact R.mem_realKAlgebra.mp Y.property
  exact ⟨⟨X, hx⟩, rfl⟩

include hab hz in
theorem compactCartan_comap (ht : T.IsCartanSubalgebra) :
    IsLieAbelian (T.comap Q.realCompactInclusion) ∧
    (T.comap Q.realCompactInclusion).IsCartanSubalgebra := by
  let S := T.comap Q.realCompactInclusion
  have ha : IsLieAbelian S := by
    constructor
    intro X Y
    apply Subtype.ext
    apply Q.realCompactInclusion_injective
    change Q.realCompactInclusion ⁅(X : Q.levi.group.realKAlgebra), (Y : Q.levi.group.realKAlgebra)⁆ =
      Q.realCompactInclusion 0
    rw [LieHom.map_lie, map_zero]
    exact congrArg Subtype.val (hab.trivial ⟨_, X.property⟩ ⟨_, Y.property⟩)
  refine ⟨ha, inferInstanceAs (LieRing.IsNilpotent S), le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro X hx
  change Q.realCompactInclusion X ∈ T
  rw [← ht.self_normalizing]
  apply (T.mem_normalizer_iff _).mpr
  intro Y hy
  obtain ⟨Z, rfl⟩ := Q.exists_realCompactInclusion T hab hz Y hy
  rw [← LieHom.map_lie]
  exact (S.mem_normalizer_iff X).mp hx Z hy

include hab hz in
theorem map_compactComplexification (ha : IsLieAbelian (T.comap Q.realCompactInclusion)) :
    (Q.levi.group.compactComplexification (T.comap Q.realCompactInclusion) ha).map
      Q.compactLieInclusion = R.compactComplexification T hab := by
  let S := T.comap Q.realCompactInclusion
  let V := Q.levi.group.compactComplexification S ha
  let U := R.compactComplexification T hab
  have him : (Q.levi.group.complexSpan (Q.levi.group.compactRealImage S)).map
      Q.levi.complexInclusion.toLinearMap = R.complexSpan (R.compactRealImage T) := by
    unfold RealReductiveGroup.complexSpan
    rw [Submodule.map_span]
    congr 1
    ext X
    constructor
    · rintro ⟨_, ⟨_, ⟨Y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Q.levi.lieInclusion Y, ⟨Q.realCompactInclusion Y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨Y, hy, rfl⟩, rfl⟩
      obtain ⟨Z, he⟩ := Q.exists_realCompactInclusion T hab hz Y hy
      change Q.realCompactInclusion Z = (Y : R.realKAlgebra) at he
      have hZ : Z ∈ S := by
        change Q.realCompactInclusion Z ∈ T
        rw [he]
        exact hy
      refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (Z : Q.levi.group.lieAlgebra), ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩, ?_⟩
      exact congrArg (fun W : R.realKAlgebra => (1 : ℂ) ⊗ₜ[ℝ] (W : R.lieAlgebra)) he
  rw [Q.levi.group.compactComplexification_image S ha, R.compactComplexification_image T hab,
    ← Submodule.map_comp] at him
  apply LieSubalgebra.toSubmodule_injective
  apply Submodule.map_injective_of_injective (f := R.kAlgebra.toSubmodule.subtype)
    Subtype.val_injective
  change (V.toSubmodule.map Q.compactLieInclusion.toLinearMap).map R.kAlgebra.toSubmodule.subtype = _
  rw [← Submodule.map_comp]
  exact him

private theorem exists_identification (V : LieSubalgebra ℂ Q.levi.group.kAlgebra)
    (U : LieSubalgebra ℂ R.kAlgebra) (he : V.map Q.compactLieInclusion = U) :
    ∃ e : V ≃ₗ[ℂ] U, ∀ H : V, ((e H : R.kAlgebra) : R.complexLieAlgebra) =
      Q.levi.complexInclusion (H : Q.levi.group.kAlgebra) := by
  subst U
  exact ⟨(V.equivMapOfInjective Q.compactLieInclusion Q.compactLieInclusion_injective).toLinearEquiv,
    fun _ => rfl⟩

include hz in
theorem exists_compactTransfer_of_cartan (ht : T.IsCartanSubalgebra) (C : VoganCartan R)
    (hc : C.compactLie ≤ R.compactRealImage T) (ha : IsLieAbelian T) :
    Nonempty (VoganCompactTransfer Q C) := by
  let S := T.comap Q.realCompactInclusion
  obtain ⟨hs, hst⟩ := Q.compactCartan_comap T ha hz ht
  let V := Q.levi.group.compactComplexification S hs
  let U := R.compactComplexification T ha
  obtain ⟨e, he⟩ := Q.exists_identification V U (Q.map_compactComplexification T ha hz hs)
  have hd (X : U) : ∃ Y : U, compactCartanEmbedding U Y = R.complexDagger (compactCartanEmbedding U X) := by
    obtain ⟨Y, hy, h⟩ := R.compactComplexification_dagger T ha X.property
    exact ⟨⟨Y, hy⟩, h⟩
  let Z : U := ⟨_, R.compactTmul_mem_complexification T ha Complex.I _ hz⟩
  obtain ⟨H, hr, hp⟩ := exists_regular_of_grading U hd Q Z rfl
  have hC : R.complexSpan C.compactLie ≤ U.toSubmodule.map R.kAlgebra.toSubmodule.subtype := by
    rw [← R.compactComplexification_image T ha]
    exact Submodule.span_mono (Set.image_mono hc)
  exact ⟨compactTransferOfRegular e he C ⟨S, hst, Q.levi.group.compactComplexification_image S hs⟩
    (R.compactComplexification_isCartan T ha ht) hC H hr hp⟩

/-- A theta-stable parabolic admits compact transfer data for every Vogan
Cartan whose compact directions belong to its real Levi. -/
theorem exists_compactTransfer (C : VoganCartan R)
    (hc : ∀ X ∈ C.compactLie, (X : A) ∈ Q.levi.group.lieAlgebra) :
    Nonempty (VoganCompactTransfer Q C) := by
  let s := {X : R.realKAlgebra | (X : R.lieAlgebra) ∈ C.compactLie}
  have hs (X) (hx : X ∈ s) : ⁅Q.compactGrading.choose, X⁆ = 0 :=
    Subtype.ext ((Q.grading_commutes_iff X).mpr (hc X hx))
  have h : ∀ X ∈ insert Q.compactGrading.choose s, ∀ Y ∈ insert Q.compactGrading.choose s,
      ⁅X, Y⁆ = 0 := by
    rintro X (rfl | hx) Y (rfl | hy)
    · exact lie_self _
    · exact hs _ hy
    · rw [← lie_skew, hs _ hx, neg_zero]
    · exact Subtype.ext (Subtype.ext (sub_eq_zero.mpr (C.commute X hx.1 Y hy.1).eq))
  obtain ⟨T, ha, ht, hT⟩ := R.exists_compact_cartan _ h
  refine Q.exists_compactTransfer_of_cartan T (hT _ (Set.mem_insert _ _)) ht C ?_ ha
  intro X hx
  exact ⟨⟨X, hx.2⟩, hT _ (Set.mem_insert_of_mem _ hx), rfl⟩

end VoganThetaParabolic

namespace VoganCharacterData

variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}

theorem HasThetaStableData.exists_compactTransfer (h : γ.HasThetaStableData Q P δ ν) :
    Nonempty (VoganCompactTransfer Q γ.cartan) :=
  Q.exists_compactTransfer γ.cartan (fun X hx => h.2.1 X hx.1)

end VoganCharacterData
end Langlands.RealReductive
