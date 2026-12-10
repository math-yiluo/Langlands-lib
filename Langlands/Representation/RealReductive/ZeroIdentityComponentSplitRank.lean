import Langlands.Representation.RealReductive.CartanIdentityComponentTransport
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Split rank on the identity component of `⁰G`

Pull back a θ-stable Cartan along the projection to the Lie algebra of `⁰G`.
The central split Lie algebra lies in the resulting Cartan, and the symmetric
part of the original Cartan embeds alongside it.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (hI : R.IsInnerType)

local notation "S" => R.zeroReductive hI
local notation "U" => identityComponent (S)
local notation "e" => lieEquivToIdentityComponent (S)

/-- The projection to the Lie algebra of `⁰G` is a Lie algebra homomorphism
because the complementary split Lie algebra is central. -/
def zeroLieProjectionHom : R.lieAlgebra →ₗ⁅ℝ⁆ (S).lieAlgebra where
  toLinearMap := R.lieZeroProjection hI
  map_lie' {X Y} := by
    have hleft (V W : R.lieAlgebra) : ⁅(R.lieSplitProjection V : R.lieAlgebra), W⁆ = 0 :=
      R.lie_eq_zero_of_mem_lieSplitComponent_left (R.lieSplitProjection V).property W
    have hright (V W : R.lieAlgebra) : ⁅W, (R.lieSplitProjection V : R.lieAlgebra)⁆ = 0 := by
      rw [← lie_skew, hleft, neg_zero]
    have he : ⁅X, Y⁆ = R.zeroLieInclusion hI
        ⁅R.lieZeroProjection hI X, R.lieZeroProjection hI Y⁆ := by
      rw [(R.zeroLieInclusion hI).map_lie]
      conv_lhs => rw [← R.zeroLieInclusion_lieZeroProjection_add hI X,
        ← R.zeroLieInclusion_lieZeroProjection_add hI Y]
      simp only [LieRing.add_lie, LieRing.lie_add, hleft, hright, add_zero]
    change R.lieZeroProjection hI ⁅X, Y⁆ =
      ⁅R.lieZeroProjection hI X, R.lieZeroProjection hI Y⁆
    rw [he, R.lieZeroProjection_zeroLieInclusion]

private def identityComponentZeroLieInclusion : (U).lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  (R.zeroLieInclusion hI).comp (e).symm.toLieHom

private def identityComponentZeroLieProjection : R.lieAlgebra →ₗ⁅ℝ⁆ (U).lieAlgebra :=
  (e).toLieHom.comp (R.zeroLieProjectionHom hI)

local notation "j" => R.identityComponentZeroLieInclusion hI
local notation "p" => R.identityComponentZeroLieProjection hI

private theorem identityComponentZeroLieInclusion_injective : Function.Injective j :=
  (R.zeroLieInclusion_injective hI).comp (e).symm.injective

private theorem identityComponentZeroLieProjection_inclusion (X : (U).lieAlgebra) :
    p (j X) = X := by
  change e (R.lieZeroProjection hI (R.zeroLieInclusion hI ((e).symm X))) = X
  rw [R.lieZeroProjection_zeroLieInclusion, LieEquiv.apply_symm_apply]

private theorem identityComponentZeroLieInclusion_projection_add (X : R.lieAlgebra) :
    j (p X) + (R.lieSplitProjection X : R.lieAlgebra) = X := by
  change R.zeroLieInclusion hI ((e).symm (e (R.lieZeroProjection hI X))) +
    (R.lieSplitProjection X : R.lieAlgebra) = X
  rw [LieEquiv.symm_apply_apply, R.zeroLieInclusion_lieZeroProjection_add]

private theorem identityComponentZeroLieProjection_eq_zero {X : R.lieAlgebra}
    (hX : X ∈ R.lieSplitComponent) : p X = 0 := by
  have hSplit : (R.lieSplitProjection X : R.lieAlgebra) = X :=
    congrArg Subtype.val
      (Submodule.projectionOnto_apply_of_mem_left R.isCompl_lieSplitComponent_orthogonal hX)
  have he := R.identityComponentZeroLieInclusion_projection_add hI X
  rw [hSplit, add_eq_right] at he
  exact R.identityComponentZeroLieInclusion_injective hI (he.trans (map_zero j).symm)

private theorem identityComponentZeroLieProjection_lieCartan (X : R.lieAlgebra) :
    p (R.lieCartan X) = (U).lieCartan (p X) := by
  have hComm (Y : (U).lieAlgebra) : R.lieCartan (j Y) = j ((U).lieCartan Y) := by
    apply Subtype.ext
    change -R.dagger (Y : A) = -R.dagger (Y : A)
    rfl
  have hθ : R.lieCartan X = j ((U).lieCartan (p X)) + R.lieCartan (R.lieSplitProjection X) := by
    calc
      R.lieCartan X = R.lieCartan (j (p X) + (R.lieSplitProjection X : R.lieAlgebra)) :=
        congrArg R.lieCartan (R.identityComponentZeroLieInclusion_projection_add hI X).symm
      _ = _ := by rw [map_add, hComm]
  have hNeg : R.lieCartan (R.lieSplitProjection X) = -(R.lieSplitProjection X : R.lieAlgebra) :=
    R.mem_pSpace_iff_lieCartan.mp (R.mem_lieSplitComponent.mp (R.lieSplitProjection X).property).1
  rw [hθ, hNeg, map_add, map_neg, R.identityComponentZeroLieProjection_inclusion,
    R.identityComponentZeroLieProjection_eq_zero hI (R.lieSplitProjection X).property,
    neg_zero, add_zero]

/-- The split rank bound descends to the identity component of `⁰G`. -/
theorem hasSplitRankAtMostOne_identityComponent_zeroReductive
    (hRank : R.HasSplitRankAtMostOne) : (U).HasSplitRankAtMostOne := by
  intro k hk hkθ
  let H := k.comap p
  have hCartan : R.IsCartanSubalgebra H := by
    refine ⟨?_, ?_⟩
    · let f : H →ₗ⁅ℝ⁆ k :=
        { toFun := fun X => ⟨p X, X.property⟩
          map_add' X Y := Subtype.ext (map_add p (X : R.lieAlgebra) (Y : R.lieAlgebra))
          map_smul' c X := Subtype.ext (map_smul p c (X : R.lieAlgebra))
          map_lie' {X Y} :=
            Subtype.ext ((p).map_lie (X : R.lieAlgebra) (Y : R.lieAlgebra)) }
      let : LieRing.IsNilpotent k := hk.nilpotent
      apply LieAlgebra.nilpotent_of_nilpotent_quotient (I := f.ker)
      · intro X hX
        have hPX : p X = 0 := congrArg Subtype.val (LieHom.mem_ker.mp hX)
        have hs := R.identityComponentZeroLieInclusion_projection_add hI (X : R.lieAlgebra)
        rw [hPX, map_zero, zero_add] at hs
        change X ∈ LieModule.maxTrivSubmodule ℝ H H
        rw [LieModule.mem_maxTrivSubmodule]
        intro Y
        apply Subtype.ext
        change ⁅(Y : R.lieAlgebra), (X : R.lieAlgebra)⁆ = 0
        rw [← lie_skew, ← hs, R.lie_eq_zero_of_mem_lieSplitComponent_left
          (R.lieSplitProjection X).property, neg_zero]
      · exact f.quotKerEquivRange.nilpotent_iff_equiv_nilpotent.mpr
          (Subtype.val_injective.lieAlgebra_isNilpotent (f := f.range.incl))
    · apply le_antisymm ?_ H.le_normalizer
      intro X hX
      change p X ∈ k
      rw [← hk.self_normalizing, LieSubalgebra.mem_normalizer_iff]
      intro Y hY
      have hjY : j Y ∈ H := by
        change p (j Y) ∈ k
        rwa [R.identityComponentZeroLieProjection_inclusion]
      have hXY := (H.mem_normalizer_iff X).mp hX (j Y) hjY
      change p ⁅X, j Y⁆ ∈ k at hXY
      rwa [LieHom.map_lie, R.identityComponentZeroLieProjection_inclusion] at hXY
  have hθ : R.IsThetaStableCartan H := by
    refine ⟨hCartan, ?_⟩
    have hstable (X : R.lieAlgebra) (hX : X ∈ H) : R.lieCartan X ∈ H := by
      change p X ∈ k at hX
      change p (R.lieCartan X) ∈ k
      rw [R.identityComponentZeroLieProjection_lieCartan]
      change (U).lieCartan (p X) ∈ k.toSubmodule
      rw [← hkθ.2]
      exact ⟨p X, hX, rfl⟩
    apply le_antisymm
    · rintro _ ⟨X, hX, rfl⟩
      exact hstable X hX
    · intro X hX
      refine ⟨R.lieCartan X, hstable X hX, ?_⟩
      apply Subtype.ext
      rw [R.coe_lieCartan, R.coe_lieCartan, R.dagger.linear.map_neg,
        R.dagger.apply_apply, neg_neg]
  let b₀ := k.toSubmodule ⊓ (U).pSpace
  let b := b₀.map (j).toLinearMap
  have hDim : Module.finrank ℝ b = Module.finrank ℝ b₀ :=
    (Submodule.equivMapOfInjective (j).toLinearMap
      (R.identityComponentZeroLieInclusion_injective hI) b₀).finrank_eq.symm
  have hb : b ≤ H.toSubmodule ⊓ R.pSpace := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨hkX, hpX⟩ := hX
    refine ⟨?_, R.mem_pSpace.mpr ((U).mem_pSpace.mp hpX)⟩
    change p (j X) ∈ k
    rwa [R.identityComponentZeroLieProjection_inclusion]
  have hbZero : b ≤ R.lieZeroGroup := by
    rintro _ ⟨X, _, rfl⟩
    exact R.zeroLieInclusion_mem_lieZeroGroup hI ((e).symm X)
  have hs : R.lieSplitComponent ≤ H.toSubmodule ⊓ R.pSpace := by
    intro X hX
    refine ⟨?_, (R.mem_lieSplitComponent.mp hX).1⟩
    change p X ∈ k
    rw [R.identityComponentZeroLieProjection_eq_zero hI hX]
    exact k.zero_mem
  have hd : Disjoint b R.lieSplitComponent := by
    rw [Submodule.disjoint_def]
    intro X hX hSplit
    exact R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hI hSplit (hbZero hX)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq b R.lieSplitComponent
  rw [hd.eq_bot, finrank_bot, add_zero, hDim] at hr
  have hLe := Submodule.finrank_mono (sup_le hb hs)
  rw [hr] at hLe
  have hBound := hRank H hCartan hθ
  change Module.finrank ℝ ↥(H.toSubmodule ⊓ R.pSpace) -
    Module.finrank ℝ R.lieSplitComponent ≤ 1 at hBound
  change Module.finrank ℝ b₀ - Module.finrank ℝ (U).lieSplitComponent ≤ 1
  omega

end Langlands.RealReductive.RealReductiveGroup
