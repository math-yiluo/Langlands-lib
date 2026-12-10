import Langlands.Representation.Archimedean.ParabolicRootDecomposition
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.SplitRankOne

/-! # Compact zero Levi for a noncentral parabolic in split rank at most one -/

noncomputable section

open Langlands.LinearLieGroup Langlands.Shimura

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem lie_eq_zero_on_insert {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) {Z : R.lieAlgebra}
    (hZ : ∀ X ∈ a, ⁅X, Z⁆ = 0) :
    ∀ X ∈ insert Z (a : Set R.lieAlgebra), ∀ Y ∈ insert Z (a : Set R.lieAlgebra),
      ⁅X, Y⁆ = 0 := by
  intro X hX Y hY
  rcases Set.mem_insert_iff.mp hX with hXZ | hXa
  · rcases Set.mem_insert_iff.mp hY with hYZ | hYa
    · rw [hXZ, hYZ, lie_self]
    · rw [hXZ, ← lie_skew, hZ _ hYa, neg_zero]
  · rcases Set.mem_insert_iff.mp hY with hYZ | hYa
    · rw [hYZ, hZ _ hXa]
    · exact ha _ hXa _ hYa

namespace RealReductiveGroup

/-- Every abelian dagger-stable subalgebra lies in a θ-stable Cartan subalgebra. -/
theorem exists_thetaStableCartan_of_abelian_of_dagger_stable
    {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0) (hD : ∀ X ∈ a, R.daggerLie X ∈ a) :
    ∃ t : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan t ∧ a ≤ t := by
  let stable (b : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
    (∀ X ∈ b, ∀ Y ∈ b, ⁅X, Y⁆ = 0) ∧ (∀ X ∈ b, R.daggerLie X ∈ b)
  obtain ⟨b, hab, hb⟩ := exists_maximal_ge_of_wellFoundedGT stable a ⟨ha, hD⟩
  have hInv (X : R.lieAlgebra) : R.daggerLie (R.daggerLie X) = X :=
    Subtype.ext (R.dagger.apply_apply (X : 𝔸))
  have hEigen {Y : R.lieAlgebra} (hY : ∀ X ∈ b, ⁅X, Y⁆ = 0)
      (hYd : R.daggerLie Y = Y ∨ R.daggerLie Y = -Y) : Y ∈ b := by
    let s := insert Y (b : Set R.lieAlgebra)
    let c := LieSubalgebra.lieSpan ℝ R.lieAlgebra s
    have hs := lie_eq_zero_on_insert hb.1.1 hY
    have hbc : b ≤ c := fun _ hX => LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ hX)
    have hYc : Y ∈ c := LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
    have hCd : c.toSubmodule ≤ c.toSubmodule.comap R.daggerLie := by
      calc
        c.toSubmodule = Submodule.span ℝ s :=
          LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero hs
        _ ≤ c.toSubmodule.comap R.daggerLie := by
          rw [Submodule.span_le]
          intro X hX
          change R.daggerLie X ∈ c
          rcases Set.mem_insert_iff.mp hX with rfl | hX
          · rcases hYd with hd | hd
            · rw [hd]; exact hYc
            · rw [hd]; exact c.neg_mem hYc
          · exact hbc (hb.1.2 X hX)
    have hC : stable c :=
      ⟨fun X hX Y hY' => congrArg (fun T : c => (T : R.lieAlgebra))
          ((LieSubalgebra.isLieAbelian_lieSpan_iff.mpr hs).trivial ⟨X, hX⟩ ⟨Y, hY'⟩),
        fun _ hX => hCd hX⟩
    exact hb.2 hC hbc hYc
  have hCentral {Y : R.lieAlgebra} (hY : ∀ X ∈ b, ⁅X, Y⁆ = 0) : Y ∈ b := by
    have hYd (X : R.lieAlgebra) (hX : X ∈ b) : ⁅X, R.daggerLie Y⁆ = 0 := by
      have hz : ⁅R.daggerLie Y, X⁆ = 0 := by
        simpa only [R.daggerLie_lie, hInv, map_zero] using
          congrArg R.daggerLie (hY (R.daggerLie X) (hb.1.2 X hX))
      rw [← lie_skew, hz, neg_zero]
    have hp : Y + R.daggerLie Y ∈ b := hEigen
      (fun X hX => by rw [lie_add, hY X hX, hYd X hX, add_zero])
      (Or.inl (by rw [map_add, hInv, add_comm]))
    have hm : Y - R.daggerLie Y ∈ b := hEigen
      (fun X hX => by rw [lie_sub, hY X hX, hYd X hX, sub_zero])
      (Or.inr (by rw [map_sub, hInv, neg_sub]))
    have he : (1 / 2 : ℝ) • ((Y + R.daggerLie Y) + (Y - R.daggerLie Y)) = Y := by module
    exact he ▸ b.smul_mem (1 / 2 : ℝ) (b.add_mem hp hm)
  obtain ⟨t, ht, hbt⟩ := R.exists_cartan_of_abelian_of_dagger_stable hb.1.1 hb.1.2
  have htb : t ≤ b := by
    intro Y hY
    apply hCentral
    intro X hX
    exact congrArg (fun T : t => (T : R.lieAlgebra))
      ((R.isLieAbelian_of_isCartanSubalgebra ht).trivial ⟨X, hbt hX⟩ ⟨Y, hY⟩)
  have he : t = b := le_antisymm htb hbt
  subst t
  refine ⟨b, ⟨ht, le_antisymm ?_ ?_⟩, hab⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact b.neg_mem (hb.1.2 X hX)
  · intro X hX
    refine ⟨R.lieCartan X, b.neg_mem (hb.1.2 X hX), ?_⟩
    change -R.daggerLie (-R.daggerLie X) = X
    rw [map_neg, neg_neg, hInv]

end RealReductiveGroup

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The parabolic split part, viewed as an abelian subalgebra of `𝔤`. -/
def splitLiePart : LieSubalgebra ℝ R.lieAlgebra :=
  P.splitLieSubalgebra

@[simp] theorem mem_splitLiePart {X : R.lieAlgebra} :
    X ∈ P.splitLiePart ↔ (X : 𝔸) ∈ P.splitPart := Iff.rfl

theorem lieSplitComponent_le_splitLiePart : R.lieSplitComponent ≤ P.splitLiePart.toSubmodule := by
  intro X hX
  obtain ⟨hXd, hXc⟩ := R.mem_lieSplitComponent_iff_commute.mp hX
  exact P.mem_splitPart (X : 𝔸) X.property hXd fun Y hY _ => (hXc ⟨Y, hY⟩).eq

/-- If the parabolic split part strictly contains the split center in split rank at most one,
then the zero Levi lies in the maximal compact subgroup. -/
theorem zeroLeviSubgroup_le_maximalCompact_of_splitRankAtMostOne
    (hR : R.HasSplitRankAtMostOne) (hP : R.lieSplitComponent < P.splitLiePart.toSubmodule) :
    P.zeroLeviSubgroup ≤ R.maximalCompact := by
  intro g hg
  let m : P.leviSubgroup := ⟨g, hg.1⟩
  let Z : R.lieAlgebra := ⟨P.leviLog m, (P.leviLog_mem_leviLie m).1⟩
  have hZp : Z ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_leviLog m)
  have ha (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart)
      (Y : R.lieAlgebra) (hY : Y ∈ P.splitLiePart) : ⁅X, Y⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (P.commute (X : 𝔸) hX (Y : 𝔸) hY))
  have hZc (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart) : ⁅X, Z⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr ((P.leviLog_mem_leviLie m).2 (X : 𝔸) hX).symm.eq)
  let s := insert Z (P.splitLiePart : Set R.lieAlgebra)
  let a := LieSubalgebra.lieSpan ℝ R.lieAlgebra s
  have hs := lie_eq_zero_on_insert ha hZc
  have hap : a.toSubmodule ≤ R.pSpace := by
    change (↑(LieSubalgebra.lieSpan ℝ R.lieAlgebra s) : Submodule ℝ R.lieAlgebra) ≤ R.pSpace
    rw [LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero hs, Submodule.span_le]
    intro X hX
    rcases Set.mem_insert_iff.mp hX with rfl | hX
    · exact hZp
    · exact R.mem_pSpace.mpr (P.dagger_eq (X : 𝔸) hX)
  have hAbel : IsLieAbelian a := LieSubalgebra.isLieAbelian_lieSpan_iff.mpr hs
  have haD (X : R.lieAlgebra) (hX : X ∈ a) : R.daggerLie X ∈ a :=
    (show R.daggerLie X = X from Subtype.ext (R.mem_pSpace.mp (hap hX))).symm ▸ hX
  obtain ⟨t, ht, hat⟩ := RealReductiveGroup.exists_thetaStableCartan_of_abelian_of_dagger_stable
    (fun X hX Y hY => congrArg (fun T : a => (T : R.lieAlgebra))
      (hAbel.trivial ⟨X, hX⟩ ⟨Y, hY⟩)) haD
  let tP := t.toSubmodule ⊓ R.pSpace
  have hatP : a.toSubmodule ≤ tP := fun _ hX => ⟨hat hX, hap hX⟩
  have hPart : P.splitLiePart.toSubmodule ≤ tP := fun _ hX =>
    hatP (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ hX))
  have hRank : Module.finrank ℝ tP - Module.finrank ℝ R.lieSplitComponent ≤ 1 :=
    hR t ht.1 ht
  have hDim := Submodule.finrank_lt_finrank_of_lt hP
  have hEq : P.splitLiePart.toSubmodule = tP :=
    Submodule.eq_of_le_of_finrank_le hPart (by omega)
  have hZa : Z ∈ P.splitLiePart.toSubmodule := by
    rw [hEq]
    exact hatP (LieSubalgebra.subset_lieSpan (Set.mem_insert _ _))
  have hL : P.leviLog m = 0 := by
    have hs := congrArg Subtype.val (P.splitCoord_of_mem (m := m) hg)
    change P.splitProj (P.leviLog m) = 0 at hs
    rwa [P.splitProj_of_mem (show P.leviLog m ∈ P.splitPart from hZa)] at hs
  have hz : P.leviLogLie m = 0 := Subtype.ext hL
  simpa only [hz, P.leviExp_zero, inv_one, mul_one] using P.mul_leviExp_inv_mem_maximalCompact m

/-- The zero Levi of a noncentral parabolic in split rank at most one is compact. -/
theorem isCompact_zeroLeviSubgroup_of_splitRankAtMostOne
    (hR : R.HasSplitRankAtMostOne) (hP : R.lieSplitComponent < P.splitLiePart.toSubmodule) :
    IsCompact (P.zeroLeviSubgroup : Set G) := by
  let := R.t2Space
  have hset : (P.zeroLeviSubgroup : Set G) =
      Subtype.val '' {z : P.leviSubgroup | P.splitCoord z = 0} := by
    ext g
    constructor
    · intro hg
      exact ⟨⟨g, hg.1⟩, P.splitCoord_of_mem hg, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      have hz := P.mul_splitPartExp_inv_mem m
      change P.splitCoord m = 0 at hm
      rwa [hm, P.splitPartExp_zero, inv_one, mul_one] at hz
  have hClosed : IsClosed (P.zeroLeviSubgroup : Set G) := by
    rw [hset]
    exact P.isClosed_leviSubgroup.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_eq P.continuous_splitCoord continuous_const)
  exact R.isCompact_maximalCompact.of_isClosed_subset hClosed
    (P.zeroLeviSubgroup_le_maximalCompact_of_splitRankAtMostOne hR hP)

end ParabolicPair

end Langlands.RealReductive
