import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanRealRootDescent
import Langlands.Representation.RealReductive.CayleyWallSingularityTest
import Langlands.Representation.RealReductive.ParabolicCartanSum
import Langlands.Representation.RealReductive.RealCartanInverseCayleySplit

/-! # The rank-one Cartan construction for a cuspidal parabolic -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Compactness of a θ-stable Cartan is equivalent to vanishing of its entire
split part, including any split center. -/
theorem RealReductiveGroup.IsThetaStableCartan.isCompactCartan_iff_inf_pSpace_eq_bot
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsThetaStableCartan h) :
    R.IsCompactCartan h ↔ h.toSubmodule ⊓ R.pSpace = ⊥ := by
  constructor
  · exact fun hk => eq_bot_iff.mpr fun X hX =>
      Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint X (hk.2 hX.1) hX.2
  · intro hz
    refine ⟨hh.1, fun X hX => ?_⟩
    obtain ⟨K,Y,hK,hY,he⟩ := exists_cartan_compact_add_split hh ⟨X,hX⟩
    have hy : (Y : R.lieAlgebra) ∈ h.toSubmodule ⊓ R.pSpace := ⟨Y.property,hY⟩
    rw [hz, Submodule.mem_bot] at hy
    rw [show Y = 0 from Subtype.ext hy, add_zero] at he
    rwa [he] at hK

namespace ParabolicPair
variable (Q : ParabolicPair R)

/-- Cuspidality gives a compact Cartan in the reductive realization of the zero Levi. -/
theorem zeroLevi_hasCompactCartan_of_isCuspidal (hc : Q.IsCuspidal) :
    Q.zeroLevi.HasCompactCartan := by
  obtain ⟨T,hT,hK⟩ := hc
  let e := Q.zeroLeviLieAlgebraEquiv
  refine ⟨T.map e.toLieHom, LieSubalgebra.isCartanSubalgebra_map e T, ?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact Q.zeroLevi.mem_realKAlgebra.mpr (R.mem_realKAlgebra.mp (hK X hX))

/-- A cuspidal parabolic is attached to the full split part of some θ-stable Cartan. -/
theorem exists_thetaStableCartan_splitPart (hc : Q.IsCuspidal) :
    ∃ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h ∧
      Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype := by
  obtain ⟨T,hT⟩ := Q.zeroLevi_hasCompactCartan_of_isCuspidal hc
  obtain ⟨h,e,hh,he⟩ := Q.exists_cartan_sum RealReductive.zeroLeviLieAlgebra T
    (IsCompactCartan.isThetaStableCartan Q.zeroLevi hT)
  let i := Q.zeroLeviInclusion RealReductive.zeroLeviLieAlgebra
  let j : Q.splitPart →ₗ[ℝ] R.lieAlgebra := Submodule.inclusion Q.splitPart_le
  have hadd (a : Q.splitPart) (t : T) : (e (a,t) : R.lieAlgebra) = j a + i t :=
    Subtype.ext (he a t)
  have hp (a : Q.splitPart) : j a ∈ R.pSpace := R.mem_pSpace.mpr (Q.dagger_eq a a.2)
  have hk (t : T) : i t ∈ R.realKAlgebra :=
    R.mem_realKAlgebra.mpr (Q.zeroLevi.mem_realKAlgebra.mp (hT.2 t.2))
  have hθ (a : Q.splitPart) (t : T) : R.lieCartan (e (a,t)) = (e (-a,t) : R.lieAlgebra) := by
    rw [hadd, map_add, R.mem_pSpace_iff_lieCartan.mp (hp a),
      R.mem_realKAlgebra_iff_lieCartan.mp (hk t), hadd, map_neg]
  refine ⟨h, ⟨hh, le_antisymm ?_ ?_⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨X,hX,rfl⟩
    obtain ⟨⟨a,t⟩,heq⟩ := e.surjective ⟨X,hX⟩
    rw [← show (e (a,t) : R.lieAlgebra) = X from congrArg Subtype.val heq, hθ]
    exact (e (-a,t)).property
  · intro X hX
    obtain ⟨⟨a,t⟩,heq⟩ := e.surjective ⟨X,hX⟩
    refine ⟨_,(e (-a,t)).property,?_⟩
    rw [hθ, neg_neg]
    exact congrArg Subtype.val heq
  · intro X hX
    let a : Q.splitPart := ⟨X,hX⟩
    have ha := (e (a,0)).property
    rw [hadd, show ((0 : T) : Q.zeroLevi.lieAlgebra) = 0 from rfl, map_zero, add_zero] at ha
    exact ⟨j a,⟨ha,hp a⟩,rfl⟩
  · rintro _ ⟨X,⟨hX,hpX⟩,rfl⟩
    obtain ⟨⟨a,t⟩,heq⟩ := e.surjective ⟨X,hX⟩
    have hXt : X = j a + i t := (congrArg Subtype.val heq).symm.trans (hadd a t)
    have hit : i t ∈ R.pSpace := by
      rw [← add_sub_cancel_left (j a) (i t), ← hXt]
      exact R.pSpace.sub_mem hpX (hp a)
    have hz := Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint _ (hk t) hit
    rw [hXt, hz, add_zero]
    exact a.property

/-- A Cartan attached to `Q` with a real root triple for which a single
inverse Cayley transform gives a compact Cartan. -/
structure RankOneCayleyChart where
  h : LieSubalgebra ℝ R.lieAlgebra
  hh : R.IsThetaStableCartan h
  α : h →ₗ[ℝ] ℂ
  hα : R.IsRealCartanRoot h α
  C : R.RealCartanRootTriple h α
  ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)
  hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype

/-- The geometric hypotheses for a single inverse Cayley transform are precisely
cuspidality, one split dimension and an ambient compact Cartan. -/
theorem nonempty_rankOneCayleyChart_iff : Nonempty Q.RankOneCayleyChart ↔
    Q.IsCuspidal ∧ Module.finrank ℝ Q.splitPart = 1 ∧ R.HasCompactCartan := by
  constructor
  · rintro ⟨⟨h,hh,α,hα,C,ht,hQ⟩⟩
    refine ⟨Q.isCuspidal_of_hasCompactCartan
      ⟨_,Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hQ⟩, ?_, ⟨_,ht⟩⟩
    have hk := C.isThetaStableCartan_inverseCayleyCartan hh
    rw [hQ, Submodule.finrank_map_subtype_eq]
    refine (C.finrank_inverseCayleyCartan_splitPart hh).symm.trans ?_
    rw [hk.isCompactCartan_iff_inf_pSpace_eq_bot.mp ht, finrank_bot]
  · rintro ⟨hc,hr,b,hb⟩
    obtain ⟨h,hh,hQ⟩ := Q.exists_thetaStableCartan_splitPart hc
    rw [hQ, Submodule.finrank_map_subtype_eq] at hr
    have hn : ¬ R.IsCompactCartan h := by
      intro hk
      rw [hh.isCompactCartan_iff_inf_pSpace_eq_bot.mp hk, finrank_bot] at hr
      contradiction
    obtain ⟨α,hα⟩ := R.exists_realCartanRoot_of_not_compact hb hh hn
    obtain ⟨C⟩ := R.nonempty_realCartanRootTriple hh hα
    refine ⟨⟨h,hh,α,hα,C,?_,hQ⟩⟩
    apply (C.isThetaStableCartan_inverseCayleyCartan hh).isCompactCartan_iff_inf_pSpace_eq_bot.mpr
    apply Submodule.finrank_eq_zero.mp
    exact Nat.add_right_cancel ((C.finrank_inverseCayleyCartan_splitPart hh).trans hr)

end ParabolicPair
end Langlands.RealReductive
