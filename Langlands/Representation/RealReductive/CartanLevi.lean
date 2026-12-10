import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-! # The compact Cartan of the attached Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : ParabolicPair R}

namespace RealReductiveGroup

/-- Every element of the Cartan subgroup centralizes the split part of its attached
parabolic. -/
theorem cartanSubgroup_mem_leviSubgroup
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (h : R.cartanSubgroup 𝔥) : ((h : R.zeroGroup) : G) ∈ P.leviSubgroup := by
  apply P.mem_leviSubgroup.mpr
  intro H hH
  rw [hSplit] at hH
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hH
  have hFix := R.mem_cartanSubgroup.mp h.2 X hX.1
  change R.ad ((h : R.zeroGroup) : G) (X : 𝔸) = (X : 𝔸)
  rw [R.ad_apply, ← R.coe_adjoint_apply, hFix]

/-- The compact factor of the Cartan lies in the zero Levi. -/
theorem cartanCompactPart_mem_zeroLeviSubgroup
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (t : R.cartanCompactPart 𝔥) : ((t : R.zeroGroup) : G) ∈ P.zeroLeviSubgroup := by
  let tL : P.leviSubgroup := ⟨(t : R.zeroGroup), cartanSubgroup_mem_leviSubgroup hSplit ⟨t, t.2.1⟩⟩
  have ht : tL ∈ P.leviGroup.maximalCompact := by
    rw [P.leviGroup_maximalCompact]
    exact t.2.2
  exact ⟨tL.2, P.leviGroup.maximalCompact_le_zeroGroup ht⟩

end RealReductiveGroup

namespace ParabolicPair

variable (P)

/-- The ambient Lie algebra of the reductive realization of `M` is canonically
equivalent to the trace-orthogonal centralizer in the parabolic data. -/
def zeroLeviLieEquiv (hLie : ZeroLeviLieAlgebraStatement.{u, v}) :
    P.zeroLeviLieAlgebra ≃ₗ⁅ℝ⁆ P.zeroLevi.lieAlgebra := by
  let f : P.zeroLeviLieAlgebra →ₗ⁅ℝ⁆ P.zeroLevi.lieAlgebra :=
    { toFun := fun X => ⟨((X : R.lieAlgebra) : 𝔸),
        (hLie 𝔸 G R P _).mpr ⟨X.val.property, X.property⟩⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      map_lie' := fun {_ _} => Subtype.ext rfl }
  refine LieEquiv.ofBijective f ⟨?_, ?_⟩
  · intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : P.zeroLevi.lieAlgebra => (Z : 𝔸)) h
  · intro Y
    obtain ⟨hY, hYm⟩ := (hLie 𝔸 G R P (Y : 𝔸)).mp Y.2
    exact ⟨⟨⟨Y, hY⟩, hYm⟩, Subtype.ext rfl⟩

@[simp] theorem coe_zeroLeviLieEquiv (hLie : ZeroLeviLieAlgebraStatement.{u, v})
    (X : P.zeroLeviLieAlgebra) :
    ((P.zeroLeviLieEquiv hLie X : P.zeroLevi.lieAlgebra) : 𝔸) = ((X : R.lieAlgebra) : 𝔸) :=
  rfl

/-- The compact Lie algebra `𝔥 ∩ 𝔨` viewed in the reductive realization of `M`. -/
def zeroLeviCartan (hLie : ZeroLeviLieAlgebraStatement.{u, v})
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ P.zeroLevi.lieAlgebra :=
  ((𝔥 ⊓ R.realKAlgebra).comap P.zeroLeviLieAlgebra.incl).map
    (P.zeroLeviLieEquiv hLie).toLieHom

theorem zeroLeviCartan_isCompactCartan (hLie : ZeroLeviLieAlgebraStatement.{u, v})
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    P.zeroLevi.IsCompactCartan (P.zeroLeviCartan hLie 𝔥) := by
  let S := (𝔥 ⊓ R.realKAlgebra).comap P.zeroLeviLieAlgebra.incl
  let e := P.zeroLeviLieEquiv hLie
  let T := P.zeroLeviCartan hLie 𝔥
  have hS := RealReductiveGroup.isCartanSubalgebra_zeroLevi_compactPart h𝔥 P hSplit
  refine ⟨⟨(S.equivMapOfInjective e.toLieHom e.injective).nilpotent_iff_equiv_nilpotent.mp
    hS.nilpotent, le_antisymm ?_ T.le_normalizer⟩, ?_⟩
  · intro Y hY
    let X := e.symm Y
    have hX : X ∈ S.normalizer := by
      apply (S.mem_normalizer_iff X).mpr
      intro K hK
      have heK : e K ∈ T := ⟨K, hK, rfl⟩
      obtain ⟨B, hB, heB⟩ := (T.mem_normalizer_iff Y).mp hY _ heK
      have hBK : e B = e ⁅X, K⁆ := by
        rw [e.map_lie, e.apply_symm_apply]
        exact heB
      exact e.injective hBK ▸ hB
    exact ⟨X, hS.self_normalizing ▸ hX, e.apply_symm_apply Y⟩
  · rintro Y ⟨X, hX, rfl⟩
    change R.dagger ((X : R.lieAlgebra) : 𝔸) = -((X : R.lieAlgebra) : 𝔸)
    exact hX.2

/-- The Levi Cartan Lie algebra consists of exactly the vectors of `𝔥 ∩ 𝔨`
under ambient identification. -/
theorem mem_zeroLeviCartan_iff (hLie : ZeroLeviLieAlgebraStatement.{u, v})
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (Y : P.zeroLevi.lieAlgebra) :
    Y ∈ P.zeroLeviCartan hLie 𝔥 ↔
      ∃ X : 𝔥, (X : R.lieAlgebra) ∈ R.realKAlgebra ∧
        (Y : 𝔸) = ((X : R.lieAlgebra) : 𝔸) := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, hX.1⟩, hX.2, rfl⟩
  · rintro ⟨X, hX, he⟩
    let X' : P.zeroLeviLieAlgebra :=
      ⟨X, RealReductiveGroup.mem_zeroLeviLieAlgebra_of_cartan_compact h𝔥 hSplit X hX⟩
    exact ⟨X', ⟨X.2, hX⟩, Subtype.ext he.symm⟩

private theorem cartanSubgroup_mem_maximalCompact_of_compactCartan
    {L : RealReductiveGroup 𝔸 P.zeroLeviSubgroup} {B : LieSubalgebra ℝ L.lieAlgebra}
    (hB : L.IsCompactCartan B) (b : L.cartanSubgroup B) :
    ((b : L.zeroGroup) : P.zeroLeviSubgroup) ∈ L.maximalCompact := by
  obtain ⟨e, he⟩ := L.exists_cartanSubgroupPolar hB.isThetaStableCartan
  obtain ⟨⟨t, X⟩, rfl⟩ := e.surjective b
  have hX : (X : L.lieAlgebra) = 0 :=
    (Submodule.disjoint_def.mp L.isCompl_realKAlgebra_pSpace.disjoint) _
      (hB.2 X.2.1) X.2.2.1
  rw [he, hX, L.exp_zero, mul_one]
  exact t.2.2

/-- The Cartan subgroup of the compact Levi Cartan is exactly the compact factor
of the original Cartan, with its subgroup topology. -/
theorem exists_zeroLeviCartanGroup_equiv (hLie : ZeroLeviLieAlgebraStatement.{u, v})
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    ∃ e : P.zeroLevi.cartanSubgroup (P.zeroLeviCartan hLie 𝔥) ≃ₜ* R.cartanCompactPart 𝔥,
      ∀ b : P.zeroLevi.cartanSubgroup (P.zeroLeviCartan hLie 𝔥),
        (((b : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) =
        ((e b : R.zeroGroup) : G) := by
  let B := P.zeroLeviCartan hLie 𝔥
  let M := P.zeroLevi
  let H := M.cartanSubgroup B
  let T := R.cartanCompactPart 𝔥
  let i (b : H) : G := ((b : M.zeroGroup) : P.zeroLeviSubgroup)
  let j (t : T) : G := (t : R.zeroGroup)
  have hiK (b : H) : i b ∈ R.maximalCompact := by
    have h := cartanSubgroup_mem_maximalCompact_of_compactCartan P
      (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit) b
    rwa [P.zeroLevi_maximalCompact] at h
  have hiT (b : H) : (⟨i b, R.maximalCompact_le_zeroGroup (hiK b)⟩ : R.zeroGroup) ∈ T := by
    refine ⟨R.mem_cartanSubgroup.mpr ?_, hiK b⟩
    intro X hX
    obtain ⟨U, V, hU, hV, hUV⟩ :=
      RealReductiveGroup.exists_cartan_compact_add_split h𝔥 ⟨X, hX⟩
    let U' : P.zeroLeviLieAlgebra :=
      ⟨U, RealReductiveGroup.mem_zeroLeviLieAlgebra_of_cartan_compact h𝔥 hSplit U hU⟩
    let Uₘ := P.zeroLeviLieEquiv hLie U'
    have hUₘ : Uₘ ∈ B := ⟨U', ⟨U.2, hU⟩, rfl⟩
    have hFixU : R.adjoint (i b) (U : R.lieAlgebra) = U :=
      (R.adjoint_eq_self_iff_commute _ _).mpr
        ((M.adjoint_eq_self_iff_commute _ Uₘ).mp (M.mem_cartanSubgroup.mp b.2 _ hUₘ))
    have hmemV : ((V : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
      rw [hSplit]
      exact Submodule.mem_map_of_mem ⟨V.2, hV⟩
    have hFixV : R.adjoint (i b) (V : R.lieAlgebra) = V := by
      apply Subtype.ext
      rw [R.coe_adjoint_apply, ← R.ad_apply]
      exact P.mem_leviSubgroup.mp
        (((b : M.zeroGroup) : P.zeroLeviSubgroup).2.1) _ hmemV
    rw [← show (U : R.lieAlgebra) + (V : R.lieAlgebra) = X from congrArg Subtype.val hUV,
      map_add, hFixU, hFixV]
  let f : H →* T :=
    { toFun := fun b => ⟨⟨i b, R.maximalCompact_le_zeroGroup (hiK b)⟩, hiT b⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  have hsurj : Function.Surjective f := by
    intro t
    let tM : P.zeroLeviSubgroup := ⟨j t, RealReductiveGroup.cartanCompactPart_mem_zeroLeviSubgroup hSplit t⟩
    let t₀ : M.zeroGroup := ⟨tM, by
      change tM ∈ P.zeroLevi.zeroGroup
      rw [P.zeroLevi_zeroGroup_eq_top]
      trivial⟩
    have ht₀ : t₀ ∈ H := by
      apply M.mem_cartanSubgroup.mpr
      intro Y hY
      obtain ⟨X, -, he⟩ := (P.mem_zeroLeviCartan_iff hLie h𝔥 hSplit Y).mp hY
      apply (M.adjoint_eq_self_iff_commute tM Y).mpr
      change Commute (R.toUnits (j t) : 𝔸) (Y : 𝔸)
      rw [he]
      exact (R.adjoint_eq_self_iff_commute _ _).mp (R.mem_cartanSubgroup.mp t.2.1 _ X.2)
    exact ⟨⟨t₀, ht₀⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hi : Topology.IsEmbedding i :=
    Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hf : Topology.IsEmbedding f := hj.of_comp_iff.mp hi
  refine ⟨ContinuousMulEquiv.mk' (hf.toHomeomorphOfSurjective hsurj) f.map_mul, ?_⟩
  intro b
  rfl

end ParabolicPair

end Langlands.RealReductive
