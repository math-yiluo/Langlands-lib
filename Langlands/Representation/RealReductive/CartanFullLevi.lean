import Langlands.Representation.RealReductive.CartanLevi
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # The attaching Cartan in the full Levi subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The attaching Cartan viewed in the Levi centralizer. -/
def leviCartan (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ P.leviGroup.lieAlgebra :=
  𝔥.comap P.leviLieInclusion

variable (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include h𝔥 hSplit

theorem cartan_mem_leviGroup_lieAlgebra (X : 𝔥) :
    ((X : R.lieAlgebra) : 𝔸) ∈ P.leviGroup.lieAlgebra := by
  apply P.mem_leviGroup_lieAlgebra.mpr
  refine P.mem_leviLie.mpr ⟨X.val.property, fun H hH => ?_⟩
  rw [hSplit] at hH
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hH
  exact R.commute_of_mem_thetaStableCartan h𝔥 X.2 hY.1

/-- Every Cartan vector has a lift to the full Levi with the same ambient value. -/
def toLeviCartan (X : 𝔥) : P.leviCartan 𝔥 :=
  ⟨⟨X, P.cartan_mem_leviGroup_lieAlgebra h𝔥 hSplit X⟩, X.2⟩

/-- The split part of the attaching Cartan is central in the full Levi. -/
theorem leviCartan_isElliptic : P.leviGroup.IsEllipticCartan (P.leviCartan 𝔥) := by
  let L := P.leviGroup
  let B := P.leviCartan 𝔥
  have hB (X : L.lieAlgebra) : X ∈ B ↔ P.leviLieInclusion X ∈ 𝔥 := Iff.rfl
  let : IsLieAbelian B := ⟨fun X Y => by
    apply Subtype.ext
    apply Subtype.ext
    change (X.val : 𝔸) * (Y.val : 𝔸) - (Y.val : 𝔸) * (X.val : 𝔸) = 0
    exact sub_eq_zero.mpr (R.commute_of_mem_thetaStableCartan h𝔥
      ((hB X).mp X.2) ((hB Y).mp Y.2)).eq⟩
  refine ⟨⟨⟨inferInstance, le_antisymm ?_ B.le_normalizer⟩, ?_⟩, ?_⟩
  · intro X hX
    apply (hB X).mpr
    rw [← h𝔥.1.self_normalizing]
    apply (𝔥.mem_normalizer_iff _).mpr
    intro Y hY
    let YL := P.toLeviCartan h𝔥 hSplit ⟨Y, hY⟩
    exact (hB ⁅X, (YL : L.lieAlgebra)⁆).mp ((B.mem_normalizer_iff X).mp hX _ YL.2)
  · change B.toSubmodule.map L.lieCartan = B.toSubmodule
    have hmap (X : L.lieAlgebra) :
        P.leviLieInclusion (L.lieCartan X) = R.lieCartan (P.leviLieInclusion X) :=
      Subtype.ext rfl
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      apply (hB _).mpr
      rw [hmap]
      have hY' := Submodule.mem_map_of_mem (f := R.lieCartan) ((hB Y).mp hY)
      rwa [h𝔥.2] at hY'
    · intro hX
      have hX' : P.leviLieInclusion X ∈ 𝔥.toSubmodule.map R.lieCartan :=
        h𝔥.2.symm ▸ (hB X).mp hX
      obtain ⟨Y, hY, he⟩ := Submodule.mem_map.mp hX'
      let YL := P.toLeviCartan h𝔥 hSplit ⟨Y, hY⟩
      exact ⟨YL, YL.2, Subtype.ext (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) he)⟩
  · have hEq : B.toSubmodule ⊓ L.pSpace = L.lieSplitComponent := by
      ext X
      rw [Submodule.mem_inf, P.mem_leviGroup_lieSplitComponent]
      constructor
      · rintro ⟨hXB, hXp⟩
        rw [hSplit]
        exact Submodule.mem_map.mpr ⟨P.leviLieInclusion X,
          ⟨(hB X).mp hXB, R.mem_pSpace.mpr (L.mem_pSpace.mp hXp)⟩, rfl⟩
      · intro hX
        rw [hSplit] at hX
        obtain ⟨Y, hY, he⟩ := Submodule.mem_map.mp hX
        have he' : Y = P.leviLieInclusion X := Subtype.ext he
        rw [he'] at hY
        exact ⟨hY.1, L.mem_pSpace.mpr (R.mem_pSpace.mp hY.2)⟩
    change Module.finrank ℝ ↥(B.toSubmodule ⊓ L.pSpace) - Module.finrank ℝ L.lieSplitComponent = 0
    rw [hEq, Nat.sub_self]

omit h𝔥 hSplit

/-- The zero group of the full Levi is the subgroup `M` with its inherited topology. -/
def leviZeroGroupEquiv : P.leviGroup.zeroGroup ≃ₜ* P.zeroLeviSubgroup where
  toFun m := ⟨m, ⟨m.val.property, m.property⟩⟩
  invFun m := ⟨⟨m, m.property.1⟩, m.property.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The zero slices of `MA` and of `M` agree under their maps into the ambient group. -/
def leviZeroSliceEquiv : P.leviGroup.zeroGroup ≃ₜ* P.zeroLevi.zeroGroup := by
  have hm (m : P.zeroLeviSubgroup) : m ∈ P.zeroLevi.zeroGroup := by
    rw [P.zeroLevi_zeroGroup_eq_top]
    exact Subgroup.mem_top m
  exact
    { toFun := fun m => ⟨P.leviZeroGroupEquiv m, hm _⟩
      invFun := fun m => P.leviZeroGroupEquiv.symm m
      left_inv := fun _ => P.leviZeroGroupEquiv.symm_apply_apply _
      right_inv := fun m => Subtype.ext (P.leviZeroGroupEquiv.apply_symm_apply m.val)
      map_mul' := fun _ _ => Subtype.ext (map_mul P.leviZeroGroupEquiv _ _)
      continuous_toFun := P.leviZeroGroupEquiv.continuous.subtype_mk _
      continuous_invFun := P.leviZeroGroupEquiv.symm.continuous.comp continuous_subtype_val }

variable (hLie : ZeroLeviLieAlgebraStatement.{u, v})

include h𝔥 hSplit in
theorem leviZeroSliceEquiv_mem_cartanSubgroup (z : P.leviGroup.zeroGroup) :
    P.leviZeroSliceEquiv z ∈ P.zeroLevi.cartanSubgroup (P.zeroLeviCartan hLie 𝔥) ↔
      z ∈ P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) := by
  let L := P.leviGroup
  let M := P.zeroLevi
  let zM := P.leviZeroSliceEquiv z
  constructor
  · intro hz
    rw [L.mem_cartanSubgroup]
    intro Y hY
    apply (L.adjoint_eq_self_iff_commute _ _).mpr
    obtain ⟨K, A, hK, hA, he⟩ :=
      exists_cartan_compact_add_split h𝔥 ⟨P.leviLieInclusion Y, hY⟩
    let K₀ := P.zeroLeviLieEquiv hLie ⟨K, mem_zeroLeviLieAlgebra_of_cartan_compact h𝔥 hSplit K hK⟩
    have hK₀ : K₀ ∈ P.zeroLeviCartan hLie 𝔥 := ⟨_, ⟨K.2, hK⟩, rfl⟩
    have hk := (M.adjoint_eq_self_iff_commute _ K₀).mp (M.mem_cartanSubgroup.mp hz _ hK₀)
    rw [P.zeroLevi_toUnits_apply, P.coe_zeroLeviLieEquiv] at hk
    have haMem : ((A : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
      rw [hSplit]
      exact Submodule.mem_map.mpr ⟨A, ⟨A.2, hA⟩, rfl⟩
    have ha : Commute (R.toUnits (z : G) : 𝔸) ((A : R.lieAlgebra) : 𝔸) := by
      apply (R.adjoint_eq_self_iff_commute _ (A : R.lieAlgebra)).mp
      apply Subtype.ext
      rw [R.coe_adjoint_apply, ← R.ad_apply]
      exact P.mem_leviSubgroup.mp z.val.property _ haMem
    change Commute (R.toUnits (z : G) : 𝔸) (Y : 𝔸)
    rw [← show ((K : R.lieAlgebra) : 𝔸) + ((A : R.lieAlgebra) : 𝔸) = (Y : 𝔸)
      from congrArg (fun X : 𝔥 => ((X : R.lieAlgebra) : 𝔸)) he]
    exact hk.add_right ha
  · intro hz
    rw [M.mem_cartanSubgroup]
    intro Y hY
    obtain ⟨X, _, he⟩ := (P.mem_zeroLeviCartan_iff hLie h𝔥 hSplit Y).mp hY
    let XL := P.toLeviCartan h𝔥 hSplit X
    have hX := (L.adjoint_eq_self_iff_commute _ _).mp (L.mem_cartanSubgroup.mp hz _ XL.2)
    apply (M.adjoint_eq_self_iff_commute _ _).mpr
    change Commute (R.toUnits (zM : G) : 𝔸) (Y : 𝔸)
    rw [he]
    exact hX

/-- The two Levi Cartans have the same centralizer on the zero slice. -/
def leviCartanGroupEquiv :
    P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) ≃ₜ*
      P.zeroLevi.cartanSubgroup (P.zeroLeviCartan hLie 𝔥) := by
  let e := P.leviZeroSliceEquiv
  have h (z : P.leviGroup.zeroGroup) := P.leviZeroSliceEquiv_mem_cartanSubgroup h𝔥 hSplit hLie z
  refine
    { toFun := fun z => ⟨e z, (h z).mpr z.2⟩
      invFun := fun m => ⟨e.symm m, (h (e.symm m)).mp (by rw [e.apply_symm_apply]; exact m.2)⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

end Langlands.RealReductive.ParabolicPair
