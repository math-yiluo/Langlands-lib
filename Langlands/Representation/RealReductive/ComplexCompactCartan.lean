import Langlands.Representation.RealReductive.ComplexCompactProduct
import Langlands.Representation.RealReductive.VoganCompactFlag
import Langlands.Algebra.HarishChandra.SplitCartanReductive
import Langlands.Representation.RealReductive.DiagonalParameter

/-! # Compact Cartans from stable Cartans of complex groups -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup.CompatibleComplexStructure
open Langlands.Algebra.HarishChandra LieModule VoganLieResolution
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (C : R.CompatibleComplexStructure)

local notation "L" => R.complexLieAlgebra
local notation "Q" => R.kAlgebra
variable {K : LieSubalgebra ℂ R.complexLieAlgebra} (hK : IsSplitCartan K)
  (hθ : ∀ x ∈ K, R.complexLieCartan x ∈ K)
local notation "H" => K.comap R.kAlgebra.incl

include hK in
theorem swap_mem {x : L} (hx : x ∈ K) : C.swap x ∈ K := by
  change C.swap x ∈ K.toSubmodule
  rw [← hK.weightSpace_zero]
  change C.swap x ∈ LieModule.weightSpace L (0 : K → ℂ)
  rw [LieModule.mem_weightSpace]
  intro y
  change ⁅y.val,C.swap x⁆ = (0 : ℂ) • C.swap x
  have h : ⁅y.val,x⁆ = 0 := congrArg (fun k : K => k.val) (hK.isLieAbelian.trivial y ⟨x,hx⟩)
  rw [C.lie_swap, h, map_zero, zero_smul]

include hK hθ in
theorem exists_compact_add_swap {x : L} (hx : x ∈ K) :
    ∃ a b : H, x = a.val.val + C.swap b.val.val := by
  let u : Q := ⟨x + R.complexLieCartan x, R.mem_kAlgebra_iff_complexLieCartan.mpr (by
    rw [map_add, R.complexLieCartan_involutive, add_comm])⟩
  let v : Q := ⟨C.swap (x - R.complexLieCartan x), R.mem_kAlgebra_iff_complexLieCartan.mpr (by
    rw [C.cartan_swap, map_sub, R.complexLieCartan_involutive, ← map_neg, neg_sub])⟩
  let a : H := ⟨u, K.add_mem hx (hθ x hx)⟩
  let b : H := ⟨v, C.swap_mem hK (K.sub_mem hx (hθ x hx))⟩
  refine ⟨(2 : ℂ)⁻¹ • a, (2 : ℂ)⁻¹ • b, ?_⟩
  change x = (2 : ℂ)⁻¹ • (x + R.complexLieCartan x) +
    C.swap ((2 : ℂ)⁻¹ • C.swap (x - R.complexLieCartan x))
  rw [map_smul, C.swap_swap]
  module

include C hK hθ in
theorem compact_isSplitCartan : IsSplitCartan H := by
  let _ := R.hasCentralRadical_kAlgebra
  apply splitCartanOfReductive _ H
  have hab : IsLieAbelian H := by
    constructor
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun k : K => k.val) (hK.isLieAbelian.trivial ⟨x.val.val,x.2⟩ ⟨y.val.val,y.2⟩)
  refine ⟨inferInstance, le_antisymm ?_ (H).le_normalizer⟩
  intro v hv
  change v.val ∈ K
  rw [← hK.isCartanSubalgebra.self_normalizing, K.mem_normalizer_iff']
  intro x hx
  obtain ⟨a,b,rfl⟩ := C.exists_compact_add_swap hK hθ hx
  rw [add_lie, C.swap_lie]
  exact K.add_mem (((H).mem_normalizer_iff' v).mp hv a a.2)
    (C.swap_mem hK (((H).mem_normalizer_iff' v).mp hv b b.2))

include hK hθ in
private theorem productEquiv_mem (x : K) :
    (C.productEquiv x.val).1 ∈ H ∧ (C.productEquiv x.val).2 ∈ H := by
  obtain ⟨a,b,he⟩ := C.exists_compact_add_swap hK hθ x.property
  rw [he, map_add, C.productEquiv_diag, C.productEquiv_anti]
  exact ⟨(H).add_mem a.2 b.2, (H).add_mem a.2 ((H).neg_mem b.2)⟩

private def coords : K →ₗ[ℂ] H × H where
  toFun x := (⟨_, (C.productEquiv_mem hK hθ x).1⟩, ⟨_, (C.productEquiv_mem hK hθ x).2⟩)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · change (C.productEquiv (x.val + y.val)).1 = _
      rw [map_add]; rfl
    · change (C.productEquiv (x.val + y.val)).2 = _
      rw [map_add]; rfl
  map_smul' t x := by
    apply Prod.ext <;> apply Subtype.ext
    · change (C.productEquiv (t • x.val)).1 = _
      rw [map_smul]; rfl
    · change (C.productEquiv (t • x.val)).2 = _
      rw [map_smul]; rfl

private theorem coords_bijective : Function.Bijective (C.coords hK hθ) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply C.productEquiv.injective
    exact Prod.ext (congrArg (fun p : H × H => p.1.val) he)
      (congrArg (fun p : H × H => p.2.val) he)
  · rintro ⟨x,y⟩
    have hm : C.productEquiv.symm (x.val,y.val) ∈ K := by
      change (2 : ℂ)⁻¹ • (x.val.val + y.val.val + C.swap (x.val.val - y.val.val)) ∈ K
      exact K.smul_mem _ (K.add_mem (K.add_mem x.2 y.2) (C.swap_mem hK (K.sub_mem x.2 y.2)))
    refine ⟨⟨_,hm⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact congrArg Prod.fst (C.productEquiv.apply_symm_apply (x.val,y.val))
    · exact congrArg Prod.snd (C.productEquiv.apply_symm_apply (x.val,y.val))

/-- Restrict the product equivalence to a Cartan stable under the Cartan involution. -/
def diagonalCartan : DiagonalCartan R.kAlgebra.incl H K where
  E := C.productEquiv
  T := LinearEquiv.ofBijective (C.coords hK hθ) (C.coords_bijective hK hθ)
  diag := C.productEquiv_diag
  cartan _ := rfl

theorem diagonalCartan_anti (t : H) :
    ((C.diagonalCartan hK hθ).T.symm (t,-t)).val = C.swap t.val.val := by
  let P := C.diagonalCartan hK hθ
  apply P.E.injective
  change P.E (P.T.symm (t,-t)).val = P.E (C.swap t.val.val)
  rw [P.cartan, P.T.apply_symm_apply]
  exact (C.productEquiv_anti t.val).symm

end Langlands.RealReductive.RealReductiveGroup.CompatibleComplexStructure
