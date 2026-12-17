import Langlands.Representation.RealReductive.VoganCompactFlag
import Langlands.Representation.RealReductive.VoganLieOrthogonal
import Langlands.Representation.RealReductive.VoganLieSymmetric
import Langlands.Representation.RealReductive.CompactLieTraceCasimir
import Mathlib.LinearAlgebra.Basis.Prod

/-! # A symmetric weight basis from a compact Cartan -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open LieAlgebra Module Zuckerman
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan

/-- The negative eigenspace of the complex-linear Cartan involution. -/
def minusSpace : Submodule ℂ (L) where
  carrier := {x | θ x = -x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; rw [map_add,hx,hy,neg_add]
  smul_mem' := by intro z x hx; simp only [Set.mem_ofPred_eq] at *; rw [map_smul,hx,smul_neg]

theorem isCompl_minusSpace : IsCompl R.kAlgebra.toSubmodule (minusSpace R) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hy => ?_
    have he : x = -x := ((R.mem_kAlgebra_iff_complexLieCartan).mp hx).symm.trans hy
    have hz : (2 : ℂ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he.symm
    exact (smul_eq_zero.mp hz).resolve_left (two_ne_zero' ℂ)
  · apply codisjoint_iff.mpr
    refine top_unique fun x _ => Submodule.mem_sup.mpr
      ⟨(2 : ℂ)⁻¹ • (x + θ x),?_,(2 : ℂ)⁻¹ • (x - θ x),?_,?_⟩
    · apply R.mem_kAlgebra_iff_complexLieCartan.mpr
      rw [map_smul,map_add,R.complexLieCartan_involutive x,add_comm]
    · change θ _ = -_
      rw [map_smul,map_sub,R.complexLieCartan_involutive x,← neg_sub x,smul_neg]
    · rw [← smul_add,show x + θ x + (x - θ x) = x + x by abel,← two_smul ℂ,inv_smul_smul₀ (two_ne_zero' ℂ)]

theorem minusSpace_stable (x : R.kAlgebra) (v : L) (hv : v ∈ minusSpace R) :
    ⁅(x : L),v⁆ ∈ minusSpace R := by
  change θ v = -v at hv
  change θ _ = -_
  rw [LieEquiv.map_lie,R.mem_kAlgebra_iff_complexLieCartan.mp x.property,hv,lie_neg]

theorem bracket_minusSpace (x y : minusSpace R) : ⁅(x : L),(y : L)⁆ ∈ R.kAlgebra := by
  apply R.mem_kAlgebra_iff_complexLieCartan.mpr
  have hx : θ x = -x.val := x.property
  have hy : θ y = -y.val := y.property
  rw [LieEquiv.map_lie,hx,hy,neg_lie,lie_neg,neg_neg]

variable {R} (F : CompactFlag R)
namespace CompactFlag
local notation "ρ" => LieHom.comp (ad ℂ (L)) (R.kAlgebra.incl.comp F.H.incl)

/-- The trace pairing with the second argument adjointed, for the action
    of the compact Cartan on the full Lie algebra. -/
def tracePairing : AdjointPairing (ρ) where
  form := {
    toFun x := {
      toFun y := R.complexTraceForm x (R.complexDagger y)
      map_add' _ _ := by rw [map_add,map_add]
      map_smul' _ _ := by rw [R.complexDagger_smul,map_smul] }
    map_add' _ _ := LinearMap.ext fun _ => by simp
    map_smul' _ _ := LinearMap.ext fun _ => by simp }
  detects x hx := fun h => (R.complexTraceForm_complexDagger_re_pos hx).ne' (congrArg Complex.re h)
  adjoint t := by
    let s : F.H := ⟨-compactConj R t,F.H.neg_mem (F.bar_mem t)⟩
    have he : R.complexDagger s.val = t.val.val := by
      rw [← neg_inj,← compactConj_val]
      change ((compactConj R (-compactConj R t) : R.kAlgebra) : L) = _
      rw [map_neg,compactConj_involutive]
      rfl
    refine ⟨s,fun x y => ?_⟩
    change R.complexTraceForm ⁅t.val.val,x⁆ (R.complexDagger y) =
      R.complexTraceForm x (R.complexDagger ⁅s.val.val,y⁆)
    rw [R.complexDagger_lie,he,R.complexTraceForm_comm ⁅t.val.val,x⁆,
      R.complexTraceForm_comm x,← R.complexTraceForm_lie_cyclic]

/-- Extend the compact weight basis by simultaneous weight vectors in
    the negative eigenspace of the Cartan involution. -/
theorem exists_symmetricWeightBasis :
    Nonempty (SymmetricWeightBasis R.kAlgebra.incl F.basis (Fin (finrank ℂ (minusSpace R)))) := by
  let _ := F.split.isLieAbelian
  have hs (t : F.H) : ∀ v ∈ minusSpace R, (ρ) t v ∈ minusSpace R := minusSpace_stable R t.val
  obtain ⟨b,μ,hb⟩ := (F.tracePairing.restrict (minusSpace R) hs).exists_basis
  let e := Submodule.prodEquivOfIsCompl _ _ (isCompl_minusSpace R)
  let c := (F.basis.b.prod b).map e
  have hl (i) : c (.inl i) = R.kAlgebra.incl (F.basis.b i) := by
    unfold c
    rw [Basis.map_apply]
    change ((F.basis.b.prod b) (.inl i)).1.val + ((F.basis.b.prod b) (.inl i)).2.val = _
    rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,ZeroMemClass.coe_zero,add_zero]
    rfl
  have hr (i) : c (.inr i) = (b i).val := by
    unfold c
    rw [Basis.map_apply]
    change ((F.basis.b.prod b) (.inr i)).1.val + ((F.basis.b.prod b) (.inr i)).2.val = _
    rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,ZeroMemClass.coe_zero,zero_add]
  refine ⟨⟨F.split,c,hl,μ,?_,?_⟩⟩
  · intro t i
    rw [hr]
    exact congrArg Subtype.val (hb t i)
  · intro i j
    rw [hr,hr]
    exact ⟨⟨_,bracket_minusSpace R (b i) (b j)⟩,rfl⟩

end CompactFlag
end Langlands.RealReductive.VoganLieResolution
