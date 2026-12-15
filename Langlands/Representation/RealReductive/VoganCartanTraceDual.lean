import Langlands.Representation.RealReductive.VoganCartanRootDecomposition
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.CompactCartanRhoDominance

/-! # Trace representatives on a theta-stable Cartan -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCartan

open RealReductiveGroup
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (C : VoganCartan R)

private theorem traceOn_nondegenerate (S : Submodule ℝ R.lieAlgebra)
    (hS : ∀ X ∈ S, R.daggerLie X ∈ S) : (R.lieAlgebraTraceForm.restrict S).Nondegenerate := by
  have left (X : S) (h : ∀ Y : S, R.lieAlgebraTraceForm (X : R.lieAlgebra) Y = 0) : X = 0 := by
    apply Subtype.ext
    by_contra hn
    exact (R.lieAlgebraTraceForm_daggerLie_pos hn).ne' (h ⟨_, hS X X.2⟩)
  refine ⟨left, fun X h => left X fun Y => ?_⟩
  rw [R.lieAlgebraTraceForm_symmetric]
  exact h Y

private theorem compactLie_dagger : ∀ X ∈ C.compactLie, R.daggerLie X ∈ C.compactLie := by
  intro X hX
  rw [show R.daggerLie X = -X from Subtype.ext (R.mem_realKAlgebra.mp hX.2)]
  exact C.compactLie.neg_mem hX

private theorem splitLie_dagger : ∀ X ∈ C.splitLie, R.daggerLie X ∈ C.splitLie := by
  intro X hX
  rw [show R.daggerLie X = X from Subtype.ext (R.mem_pSpace.mp hX.2)]
  exact hX

variable (α : Module.Dual ℂ C.complexLie)

/-- Trace representative of the imaginary part on the real compact Cartan factor. -/
def compactDual : C.compactLie :=
  ((R.lieAlgebraTraceForm.restrict C.compactLie).toDual
    (traceOn_nondegenerate _ C.compactLie_dagger)).symm
      (Complex.imLm.comp ((C.restrictWeight α).comp (Submodule.inclusion inf_le_left)))

/-- Trace representative of the real part on the real split Cartan factor. -/
def splitDual : C.splitLie :=
  ((R.lieAlgebraTraceForm.restrict C.splitLie).toDual
    (traceOn_nondegenerate _ C.splitLie_dagger)).symm
      (Complex.reLm.comp ((C.restrictWeight α).comp (Submodule.inclusion inf_le_left)))

theorem trace_compactDual (X : C.compactLie) :
    R.lieAlgebraTraceForm (C.compactDual α) X = (α (C.ofReal ⟨X, X.2.1⟩)).im := by
  let f := Complex.imLm.comp ((C.restrictWeight α).comp
    (Submodule.inclusion (show C.compactLie ≤ C.lie.toSubmodule from inf_le_left)))
  exact LinearMap.congr_fun (((R.lieAlgebraTraceForm.restrict C.compactLie).toDual
    (traceOn_nondegenerate _ C.compactLie_dagger)).apply_symm_apply f) X

theorem trace_splitDual (X : C.splitLie) :
    R.lieAlgebraTraceForm (C.splitDual α) X = (α (C.ofReal ⟨X, X.2.1⟩)).re := by
  let f := Complex.reLm.comp ((C.restrictWeight α).comp
    (Submodule.inclusion (show C.splitLie ≤ C.lie.toSubmodule from inf_le_left)))
  exact LinearMap.congr_fun (((R.lieAlgebraTraceForm.restrict C.splitLie).toDual
    (traceOn_nondegenerate _ C.splitLie_dagger)).apply_symm_apply f) X

theorem trace_split_compact (X : C.splitLie) (Y : C.compactLie) :
    R.lieAlgebraTraceForm X Y = 0 := by
  rw [R.lieAlgebraTraceForm_apply]
  exact R.traceForm_eq_zero_of_dagger (R.mem_pSpace.mp X.2.2) (R.mem_realKAlgebra.mp Y.2.2)

/-- The complex trace representative for weights real on the split part and imaginary
on the compact part, in particular for roots. -/
def rootDual : C.complexLie :=
  C.ofReal ⟨C.splitDual α, (C.splitDual α).2.1⟩ +
    Complex.I • C.ofReal ⟨C.compactDual α, (C.compactDual α).2.1⟩

variable {C α}

theorem IsRoot.trace_rootDual (h : C.IsRoot α) (X : C.complexLie) :
    R.complexTraceForm (C.rootDual α) X = α X := by
  refine C.complexLie_induction (p := fun Y => R.complexTraceForm (C.rootDual α) Y = α Y)
    ?_ (by simp) (fun Y Z hY hZ => by rw [Submodule.coe_add, map_add, map_add, hY, hZ])
    (fun c Y hY => by rw [Submodule.coe_smul_of_tower, map_smul, map_smul, hY]) X
  intro Y
  obtain ⟨K,S,hK,hS,rfl⟩ := exists_cartan_compact_add_split C.thetaStable Y
  have hk : R.complexTraceForm (C.rootDual α) (C.ofReal K) = α (C.ofReal K) := by
    let k : C.compactLie := ⟨K,K.2,hK⟩
    have h₁ : R.lieAlgebraTraceForm (C.splitDual α) K = 0 := C.trace_split_compact _ k
    have h₂ : R.lieAlgebraTraceForm (C.compactDual α) K = (α (C.ofReal K)).im :=
      C.trace_compactDual α k
    have h₃ : (α (C.ofReal K)).re = 0 := h.re_eq_zero k
    simp only [rootDual, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, ofReal, complexTraceForm_tmul,
      h₁, h₂, zero_smul, zero_add, mul_one, Complex.real_smul, smul_eq_mul]
    apply Complex.ext <;> simp [ofReal] at h₃ ⊢
    exact h₃.symm
  have hs : R.complexTraceForm (C.rootDual α) (C.ofReal S) = α (C.ofReal S) := by
    let s : C.splitLie := ⟨S,S.2,hS⟩
    have h₁ : R.lieAlgebraTraceForm (C.compactDual α) S = 0 :=
      (R.lieAlgebraTraceForm_symmetric _ _).trans (C.trace_split_compact s _)
    have h₂ : R.lieAlgebraTraceForm (C.splitDual α) S = (α (C.ofReal S)).re :=
      C.trace_splitDual α s
    have h₃ : (α (C.ofReal S)).im = 0 := h.im_eq_zero s
    simp only [rootDual, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, ofReal, complexTraceForm_tmul,
      h₁, h₂, zero_smul, smul_zero, add_zero, mul_one, Complex.real_smul]
    apply Complex.ext <;> simp [ofReal] at h₃ ⊢
    exact h₃.symm
  rw [show C.ofReal (K + S) = C.ofReal K + C.ofReal S from map_add C.ofRealLinear K S,
    Submodule.coe_add, map_add, map_add, hk, hs]

theorem IsRoot.rootDual_pos (h : C.IsRoot α) : 0 < (α (C.rootDual α)).re := by
  have hn : (C.rootDual α : R.complexLieAlgebra) ≠ 0 := by
    intro he
    apply h.1
    apply LinearMap.ext
    intro X
    rw [← h.trace_rootDual X, he, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hd : R.complexDagger (C.rootDual α) = C.rootDual α := by
    have hs : R.daggerLie (C.splitDual α) = C.splitDual α :=
      Subtype.ext (R.mem_pSpace.mp (C.splitDual α).2.2)
    have hk : R.daggerLie (C.compactDual α) = -(C.compactDual α : R.lieAlgebra) :=
      Subtype.ext (R.mem_realKAlgebra.mp (C.compactDual α).2.2)
    simp only [rootDual, Submodule.coe_add, Submodule.coe_smul_of_tower, ofReal,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_add, complexDagger_tmul, map_one,
      Complex.conj_I, hs, hk, TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
  rw [← h.trace_rootDual]
  simpa only [hd] using R.complexTraceForm_complexDagger_re_pos hn

theorem IsRoot.rootDual_im (h : C.IsRoot α) : (α (C.rootDual α)).im = 0 := by
  rw [rootDual, map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.I_mul_im,
    h.im_eq_zero (C.splitDual α), h.re_eq_zero (C.compactDual α), add_zero]

open private eq_zero_of_mem_zeroRootSpace_trace_orthogonal from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance

theorem IsRoot.bracket_eq (h : C.IsRoot α) {Y Z : R.complexLieAlgebra}
    (hY : Y ∈ C.rootSpace α) (hZ : Z ∈ C.rootSpace (-α)) :
    ⁅Y,Z⁆ = R.complexTraceForm Y Z • (C.rootDual α : R.complexLieAlgebra) := by
  have h₀ : R.cartanRootSpace C.lie 0 = C.complexLie := by
    rw [← C.rootSpace_zero, C.rootSpace_eq]; rfl
  have hmem : ⁅Y,Z⁆ ∈ R.cartanRootSpace C.lie 0 := by
    rw [C.rootSpace_eq] at hY hZ
    rw [show C.restrictWeight (-α) = -(C.restrictWeight α) from rfl] at hZ
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add hY hZ
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_zeroRootSpace_trace_orthogonal R C.thetaStable.1
  · refine Submodule.sub_mem _ hmem ?_
    rw [h₀]
    exact C.complexLie.smul_mem _ (C.rootDual α).property
  · intro X
    change R.complexTraceForm _ (C.ofReal X) = 0
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      h.trace_rootDual, R.complexTraceForm_comm ⁅Y,Z⁆, ← R.complexTraceForm_lie_cyclic,
      hY (C.ofReal X), map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

theorem IsRoot.coroot_iff (h : C.IsRoot α) (X : C.complexLie) :
    C.IsCoroot α X ↔ X = (2 / α (C.rootDual α)) • C.rootDual α := by
  have hn : α (C.rootDual α) ≠ 0 := fun he => h.rootDual_pos.ne' (by rw [he]; rfl)
  constructor
  · rintro ⟨hx,Y,hY,Z,hZ,hbr⟩
    have he : X = R.complexTraceForm Y Z • C.rootDual α :=
      Subtype.ext (hbr.trans (h.bracket_eq hY hZ))
    rw [he, map_smul, smul_eq_mul] at hx
    rw [he, (eq_div_iff hn).mpr hx]
  · rintro rfl
    refine ⟨by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn], ?_⟩
    obtain ⟨Y,hY,hY₀⟩ := (C.rootSpace α).ne_bot_iff.mp h.2
    have hd := R.complexDagger_mem_neg_and_ne_zero
      (daggerLie_mem_of_isThetaStableCartan C.thetaStable) ((C.rootSpace_eq α) ▸ hY) hY₀
    have hZ : R.complexDagger Y ∈ C.rootSpace (-α) := by rw [C.rootSpace_eq]; exact hd.1
    let c := 2 / α (C.rootDual α) / R.complexTraceForm Y (R.complexDagger Y)
    refine ⟨Y,hY,c • R.complexDagger Y,(C.rootSpace (-α)).smul_mem c hZ,?_⟩
    rw [lie_smul (R := ℂ) c Y (R.complexDagger Y), h.bracket_eq hY hZ,
      smul_smul, show c * _ = _ from div_mul_cancel₀ _ hd.2, Submodule.coe_smul_of_tower]

theorem IsRoot.existsUnique_coroot (h : C.IsRoot α) : ∃! X, C.IsCoroot α X :=
  ⟨_, (h.coroot_iff _).mpr rfl, fun X hX => (h.coroot_iff X).mp hX⟩

theorem IsRoot.coroot_pos_smul (h : C.IsRoot α) {X : C.complexLie} (hX : C.IsCoroot α X) :
    ∃ c : ℝ, 0 < c ∧ X = (c : ℂ) • C.rootDual α := by
  refine ⟨2 / (α (C.rootDual α)).re, div_pos (by norm_num) h.rootDual_pos, ?_⟩
  have he : ((α (C.rootDual α)).re : ℂ) = α (C.rootDual α) :=
    Complex.ext rfl h.rootDual_im.symm
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, he, ← h.coroot_iff]
  exact hX

end Langlands.RealReductive.VoganCartan
