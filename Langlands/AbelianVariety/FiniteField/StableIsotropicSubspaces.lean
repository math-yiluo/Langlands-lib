import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Invariant isotropic subspaces of a split similitude -/

noncomputable section

open Function LinearMap Module Submodule
open LinearMap (BilinForm)

namespace Langlands.AbelianVariety

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {a : End F V} {B : BilinForm F V}

private theorem orthogonal_invariant {q : F} (hq : q ≠ 0) (hB : B.Nondegenerate)
    (hscale : ∀ x y, B (a x) (a y) = q * B x y)
    {W : Submodule F V} (hW : W ∈ a.invtSubmodule) : B.orthogonal W ∈ a.invtSubmodule := by
  have ha : Injective a := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hB.1 x
    intro y
    have h := hscale x y
    rw [LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hq
  let aW := a.restrict (End.mem_invtSubmodule_iff_forall_mem_of_mem a |>.mp hW)
  have hsurj : Surjective aW := LinearMap.surjective_of_injective fun x y h =>
    Subtype.ext (ha (congrArg Subtype.val h))
  intro x hx w hw
  obtain ⟨y, hy⟩ := hsurj ⟨w, hw⟩
  have hwy : a (y : V) = w := congrArg Subtype.val hy
  rw [← hwy, hscale, BilinForm.mem_orthogonal_iff.mp hx y y.property, mul_zero]

omit [Module.Finite F V] in
private theorem sup_span_isotropic {W : Submodule F V} (hB : B.IsAlt)
    (hW : W ≤ B.orthogonal W) {x : V} (hx : x ∈ B.orthogonal W) :
    W ⊔ F ∙ x ≤ B.orthogonal (W ⊔ F ∙ x) := by
  intro v hv w hw
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  have h₀ : B w₀ v₀ = 0 := hW hv₀ w₀ hw₀
  have h₁ : B w₀ x = 0 := hx w₀ hw₀
  have h₂ : B x v₀ = 0 := hB.isRefl _ _ (hx v₀ hv₀)
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h₀, h₁, h₂, hB.self_eq_zero]

omit [Module.Finite F V] in
private theorem span_invariant_of_mem_eigenspace {μ : F} {x : V} (hx : x ∈ a.eigenspace μ) :
    F ∙ x ∈ a.invtSubmodule := by
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change a (c • x) ∈ F ∙ x
  rw [map_smul, End.mem_eigenspace_iff.mp hx]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))

private theorem exists_eigenvector_outside (hsplit : ⨆ μ, a.eigenspace μ = ⊤)
    {C D : Submodule F V} (hC : C ∈ a.invtSubmodule) (hCD : ¬ C ≤ D) :
    ∃ (μ : F) (x : V), x ∈ C ∧ x ∈ a.eigenspace μ ∧ x ∉ D := by
  classical
  have hdecomp : C = ⨆ μ, C ⊓ a.eigenspace μ := by
    simpa only [End.genEigenspace_one] using
      Submodule.eq_iSup_inf_genEigenspace 1
        (End.mem_invtSubmodule_iff_forall_mem_of_mem a |>.mp hC)
        (by simpa only [End.genEigenspace_one] using hsplit)
  by_contra! h
  apply hCD
  conv_lhs => rw [hdecomp]
  exact iSup_le fun μ x hx => h μ x hx.1 hx.2

private theorem finrank_le_of_isotropic (g : ℕ) (hg : finrank F V = 2 * g)
    (hB : B.Nondegenerate) {W : Submodule F V} (hW : W ≤ B.orthogonal W) :
    finrank F W ≤ g := by
  have hr := Submodule.finrank_mono hW
  rw [BilinForm.finrank_orthogonal hB, hg] at hr
  omega

private theorem exists_isotropic_extensions (g : ℕ) (hg : finrank F V = 2 * g)
    (hB : B.IsAlt) (hn : B.Nondegenerate)
    {q : F} (hq : q ≠ 0) (hscale : ∀ x y, B (a x) (a y) = q * B x y)
    (ha : a.IsSemisimple) (hsplit : ⨆ μ, a.eigenspace μ = ⊤)
    {W : Submodule F V} (hWa : W ∈ a.invtSubmodule) (hW : W ≤ B.orthogonal W)
    (hr : finrank F W < g) :
    ∃ U₁ U₂ : Submodule F V, W < U₁ ∧ W < U₂ ∧ U₁ ⊓ U₂ = W ∧
      U₁ ∈ a.invtSubmodule ∧ U₂ ∈ a.invtSubmodule ∧
      U₁ ≤ B.orthogonal U₁ ∧ U₂ ≤ B.orthogonal U₂ := by
  have hPa : B.orthogonal W ∈ a.invtSubmodule := orthogonal_invariant hq hn hscale hWa
  obtain ⟨C, hCP, hCa, hdisj, hsup⟩ :=
    (End.isSemisimple_restrict_iff (B.orthogonal W) hPa).mp (ha.restrict hPa) W hWa hW
  have hCdim : 2 ≤ finrank F C := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W C
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, BilinForm.finrank_orthogonal hn, hg] at h
    omega
  have hCbot : ¬ C ≤ ⊥ := by
    intro h
    have h' := Submodule.finrank_mono h
    rw [finrank_bot] at h'
    omega
  obtain ⟨μ, x, hxC, hxμ, hx⟩ := exists_eigenvector_outside hsplit hCa hCbot
  have hx₀ : x ≠ 0 := fun h => hx ((Submodule.mem_bot F).mpr h)
  have hCy : ¬ C ≤ F ∙ x := by
    intro h
    have h' := Submodule.finrank_mono h
    rw [finrank_span_singleton hx₀] at h'
    omega
  obtain ⟨ν, y, hyC, hyν, hy⟩ := exists_eigenvector_outside hsplit hCa hCy
  have hxC' : F ∙ x ≤ C := by simpa using hxC
  have hyC' : F ∙ y ≤ C := by simpa using hyC
  have hxW : x ∉ W := fun h => hx ((Submodule.mem_bot F).mpr
    ((Submodule.disjoint_def.mp hdisj) x h hxC))
  have hyW : y ∉ W := fun h => hy (((Submodule.disjoint_def.mp hdisj) y h hyC).symm ▸
    (F ∙ x).zero_mem)
  have hxlt : W < W ⊔ F ∙ x := by
    refine lt_of_le_of_ne le_sup_left fun h => hxW ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hylt : W < W ⊔ F ∙ y := by
    refine lt_of_le_of_ne le_sup_left fun h => hyW ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have hCinf : C ⊓ (W ⊔ F ∙ y) = F ∙ y := by
    rw [inf_comm, sup_comm W, sup_inf_assoc_of_le W hyC', hdisj.eq_bot, sup_bot_eq]
  have hxy : (F ∙ x) ⊓ (W ⊔ F ∙ y) = ⊥ := by
    apply le_antisymm ?_ bot_le
    calc
      (F ∙ x) ⊓ (W ⊔ F ∙ y) ≤ (F ∙ x) ⊓ (C ⊓ (W ⊔ F ∙ y)) :=
        le_inf inf_le_left (le_inf (inf_le_left.trans hxC') inf_le_right)
      _ = ⊥ := by rw [hCinf, (Submodule.disjoint_span_singleton_of_notMem hy).eq_bot]
  refine ⟨W ⊔ F ∙ x, W ⊔ F ∙ y, hxlt, hylt, ?_,
    a.invtSubmodule.supClosed hWa (span_invariant_of_mem_eigenspace hxμ),
    a.invtSubmodule.supClosed hWa (span_invariant_of_mem_eigenspace hyν),
    sup_span_isotropic hB hW (hCP hxC), sup_span_isotropic hB hW (hCP hyC)⟩
  rw [sup_inf_assoc_of_le _ le_sup_left, hxy, sup_bot_eq]

/-- An operator preserving every invariant Lagrangian of a split semisimple
similitude also preserves every invariant isotropic subspace. -/
theorem preserves_isotropic_of_preserves_lagrangian (g : ℕ) (hg : finrank F V = 2 * g)
    (hB : B.IsAlt) (hn : B.Nondegenerate)
    {q : F} (hq : q ≠ 0) (hscale : ∀ x y, B (a x) (a y) = q * B x y)
    (ha : a.IsSemisimple) (hsplit : ⨆ μ, a.eigenspace μ = ⊤) {d : End F V}
    (hd : ∀ W ∈ a.invtSubmodule, W ≤ B.orthogonal W → finrank F W = g → W ∈ d.invtSubmodule) :
    ∀ W ∈ a.invtSubmodule, W ≤ B.orthogonal W → W ∈ d.invtSubmodule := by
  suffices ∀ n (W : Submodule F V), g - finrank F W = n →
      W ∈ a.invtSubmodule → W ≤ B.orthogonal W → W ∈ d.invtSubmodule by
    intro W hWa hW
    exact this _ W rfl hWa hW
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWn hWa hW
    have hr := finrank_le_of_isotropic g hg hn hW
    obtain hlt | heq := lt_or_eq_of_le hr
    · obtain ⟨U₁, U₂, h₁, h₂, he, h₁a, h₂a, h₁B, h₂B⟩ :=
        exists_isotropic_extensions g hg hB hn hq hscale ha hsplit hWa hW hlt
      have h₁d := ih (g - finrank F U₁) (by
        have := Submodule.finrank_lt_finrank_of_lt h₁
        omega) U₁ rfl h₁a h₁B
      have h₂d := ih (g - finrank F U₂) (by
        have := Submodule.finrank_lt_finrank_of_lt h₂
        omega) U₂ rfl h₂a h₂B
      rw [← he]
      exact d.invtSubmodule.infClosed h₁d h₂d
    · exact hd W hWa hW heq

/-- Every invariant Lagrangian is the image of some operator in the given algebra. -/
def StableLagrangianRanges (a : End F V) (B : BilinForm F V) (g : ℕ)
    (E : Subalgebra F (End F V)) : Prop :=
  ∀ W ∈ a.invtSubmodule, W ≤ B.orthogonal W → finrank F W = g →
    ∃ e ∈ E, LinearMap.range e = W

omit [Module.Finite F V] in
private theorem scalar_on_eigenspace {d : End F V}
    (hd : ∀ μ x, x ∈ a.eigenspace μ → F ∙ x ∈ d.invtSubmodule) (μ : F) :
    ∃ c : F, ∀ x ∈ a.eigenspace μ, d x = c • x := by
  have hspan (x : V) (hx : x ∈ a.eigenspace μ) : d x ∈ F ∙ x :=
    (End.mem_invtSubmodule_iff_forall_mem_of_mem d |>.mp (hd μ x hx)) x
      (Submodule.mem_span_singleton_self x)
  have hm (x : V) (hx : x ∈ a.eigenspace μ) : d x ∈ a.eigenspace μ := by
    have hle : F ∙ x ≤ a.eigenspace μ := by simpa using hx
    exact hle (hspan x hx)
  let dμ := d.restrict hm
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := dμ) (by
    intro x hlin
    by_cases hx : x = 0
    · simp [hx, linearIndependent_fin2] at hlin
    · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hspan x x.property)
      exact (LinearIndependent.pair_iff' hx).mp hlin s (Subtype.ext hs))
  refine ⟨c, fun x hx => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hc ⟨x, hx⟩)

private theorem centralizer_centralizer_eq (E : Subalgebra F (End F V))
    [IsSemisimpleRing E] :
    Subalgebra.centralizer F (Subalgebra.centralizer F (E : Set (End F V)) :
      Set (End F V)) = E := by
  classical
  apply le_antisymm ?_ (Subalgebra.le_centralizer_centralizer F)
  intro f hf
  have commute (b : End E V) : f * b.restrictScalars F = b.restrictScalars F * f := by
    symm
    apply (Subalgebra.mem_centralizer_iff F).mp hf
    intro e he
    apply LinearMap.ext
    intro x
    exact (b.map_smul (⟨e, he⟩ : E) x).symm
  let f' : End (End E V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun b v => LinearMap.congr_fun (commute b) v }
  let basis := Module.finBasis F V
  obtain ⟨e, he⟩ := jacobson_density (R := E) (M := V) f' (Finset.univ.image basis)
  have hf' : e.val = f := basis.ext fun i =>
    (he (basis i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm
  exact hf' ▸ e.property

/-- The linear algebra of Tate's Proposition 2. A semisimple operator algebra
whose images include all invariant Lagrangians contains every operator commuting
with the split semisimple similitude. -/
theorem centralizer_le_of_stableLagrangianRanges (g : ℕ) (hg : finrank F V = 2 * g)
    (hB : B.IsAlt) (hn : B.Nondegenerate)
    {q : F} (hq : q ≠ 0) (hscale : ∀ x y, B (a x) (a y) = q * B x y)
    (ha : a.IsSemisimple) (hsplit : ⨆ μ, a.eigenspace μ = ⊤)
    (E : Subalgebra F (End F V)) [IsSemisimpleRing E]
    (hr : StableLagrangianRanges a B g E) :
    Subalgebra.centralizer F ({a} : Set (End F V)) ≤ E := by
  rw [← centralizer_centralizer_eq E]
  intro f hf
  apply (Subalgebra.mem_centralizer_iff F).mpr
  intro d hd
  have hmax W (hW : W ∈ a.invtSubmodule) (hi : W ≤ B.orthogonal W)
      (hdim : finrank F W = g) : W ∈ d.invtSubmodule := by
    obtain ⟨e, he, rfl⟩ := hr W hW hi hdim
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨d v,
      LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff F).mp hd e he) v⟩
  have hall := preserves_isotropic_of_preserves_lagrangian g hg hB hn hq hscale ha hsplit hmax
  have hline (μ : F) (x : V) (hx : x ∈ a.eigenspace μ) : F ∙ x ∈ d.invtSubmodule := by
    apply hall _ (span_invariant_of_mem_eigenspace hx)
    simpa using (sup_span_isotropic hB
      (bot_le : (⊥ : Submodule F V) ≤ B.orthogonal ⊥)
      (by simp : x ∈ B.orthogonal (⊥ : Submodule F V)))
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hsplit]
  apply iSup_le
  intro μ x hx
  obtain ⟨c, hc⟩ := scalar_on_eigenspace hline μ
  have hx' : f x ∈ a.eigenspace μ := by
    apply End.mem_eigenspace_iff.mpr
    calc
      a (f x) = f (a x) :=
        LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff F).mp hf a (Set.mem_singleton a)) x
      _ = μ • f x := by rw [End.mem_eigenspace_iff.mp hx, map_smul]
  change d (f x) - f (d x) = 0
  rw [hc _ hx', hc _ hx, map_smul, sub_self]

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.orthogonal_invariant
#print axioms Langlands.AbelianVariety.sup_span_isotropic
#print axioms Langlands.AbelianVariety.span_invariant_of_mem_eigenspace
#print axioms Langlands.AbelianVariety.exists_eigenvector_outside
#print axioms Langlands.AbelianVariety.finrank_le_of_isotropic
#print axioms Langlands.AbelianVariety.exists_isotropic_extensions
#print axioms Langlands.AbelianVariety.preserves_isotropic_of_preserves_lagrangian
#print axioms Langlands.AbelianVariety.scalar_on_eigenspace
#print axioms Langlands.AbelianVariety.centralizer_centralizer_eq
#print axioms Langlands.AbelianVariety.centralizer_le_of_stableLagrangianRanges
