import Langlands.Stabilization.Local.WeightedCharacters.AdjointWeight
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Lie.AdjointAction.Basic

noncomputable section
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped Matrix.Norms.Operator
open Module.End

universe u

variable {n : ℕ}

private lemma ad_mul (g h : ComplexGL n) (X : Mat n) :
    matrixAd (g * h) X = matrixAd g (matrixAd h X) := by
  change (g * h).val * (X * ((g * h)⁻¹).val) = g.val * (h.val * (X * (h⁻¹).val) * (g⁻¹).val)
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

private lemma ad_injective (g : ComplexGL n) : Function.Injective (matrixAd g) := by
  apply Function.LeftInverse.injective (g := matrixAd g⁻¹)
  intro X
  rw [← ad_mul, inv_mul_cancel]
  change (1 : ComplexGL n).val * (X * ((1 : ComplexGL n)⁻¹).val) = X
  simp

private lemma semisimple_inv {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {f g : Module.End ℂ A} (hf : IsSemisimple f) (hgf : g * f = 1) : IsSemisimple g := by
  apply hf.of_mem_adjoin_singleton
  let S := Algebra.adjoin ℂ ({f} : Set (Module.End ℂ A))
  let a : S := ⟨f, Algebra.self_mem_adjoin_singleton ℂ f⟩
  have h : Function.Injective (LinearMap.mulLeft ℂ a) := by
    intro x y hxy
    have he : f * x.val = f * y.val := congrArg Subtype.val hxy
    apply Subtype.ext
    simpa only [← mul_assoc, hgf, one_mul] using congrArg (g * ·) he
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective h 1
  have he : f * y.val = 1 := congrArg Subtype.val hy
  have hgy : g = y.val := by rw [← one_mul y.val, ← hgf, mul_assoc, he, mul_one]
  rw [hgy]
  exact y.property

private lemma ad_semisimple (s : ComplexGL n) (hs : IsSemisimple (Matrix.toLin' s.val)) :
    IsSemisimple (matrixAd s) := by
  have h := hs.minpoly_squarefree
  rw [Matrix.minpoly_toLin'] at h
  have hl : IsSemisimple (LinearMap.mulLeft ℂ s.val) := by
    apply isSemisimple_of_squarefree_aeval_eq_zero h
    have hh : Polynomial.aeval (Algebra.lmul ℂ (Mat n) s.val) (minpoly ℂ s.val) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    simpa using! hh
  have hr : IsSemisimple (LinearMap.mulRight ℂ s.val) := by
    apply isSemisimple_of_squarefree_aeval_eq_zero h
    have hrw : LinearMap.mulRight ℂ s.val =
        (Algebra.lsmul (A := (Mat n)ᵐᵒᵖ) ℂ ℂ (Mat n)) (.op s.val) := by
      ext; simp [Algebra.lsmul]
    rw [hrw, Polynomial.aeval_algHom_apply, Polynomial.aeval_op_apply, minpoly.aeval,
      MulOpposite.op_zero, map_zero]
  have hi : LinearMap.mulRight ℂ (s⁻¹).val * LinearMap.mulRight ℂ s.val = 1 := by
    apply LinearMap.ext
    intro X
    change X * s.val * (s⁻¹).val = X
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  exact hl.mul_of_commute (LinearMap.commute_mulLeft_right _ _) (semisimple_inv hr hi)

private lemma lie_map {G : Subgroup (ComplexGL n)} (g : ComplexGL n)
    (hg : g ∈ Subgroup.normalizer (G : Set _)) (X : Mat n) (hX : X ∈ matrixLie G) :
    matrixAd g X ∈ matrixLie G := by
  obtain ⟨c, hc, hc0, dc⟩ := hX
  refine ⟨fun t => g * c t * g⁻¹, fun t => (Subgroup.mem_normalizer_iff.mp hg _).mp (hc t),
    by simp [hc0], ?_⟩
  have h := (dc.const_mul g.val).mul_const (g⁻¹).val
  rw [mul_assoc] at h
  exact h

private lemma lie_trivial {G : Subgroup (ComplexGL n)} (g : ComplexGL n)
    (hg : g ∈ Subgroup.centralizer (G : Set _)) (X : Mat n) (hX : X ∈ matrixLie G) :
    matrixAd g X = X := by
  obtain ⟨c, hc, _, dc⟩ := hX
  have h := (dc.const_mul g.val).mul_const (g⁻¹).val
  have he : (fun t => g.val * (c t).val * (g⁻¹).val) = fun t => (c t).val := by
    funext t
    rw [← Units.val_mul, ← Units.val_mul, ← Subgroup.mem_centralizer_iff.mp hg _ (hc t),
      mul_inv_cancel_right]
  rw [he, mul_assoc] at h
  exact h.unique dc

private lemma weight_action {G Z : Subgroup (ComplexGL n)} {α : Z →* ℂˣ}
    {X : Mat n} (hX : X ∈ adjointWeight G Z α) (z : Z) :
    matrixAd z.val X = (α z : ℂ) • X :=
  mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hX.2) z)

private lemma weight_map {G Z : Subgroup (ComplexGL n)} {α : Z →* ℂˣ} (g : ComplexGL n)
    (hg : g ∈ Subgroup.normalizer (G : Set _)) (hc : ∀ z : Z, g * z.val = z.val * g)
    (X : Mat n) (hX : X ∈ adjointWeight G Z α) : matrixAd g X ∈ adjointWeight G Z α := by
  refine ⟨lie_map g hg X hX.1, (Submodule.mem_iInf _).mpr fun z => mem_eigenspace_iff.mpr ?_⟩
  rw [← ad_mul, ← hc z, ad_mul, weight_action hX, map_smul]

private lemma piece_eq (G Z : Subgroup (ComplexGL n)) (α : Z →* ℂˣ) (s : ComplexGL n)
    (z : Z) : adjointPiece G Z α s (QuotientGroup.mk z) =
      adjointWeight G Z α ⊓ (matrixAd (s * z.val)).eigenspace 1 := by
  ext X
  simp only [adjointPiece, Submodule.mem_inf, mem_eigenspace_iff, one_smul]
  apply and_congr_right
  intro hX
  rw [ad_mul, weight_action hX, map_smul]
  change matrixAd s X = (α z)⁻¹ • X ↔ α z • matrixAd s X = X
  exact eq_inv_smul_iff

private lemma piece_indep (G Z : Subgroup (ComplexGL n)) (α : Z →* ℂˣ) (s : ComplexGL n) :
    iSupIndep (adjointPiece G Z α s) := by
  have hi : Function.Injective (fun q => ((QuotientGroup.kerLift α q)⁻¹ : ℂˣ).val) :=
    Units.val_injective.comp (inv_injective.comp (QuotientGroup.kerLift_injective α))
  exact ((matrixAd s).eigenspaces_iSupIndep.comp hi).mono (fun _ => inf_le_right)

private lemma piece_span (G Z : Subgroup (ComplexGL n)) (α : Z →* ℂˣ) (s : ComplexGL n)
    (hs : IsSemisimple (Matrix.toLin' s.val)) (ha : Function.Surjective α)
    (hV : ∀ X ∈ adjointWeight G Z α, matrixAd s X ∈ adjointWeight G Z α) :
    (⨆ q, adjointPiece G Z α s q) = adjointWeight G Z α := by
  let V := adjointWeight G Z α
  let f := matrixAd s
  let U := ⨆ q, adjointPiece G Z α s q
  apply le_antisymm (iSup_le fun _ => inf_le_left)
  intro X hX
  have hr : IsSemisimple (f.restrict hV) := (ad_semisimple s hs).restrict (p := V) hV
  have hx : (⟨X, hX⟩ : V) ∈ ⨆ a, eigenspace (f.restrict hV) a := by
    rw [hr.iSup_eigenspace_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Y : V => Y.val ∈ U) hx ?_ U.zero_mem
    (fun _ _ hy hz => U.add_mem hy hz)
  intro a Y hY
  have hey : f Y.val = a • Y.val :=
    mem_eigenspace_iff.mp (f.eigenspace_restrict_le_eigenspace hV a ⟨Y, hY, rfl⟩)
  by_cases h0 : a = 0
  · have hy : Y.val = 0 := ad_injective s (by simpa [f, h0] using hey)
    exact hy.symm ▸ U.zero_mem
  obtain ⟨z, hz⟩ := ha (Units.mk0 a h0)⁻¹
  apply Submodule.mem_iSup_of_mem (QuotientGroup.mk z)
  refine ⟨Y.property, mem_eigenspace_iff.mpr ?_⟩
  change f Y.val = ((α z)⁻¹ : ℂˣ).val • Y.val
  rw [hz, inv_inv]
  exact hey

variable {W : Type u} [Group W] {R : TwistedMatrixLGroup W}

private lemma fixed_commutes (x : ComplexGL R.n × W) (hx : x ∈ R.group) (z : twistFixed R) :
    x.1 * z.val = z.val * x.1 := by
  have hc : MonoidHom.inl _ W z.val ∈ Subgroup.centralizer (R.group : Set _) := z.property.1.2
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hc _ hx)

variable [TopologicalSpace W] {b : W → ComplexGL R.n}

private lemma s_commutes (E : EndoscopicDatum R b) (z : twistFixed R) : E.s * z.val = z.val * E.s := by
  have h : (E.s * R.twist⁻¹) * z.val = z.val * (E.s * R.twist⁻¹) :=
    fixed_commutes (E.s * R.twist⁻¹, 1) E.s_mem z
  have ht : R.twist * z.val = z.val * R.twist :=
    Subgroup.mem_centralizer_iff.mp z.property.2 R.twist rfl
  have he : E.s * R.twist⁻¹ * R.twist * z.val = z.val * (E.s * R.twist⁻¹ * R.twist) := by
    rw [mul_assoc _ R.twist, ht, ← mul_assoc, h, mul_assoc]
  simpa only [inv_mul_cancel_right] using he

private lemma ad_cocycle (E : EndoscopicDatum R b) (x : ComplexGL R.n × W) (hx : x ∈ E.group)
    {G : Subgroup (ComplexGL R.n)} (hc : E.cocycle x.2 ∈ Subgroup.centralizer (G : Set _))
    (X : Mat R.n) (hX : matrixAd x.1 (matrixAd E.s X) ∈ matrixLie G) :
    matrixAd E.s (matrixAd x.1 X) = matrixAd x.1 (matrixAd E.s X) := by
  have h : E.s * x.1 * E.s⁻¹ = E.cocycle x.2 * x.1 := congrArg Prod.fst (E.conj x hx)
  have he : E.s * x.1 = E.cocycle x.2 * x.1 * E.s := by rw [← h, inv_mul_cancel_right]
  rw [← ad_mul, he, ad_mul, ad_mul, lie_trivial _ hc _ hX]

/-- Direct sum by translated centralizers, with the parameter action. -/
theorem adjointWeightDecomposition : AdjointWeightDecompositionStatement.{u} := by
  intro W _ _ R b E G hG ht α ha V P
  have hn : E.s ∈ Subgroup.normalizer (G : Set _) := by
    have hm : E.s * R.twist⁻¹ ∈ Subgroup.normalizer (G : Set _) :=
      G.le_normalizer (hG E.s_mem)
    have hs : E.s * R.twist⁻¹ * R.twist ∈ Subgroup.normalizer (G : Set _) :=
      Subgroup.mul_mem _ hm ht
    rwa [inv_mul_cancel_right] at hs
  have hV : ∀ X ∈ V, matrixAd E.s X ∈ V := weight_map E.s hn (s_commutes E)
  have hL : ∀ x ∈ R.group, x.1 ∈ Subgroup.normalizer (G : Set _) →
      ∀ X ∈ V, matrixAd x.1 X ∈ V := fun x hx hg => weight_map x.1 hg (fixed_commutes x hx)
  have hI : iSupIndep P := piece_indep _ _ _ _
  let := hI.fintypeNeBotOfFiniteDimensional
  refine ⟨piece_eq _ _ _ _, hI, piece_span _ _ _ _ E.semisimple ha hV,
    Finite.of_fintype _, hL, ?_⟩
  intro x hx hg hc q X hX
  have hXV : X ∈ V := hX.1
  have hxV := hL x (E.le hx) hg
  refine ⟨hxV X hXV, mem_eigenspace_iff.mpr ?_⟩
  rw [ad_cocycle E x hx hc X (hxV _ (hV X hXV)).1, mem_eigenspace_iff.mp hX.2, map_smul]

end Langlands.Stabilization.Local.WeightedCharacters
