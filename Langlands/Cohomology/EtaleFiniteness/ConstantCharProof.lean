import Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement
import WeilConjectures.AlgebraicGeometry.Curve.CanonicalAdditiveCohomologyComparison
import WeilConjectures.AlgebraicGeometry.Cohomology.ProperFinite
import WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier
import WeilConjectures.LinearAlgebra.SemilinearFrobenius
import WeilConjectures.Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Finite étale cohomology of proper schemes with constant `ℤ/p` coefficients in characteristic `p`

This file proves `Langlands.Cohomology.ProperConstantCharEtaleFinitenessStatement` (SGA 4,
Exposé XIV, Corollaire 1.2, for the constant sheaf `ℤ/p` with `p` the characteristic of the
algebraically closed base field) as `Langlands.Cohomology.properConstantCharEtaleFiniteness`.

The proof uses the Artin–Schreier sequence `0 → ℤ/p → 𝔾ₐ → 𝔾ₐ → 0`, `℘(x) = xᵖ - x`, on the
small étale site:

* `finite_sheafH_X₁_of_shortExact`: for a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of
  abelian sheaves, `Hᵠ(S.X₁)` is finite when `Hᵠ⁻¹(S.X₂) → Hᵠ⁻¹(S.X₃)` is surjective and the
  kernel of `Hᵠ(S.X₂) → Hᵠ(S.X₃)` is finite (long exact cohomology sequence);
* `gaFrobenius`, the Frobenius `x ↦ xᵖ` of `𝔾ₐ` written as `℘ + 1`, and
  `etaleAdditiveSmul_comp_gaFrobenius`, its `p`-semilinearity for multiplication by global
  functions;
* `surjective_and_finite_ker_sheafH_gaArtinSchreier`: for `X` proper over an algebraically
  closed field of characteristic `p`, `℘` is surjective on `Hⁿ(X_ét, 𝔾ₐ)` with finite kernel.
  The weil-conjectures comparison `Scheme.Modules.exists_canonical_additive_cohomology_square`
  identifies `Hⁿ(X_ét, 𝔾ₐ)` with the Zariski cohomology `Hⁿ(X, 𝒪_X)`, compatibly with
  multiplication by global functions; this is a finite-dimensional `k`-vector space
  (`Scheme.Modules.hasFiniteH_of_isProper`), on which `℘` becomes `F - 1` for the `p`-semilinear
  map `F` induced by Frobenius, and `LinearMap.Frobenius.surjective_sub_id` and
  `LinearMap.Frobenius.finite_fixedPoints` apply.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe w' w v u' u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology

section LongExact

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- In the long exact cohomology sequence of a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`
of abelian sheaves, `Hᵠ(S.X₁)` is finite as soon as `Hᵠ⁻¹(S.X₂) → Hᵠ⁻¹(S.X₃)` is surjective
(for `q ≥ 1`) and the kernel of `Hᵠ(S.X₂) → Hᵠ(S.X₃)` is finite. -/
theorem finite_sheafH_X₁_of_shortExact {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (q : ℕ)
    (hsurj : ∀ n : ℕ, n + 1 = q → Function.Surjective (Sheaf.H.map S.g n))
    (hfin : Finite {x : Sheaf.H S.X₂ q // Sheaf.H.map S.g q x = 0}) :
    Finite (Sheaf.H S.X₁ q) := by
  have hinj : Function.Injective (Sheaf.H.map S.f q) := by
    rcases q with _ | n
    · intro x y hxy
      have := hS.mono_f
      apply Abelian.Ext.addEquiv₀.injective
      rw [← cancel_mono S.f, ← Sheaf.H.addEquiv₀_map, ← Sheaf.H.addEquiv₀_map, hxy]
    · refine (injective_iff_map_eq_zero (Sheaf.H.map S.f (n + 1))).2 fun x hx ↦ ?_
      obtain ⟨y, rfl⟩ := (Sheaf.H.exact_δSucc_map hS n x).1 hx
      obtain ⟨z, rfl⟩ := hsurj n rfl y
      exact (Sheaf.H.exact_map_δSucc hS n).apply_apply_eq_zero z
  refine Finite.of_injective
    (fun x : Sheaf.H S.X₁ q ↦ (⟨Sheaf.H.map S.f q x,
      (Sheaf.H.exact_map_map hS q).apply_apply_eq_zero x⟩ :
        {x : Sheaf.H S.X₂ q // Sheaf.H.map S.g q x = 0})) fun x y hxy ↦ hinj ?_
  exact congrArg Subtype.val hxy

end LongExact

section ArtinSchreier

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The Frobenius endomorphism `x ↦ xᵖ` of the étale sheaf `𝔾ₐ`, as `℘ + 1`. -/
abbrev gaFrobenius (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0) :
    X.gaSheaf ⟶ X.gaSheaf :=
  X.gaArtinSchreier p hp + 𝟙 X.gaSheaf

/-- On sections, `gaFrobenius` is `x ↦ xᵖ`. -/
lemma gaFrobenius_app_apply (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)
    (U : X.Etaleᵒᵖ) (x : X.gaSheaf.obj.obj U) :
    ULift.down (α := Γ(U.unop.left, ⊤)) ((gaFrobenius X p hp).hom.app U x) =
      (ULift.down (α := Γ(U.unop.left, ⊤)) x) ^ p := by
  change ULift.down (α := Γ(U.unop.left, ⊤)) ((X.gaArtinSchreier p hp).hom.app U x + x) = _
  change ULift.down (α := Γ(U.unop.left, ⊤)) ((X.gaArtinSchreier p hp).hom.app U x) +
    ULift.down (α := Γ(U.unop.left, ⊤)) x = _
  rw [Scheme.gaArtinSchreier_app_apply, sub_add_cancel]

/-- Multiplication by a global function `r` followed by Frobenius is Frobenius followed by
multiplication by `rᵖ`. -/
lemma etaleAdditiveSmul_comp_gaFrobenius (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (r : Γ(X, ⊤)) :
    Scheme.Modules.etaleAdditiveSmul X r ≫ gaFrobenius X p hp =
      gaFrobenius X p hp ≫ Scheme.Modules.etaleAdditiveSmul X (r ^ p) := by
  apply Sheaf.hom_ext
  ext U x
  apply ULift.ext
  change (((show Γ(U.unop.left, ⊤) from x.down) *
      (show Γ(U.unop.left, ⊤) from U.unop.hom.appTop r)) ^ p -
      (show Γ(U.unop.left, ⊤) from x.down) * (show Γ(U.unop.left, ⊤) from U.unop.hom.appTop r)) +
      (show Γ(U.unop.left, ⊤) from x.down) * (show Γ(U.unop.left, ⊤) from U.unop.hom.appTop r) =
    (((show Γ(U.unop.left, ⊤) from x.down) ^ p - (show Γ(U.unop.left, ⊤) from x.down)) +
      (show Γ(U.unop.left, ⊤) from x.down)) *
      (show Γ(U.unop.left, ⊤) from U.unop.hom.appTop (r ^ p))
  rw [sub_add_cancel, sub_add_cancel, mul_pow, map_pow]

/-- On a proper scheme over an algebraically closed field of characteristic `p`, the
Artin–Schreier map `℘ = F - 1` is surjective on `Hⁿ(X_ét, 𝔾ₐ)` and has finite kernel. -/
theorem surjective_and_finite_ker_sheafH_gaArtinSchreier [IsAlgClosed k]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    Function.Surjective (Sheaf.H.map (X.gaArtinSchreier p hp) n) ∧
      Finite {x : Sheaf.H X.gaSheaf n // Sheaf.H.map (X.gaArtinSchreier p hp) n x = 0} := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  obtain ⟨e, -, he, -, -⟩ := Scheme.Modules.exists_canonical_additive_cohomology_square (𝟙 X) n
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : SheafOfModules.IsQuasicoherent M :=
    SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
  have : SheafOfModules.IsInvertible.{u, u, u} M := SheafOfModules.instIsInvertibleUnit.{u, u, u}
  have : SheafOfModules.IsFinitePresentation.{u, u, u} M :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation.{u, u, u} _
  let _ : Module k (Scheme.Modules.H M n) := Scheme.Modules.moduleHOfSpec f M n
  have : Module.Finite k (Scheme.Modules.H M n) := Scheme.Modules.hasFiniteH_of_isProper f M n
  let ρ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  have hsmul (c : k) (y : Scheme.Modules.H M n) :
      c • y = e (Sheaf.H.map (Scheme.Modules.etaleAdditiveSmul X (ρ c)) n (e.symm y)) := by
    rw [he, AddEquiv.apply_symm_apply]
    rfl
  let φ := gaFrobenius X p hp
  let F : Scheme.Modules.H M n →ₛₗ[frobenius k p] Scheme.Modules.H M n :=
    { toFun := fun y ↦ e (Sheaf.H.map φ n (e.symm y))
      map_add' := fun y y' ↦ by simp only [map_add]
      map_smul' := fun c y ↦ by
        rw [hsmul, hsmul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, frobenius_def,
          map_pow]
        refine congrArg e ?_
        exact (Sheaf.H.map_comp_apply (Scheme.Modules.etaleAdditiveSmul X (ρ c)) φ _).symm.trans
          ((congrArg (fun g ↦ Sheaf.H.map g n (e.symm y))
            (etaleAdditiveSmul_comp_gaFrobenius X p hp (ρ c))).trans
              (Sheaf.H.map_comp_apply φ (Scheme.Modules.etaleAdditiveSmul X (ρ c ^ p)) _)) }
  have hF (x : Sheaf.H X.gaSheaf n) :
      F (e x) - e x = e (Sheaf.H.map (X.gaArtinSchreier p hp) n x) := by
    change e (Sheaf.H.map φ n (e.symm (e x))) - e x = _
    rw [AddEquiv.symm_apply_apply, ← map_sub]
    congr 1
    change Sheaf.H.map (X.gaArtinSchreier p hp + 𝟙 X.gaSheaf) n x - x = _
    rw [Sheaf.H.map_add_apply, Sheaf.H.map_id_apply, add_sub_cancel_right]
  refine ⟨fun z ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := LinearMap.Frobenius.surjective_sub_id F (e z)
    refine ⟨e.symm y, e.injective ?_⟩
    rw [← hF, AddEquiv.apply_symm_apply]
    exact hy
  · refine Finite.of_injective
      (fun x : {x : Sheaf.H X.gaSheaf n // Sheaf.H.map (X.gaArtinSchreier p hp) n x = 0} ↦
        (⟨e x.1, ?_⟩ : LinearMap.Frobenius.fixedPoints F)) fun x y hxy ↦ ?_
    · rw [LinearMap.Frobenius.mem_fixedPoints, ← sub_eq_zero, hF, x.2, map_zero]
    · exact Subtype.ext (e.injective (congrArg Subtype.val hxy))

end ArtinSchreier

/-- **SGA 4 XIV, Corollaire 1.2, for `ℤ/p` in characteristic `p`.** For a proper scheme `X`
over an algebraically closed field `k` of characteristic `p`, every étale cohomology group
`Hᵠ(X, ℤ/p)` is finite. -/
theorem properConstantCharEtaleFiniteness {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (p : ℕ) [Fact p.Prime] [CharP k p] : ProperConstantCharEtaleFinitenessStatement f p := by
  intro q
  have hp : (p : Γ(X, ⊤)) = 0 := by
    rw [← map_natCast ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom p, CharP.cast_eq_zero,
      map_zero]
  have hS := X.artinSchreierSequence_shortExact p hp
  have hker : Finite (Sheaf.H (kernel (X.gaArtinSchreier p hp)) q) :=
    finite_sheafH_X₁_of_shortExact hS q
      (fun n _ ↦ (surjective_and_finite_ker_sheafH_gaArtinSchreier f p hp n).1)
      (surjective_and_finite_ker_sheafH_gaArtinSchreier f p hp q).2
  let e := X.constantZModIsoKernelGaArtinSchreier p hp
  refine Finite.of_injective (Sheaf.H.map e.hom q) fun x y hxy ↦ ?_
  have h := congrArg (Sheaf.H.map e.inv q) hxy
  rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply,
    Sheaf.H.map_id_apply] at h

end Langlands.Cohomology
