import WeilConjectures.AlgebraicGeometry.AmpleImmersionAffineBase
import WeilConjectures.AlgebraicGeometry.AmpleIso
import WeilConjectures.AlgebraicGeometry.AmplePullback
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LinearCombination
import WeilConjectures.AlgebraicGeometry.Modules.SectionAvoidance
import WeilConjectures.AlgebraicGeometry.Modules.VeryAmple
import WeilConjectures.AlgebraicGeometry.SectionNonvanishingZeroLocus
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Very ample powers of ample modules over an affine base -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

variable {X : Scheme.{u}}

/-- The generating locus of a global section is unchanged by an isomorphism of
modules. -/
theorem generatingLocus_iso {M N : X.Modules} (e : M ≅ N) (s : Γ(M, ⊤)) :
    generatingLocus (e.hom.app ⊤ s) = generatingLocus s := by
  have h {M N : X.Modules} (e : M ≅ N) (s : Γ(M, ⊤)) :
      generatingLocus s ≤ generatingLocus (e.hom.app ⊤ s) := by
    rintro x ⟨W, hx, hW⟩
    refine ⟨W, hx, ?_⟩
    rw [← Hom.app_presheaf_map]
    exact hW.app_hom e
  refine le_antisymm ?_ (h e s)
  simpa only [Iso.symm_hom, inv_app_hom_app_apply_of_iso] using h e.symm (e.hom.app ⊤ s)

/-- A global section of an invertible module generates it exactly on its
nonvanishing locus. -/
theorem mem_generatingLocus_iff_nonvanishing (M : X.Modules) [M.IsInvertible]
    (s : Γ(M, ⊤)) (x : X) : x ∈ generatingLocus s ↔ x ∈ nonvanishingLocus M s := by
  have := IsInvertible.sheafOfModules_isInvertible M
  rw [nonvanishingLocus_eq_compl_support_zeroLocus, mem_generatingLocus]
  have h := generatesAt_iff_mem_compl_support (homOfGlobalSection M s) x
  have h₁ : (homOfGlobalSection M s).app ⊤ (unitSectionsEquiv ⊤ 1) = s := by
    change (homOfGlobalSection M s).app ⊤ (1 : Γ(X, ⊤)) = s
    rw [homOfGlobalSection_app_one, presheaf_map_id_apply]
  rwa [h₁] at h

/-- A positive tensor power in the sheaf-of-modules monoidal structure agrees
with the corresponding iterated tensor power of the module. -/
theorem nonempty_positiveTensorPower_iso_tensorPow (L : X.Modules) :
    ∀ (n : ℕ) (hn : 0 < n),
      Nonempty (SheafOfModules.positiveTensorPower X.sheaf L n hn ≅ L.tensorPow n) := by
  let := @SheafOfModules.monoidalCategory _ _ _ _ X.sheaf _ _ (SheafOfModules.isMonoidal_W X.sheaf)
  let := @SheafOfModules.symmetricCategory _ _ _ _ X.sheaf _ _ (SheafOfModules.isMonoidal_W X.sheaf)
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro hn; omega
  | one => intro hn; exact ⟨(MonoidalCategoryStruct.rightUnitor L).symm⟩
  | more n _ ih =>
    intro hn
    obtain ⟨e⟩ := ih (by omega)
    exact ⟨(MonoidalCategory.tensorIso e (Iso.refl L)) ≪≫ BraidedCategory.braiding _ _⟩

/-- A positive power of an ample module is very ample on a scheme proper
over an affine base. -/
theorem exists_isVeryAmple_tensorPow_of_moduleIsAmple {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules) [L.IsInvertible]
    (hL : Scheme.Modules.IsAmple X L) : ∃ d : ℕ, 0 < d ∧ IsVeryAmple f (L.tensorPow d) := by
  obtain ⟨d, hd, n, j, hj, hjf, ⟨e⟩⟩ := hL.exists_immersion_affine_base R X f L
  have := hj
  let p := ℙ(ULift.{u} (Fin (n + 1)); Spec (.of R)) ↘ Spec (.of R)
  have : IsProper (j ≫ p) := hjf.symm ▸ (inferInstance : IsProper f)
  have : IsProper j := IsProper.of_comp j p
  have : IsClosedImmersion j :=
    (IsClosedImmersion.iff_isProper_and_mono j).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨e₀⟩ := nonempty_positiveTensorPower_iso_tensorPow L d hd
  obtain ⟨adj⟩ := nonempty_tensorPullbackAdjunction j
  exact ⟨d, hd, _, j, inferInstance, inferInstance, hjf,
    ⟨((adj.leftAdjointUniq (pullbackPushforwardAdjunction j)).app _).symm ≪≫ e.symm ≪≫ e₀⟩⟩

/-- In particular, a proper scheme with an ample module has a very ample
bundle over an affine base. -/
theorem exists_isVeryAmple_of_moduleIsAmple {R : Type u} [CommRing R]
    (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules) [L.IsInvertible]
    (hL : Scheme.Modules.IsAmple X L) : ∃ A : X.Modules, IsVeryAmple f A := by
  obtain ⟨d, _, hd⟩ := exists_isVeryAmple_tensorPow_of_moduleIsAmple f L hL
  exact ⟨L.tensorPow d, hd⟩

/-- Very ampleness over an affine base supplies the affine nonvanishing
opens of the absolute ampleness criterion. -/
theorem moduleIsAmple_of_isVeryAmple {S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (A : X.Modules) [A.IsInvertible] (hA : IsVeryAmple f A) : Scheme.Modules.IsAmple X A := by
  obtain ⟨m, i, hm, hi, -, ⟨e⟩⟩ := hA
  have := hi
  have := hm
  have : CompactSpace (ℙ(m; S)) :=
    QuasiCompact.compactSpace_of_compactSpace (ℙ(m; S) ↘ S)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace i
  let σ j := e.hom.app ⊤ (pullbackTopSection i (ProjectiveSpace.twistOneSection m S j))
  have he (j : m) : e.hom.app _ (pullbackSection i (ProjectiveSpace.twistOneSection m S j)) =
      A.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ ⊤ ≤ ⊤)).op (σ j) := by
    dsimp only [σ]
    rw [← Hom.app_presheaf_map, pullbackTopSection_map]
    congr 2
    simp
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((ProjectiveSpace.iSup_standardOpen m S).ge (Opens.mem_top (i x)))
  let V := i ⁻¹ᵁ ProjectiveSpace.standardOpen m S j
  let e₁ : A ≅ A.tensorPow 1 := (ρ_ A).symm
  let t := e₁.hom.app ⊤ (σ j)
  have hV : IsAffineOpen (ProjectiveSpace.standardOpen m S j) := ProjectiveSpace.isAffineOpen_standardOpen m S j
  refine ⟨1, Nat.one_pos, t, V, hj, hV.preimage i, fun y ↦ ?_⟩
  have hgen : generatingLocus t = V := (generatingLocus_iso e₁ (σ j)).trans
    (ProjectiveSpace.generatingLocus_eq_preimage_standardOpen e.hom he j)
  change y ∈ V ↔ y ∈ nonvanishingLocus (A.tensorPow 1) t
  exact hgen ▸ mem_generatingLocus_iff_nonvanishing _ t y

end Langlands.AbelianScheme
