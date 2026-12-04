import Langlands.AlgebraicGeometry.Modules.CechResolution.Basic
import Langlands.AlgebraicGeometry.Modules.FiniteClosedSupportCohomologyProof
import Langlands.AlgebraicGeometry.Modules.PullbackUnit
import Langlands.AlgebraicGeometry.Modules.SupportDimension
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.LongExact
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.GenericFiber.SpreadSmooth
import WeilConjectures.Mathlib.Topology.KrullDimension
import WeilConjectures.Mathlib.Topology.Sheaves.Flasque

/-! # Genus under a finite birational morphism of curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Modules

private theorem hasFiniteClosedSupport_structureCokernel
    {Y Z : Scheme.{u}} [IsNoetherian Y] (n : Z ⟶ Y)
    (hdim : topologicalKrullDim Y ≤ 1) (U : Y.Opens) (hU : Dense (U : Set Y))
    [IsIso (n ∣_ U)] :
    HasFiniteClosedSupport (cokernel (Langlands.Scheme.Modules.unitToPushforwardUnit n)) := by
  have hT : topologicalKrullDim ((U : Set Y)ᶜ : Set Y) ≤ 0 := by
    have hg : ∀ w ∈ (U : Set Y)ᶜ, ∃ z ∈ (Set.univ : Set Y),
        z ⤳ w ∧ z ∉ (U : Set Y)ᶜ := by
      intro w _
      obtain ⟨η, hη, hηw⟩ := exists_mem_irreducibleComponents_specializes w
      have hηU := mem_of_dense_of_closure_mem_irreducibleComponents
        (NoetherianSpace.finite_irreducibleComponents (α := Y)) hU U.isOpen hη
      exact ⟨η, Set.mem_univ _, hηw, not_not.mpr hηU⟩
    have hY : topologicalKrullDim (Set.univ : Set Y) < (1 : ℕ) + 1 := by
      rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph]
      exact hdim.trans_lt (by decide)
    have hd := topologicalKrullDim_lt_of_forall_exists_specializes
      isClosed_univ U.isOpen.isClosed_compl (Set.subset_univ _) hg hY
    exact (ENat.WithBot.lt_add_one_iff (m := 0)).mp (by simpa using hd)
  let μ := Langlands.Scheme.Modules.unitToPushforwardUnit n
  have hμ : IsIso ((Scheme.Modules.restrictFunctor U.ι).map μ) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (n.app (U.ι ''ᵁ V))
    let m := Z.presheaf.map (eqToHom (image_morphismRestrict_preimage n U V)).op
    let : IsIso m := inferInstanceAs
      (IsIso (Z.presheaf.map (eqToHom (image_morphismRestrict_preimage n U V)).op))
    let : IsIso (n.app (U.ι ''ᵁ V) ≫ m) :=
      (morphismRestrict_app n U V) ▸ inferInstanceAs (IsIso ((n ∣_ U).app V))
    let : IsIso (n.app (U.ι ''ᵁ V)) := IsIso.of_isIso_comp_right _ m
    exact ConcreteCategory.bijective_of_isIso (n.app (U.ι ''ᵁ V))
  have hv := QuasicoherentLocal.VanishesOn.cokernel_of_isIso μ hμ
  obtain ⟨hfin, hclosed⟩ :=
    U.isOpen.isClosed_compl.finite_and_isClosed_singleton_of_topologicalKrullDim_le_zero hT
  exact HasFiniteClosedSupport.of_subset hfin hclosed hv.stalkSupport_subset_compl

/-- For a finite schematically dominant map of proper curves that is an
isomorphism over a dense open, the arithmetic genus of the source is at most
that of the target. Equality of both structure-sheaf cohomology dimensions
forces the morphism to be an isomorphism. -/
theorem finiteBirational_genusComparison
    {k : Type u} [Field k] {Y Z : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (n : Z ⟶ Y) [IsFinite n] [IsSchemeTheoreticallyDominant n]
    (hdim : topologicalKrullDim Y ≤ 1) (U : Y.Opens) (hU : Dense (U : Set Y))
    [IsIso (n ∣_ U)] :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    let : Z.Over (Spec (.of k)) := ⟨n ≫ p⟩
    Scheme.arithmeticGenus k Z ≤ Scheme.arithmeticGenus k Y ∧
      (p.finrankΓ = (n ≫ p).finrankΓ → Scheme.arithmeticGenus k Z =
        Scheme.arithmeticGenus k Y → IsIso n) := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : Z.Over (Spec (.of k)) := ⟨n ≫ p⟩
  let : n.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : IsProper (Z ↘ Spec (.of k)) := inferInstanceAs (IsProper (n ≫ p))
  let : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType p
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let P : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let B := (Scheme.Modules.pushforward n).obj P
  let μ : O ⟶ B := Langlands.Scheme.Modules.unitToPushforwardUnit n
  let : Mono μ := CechResolution.mono_of_app_injective μ (fun V ↦ n.app_injective V)
  let S := ShortComplex.mk μ (cokernel.π μ) (cokernel.condition μ)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel μ) inferInstance inferInstance
  have hQ : HasFiniteClosedSupport S.X₃ :=
    hasFiniteClosedSupport_structureCokernel n hdim U hU
  let A := (SheafOfModules.toSheaf Y.ringCatSheaf).obj S.X₃
  let : TopCat.Presheaf.IsFlasque A.obj :=
    FiniteClosedSupportCohomology.isFlasque hQ
  have : Subsingleton (S.X₃.H 1) := TopCat.Sheaf.IsFlasque.subsingleton_H 0 A
  let F q := Scheme.Modules.H.mapLinearMap k S.f q
  have hs₁ : Function.Surjective (F 1) := by
    intro x
    have hx : x ∈ (Scheme.Modules.H.map S.g 1).ker := Subsingleton.elim _ _
    rw [Scheme.Modules.H.ker_map_g_eq_range_map_f hS 1] at hx
    exact hx
  let : SheafOfModules.IsInvertible.{u, u, u} O :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := Y.ringCatSheaf)
  let : SheafOfModules.IsInvertible.{u, u, u} P :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := Z.ringCatSheaf)
  have : O.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree O
  have : P.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree P
  have : O.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation O
  have : P.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation P
  have : O.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  have : P.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit (R := Z.ringCatSheaf)
  have hO (q : ℕ) : FiniteDimensional k (S.X₁.H q) :=
    Scheme.Modules.finiteDimensional_H_of_isProper (k := k) O q
  have hB (q : ℕ) : FiniteDimensional k (S.X₂.H q) := by
    let : FiniteDimensional k (P.H q) :=
      Scheme.Modules.finiteDimensional_H_of_isProper (k := k) P q
    obtain ⟨e⟩ := Scheme.Modules.nonempty_cohomologyFunctor_iso_pushforward_of_isAffineHom k n q
    let e' : P.H q ≃ₗ[k] S.X₂.H q := (e.app ⟨P, inferInstance⟩).toLinearEquiv
    exact Module.Finite.of_surjective e'.toLinearMap e'.surjective
  let : FiniteDimensional k (S.X₁.H 0) := hO 0
  let : FiniteDimensional k (S.X₁.H 1) := hO 1
  let : FiniteDimensional k (S.X₂.H 0) := hB 0
  let : FiniteDimensional k (S.X₂.H 1) := hB 1
  have hpush (q : ℕ) : B.finrankH k q = P.finrankH k q :=
    Scheme.Modules.finrankH_pushforward_of_isAffineHom k n P q
  have hle : B.finrankH k 1 ≤ O.finrankH k 1 :=
    LinearMap.finrank_le_finrank_of_surjective (f := F 1) hs₁
  refine ⟨(hpush 1).symm.trans_le hle, ?_⟩
  intro he₀ he₁
  have hdim₀ : S.X₁.finrankH k 0 = S.X₂.finrankH k 0 := by
    calc
      O.finrankH k 0 = p.finrankΓ := Scheme.Modules.finrankH_unit_zero_eq_finrankΓ (D := Y)
      _ = (n ≫ p).finrankΓ := he₀
      _ = P.finrankH k 0 := (Scheme.Modules.finrankH_unit_zero_eq_finrankΓ (D := Z)).symm
      _ = B.finrankH k 0 := (hpush 0).symm
  have hdim₁ : S.X₁.finrankH k 1 = S.X₂.finrankH k 1 :=
    he₁.symm.trans (hpush 1).symm
  have hs₀ : Function.Surjective (F 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F 0) hdim₀).mp
      (Scheme.Modules.H.injective_map_zero_of_shortExact hS)
  have hi₁ : Function.Injective (F 1) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F 1) hdim₁).mpr hs₁
  have hQ₀ (x : S.X₃.H 0) : x = 0 := by
    have hm : Scheme.Modules.H.δ hS 0 x ∈ (Scheme.Modules.H.map S.f 1).ker := by
      rw [Scheme.Modules.H.ker_map_f_eq_range_δ hS 0]
      exact ⟨x, rfl⟩
    have hcomp : F 1 (Scheme.Modules.H.δ hS 0 x) = 0 := hm
    have hδ : Scheme.Modules.H.δ hS 0 x = 0 :=
      hi₁ (hcomp.trans (map_zero (F 1)).symm)
    have hx : x ∈ (Scheme.Modules.H.δ hS 0).ker := hδ
    rw [Scheme.Modules.H.ker_δ_eq_range_map_g hS 0] at hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ (Scheme.Modules.H.map S.f 0).range := hs₀ y
    rw [← Scheme.Modules.H.ker_map_g_eq_range_map_f hS 0] at hy
    exact hy
  have hQz : IsZero S.X₃ := by
    apply (FiniteClosedSupportCohomology.isZero_globalSections_iff_isZero hQ).mp
    rw [ModuleCat.isZero_iff_subsingleton]
    change Subsingleton Γ(S.X₃, ⊤)
    let : Subsingleton (S.X₃.H 0) := ⟨fun x y ↦ (hQ₀ x).trans (hQ₀ y).symm⟩
    exact (Scheme.Modules.H.zeroLinearEquiv S.X₃).symm.injective.subsingleton
  let : Epi μ := Preadditive.epi_of_isZero_cokernel μ hQz
  let : IsIso μ := isIso_of_mono_of_epi μ
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _
    (iSup_affineOpens_eq_top Y)).mpr fun V ↦ ?_
  change IsIso (n ∣_ V.1)
  rw [isIso_morphismRestrict_iff_isIso_app n V.2, ConcreteCategory.isIso_iff_bijective]
  exact ConcreteCategory.bijective_of_isIso (μ.app V.1)

end Langlands.AbelianScheme
