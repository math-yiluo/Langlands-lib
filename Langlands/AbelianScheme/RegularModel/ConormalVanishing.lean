import Langlands.AbelianScheme.RegularModel.CartierTwistCohomology
import Langlands.AbelianScheme.RegularModel.VeryAmplePowers
import WeilConjectures.AlgebraicGeometry.Cohomology.FlatBaseChange
import WeilConjectures.AlgebraicGeometry.Ample.AmpleOnReductionNoetherian
import Langlands.AlgebraicGeometry.ReducedSubscheme

/-! # Vanishing near a Cartier curve with ample conormal bundle -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace TensorProduct
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- The restriction of an ample invertible ideal on a proper scheme over an
affine Noetherian scheme gives a vanishing criterion for its powers. -/
theorem subsingleton_H_one_powers_of_cartierRestriction {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsProper p]
    (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (hA : @Scheme.Modules.IsAmple X J.toModules hJ.isInvertible_toModules)
    (hvan : ∀ n : ℕ, Subsingleton (((Scheme.Modules.pullback J.subschemeι).obj (J.toModules.tensorPow n)).H 1)) :
    ∀ n : ℕ, Subsingleton ((J.toModules.tensorPow n).H 1) := by
  have := hJ.isInvertible_toModules
  let L := J.toModules
  obtain ⟨d, hd, m, i, hi, hip, ⟨e⟩⟩ := hA.exists_immersion_affine_base R X p L
  have := hi
  have : IsProper (i ≫ ℙ(ULift.{u} (Fin (m + 1)); Spec (.of R)) ↘ Spec (.of R)) := by
    rw [hip]
    infer_instance
  have : IsProper i := IsProper.of_comp i (ℙ(ULift.{u} (Fin (m + 1)); Spec (.of R)) ↘ Spec (.of R))
  have : IsClosedImmersion i :=
    (IsClosedImmersion.iff_isProper_and_mono i).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨e₀⟩ := nonempty_positiveTensorPower_iso_tensorPow L d hd
  obtain ⟨adj⟩ := nonempty_tensorPullbackAdjunction i
  let eL : L.tensorPow d ≅ ProjectiveSpace.twistRestrict i 1 :=
    e₀.symm ≪≫ e ≪≫ (adj.leftAdjointUniq (pullbackPushforwardAdjunction i)).app _
  have := IsInvertible.isQuasicoherent (𝟙_ X.Modules)
  have := IsInvertible.sheafOfModules_isInvertible (𝟙_ X.Modules)
  have := SheafOfModules.IsInvertible.isFiniteLocallyFree (𝟙_ X.Modules)
  have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation (𝟙_ X.Modules)
  obtain ⟨t₀, ht₀⟩ := exists_subsingleton_H_tensor_twist_of_isNoetherianRing R i (𝟙_ X.Modules)
  have hhigh (n : ℕ) : ∃ t ≥ n, Subsingleton ((L.tensorPow t).H 1) := by
    let b := t₀.toNat + n + 1
    have hb : t₀ ≤ (b : ℤ) := by dsimp [b]; omega
    have h₁ := ht₀ (b : ℤ) hb 1 Nat.one_pos
    have : Subsingleton ((𝟙_ X.Modules ⊗ ProjectiveSpace.twistRestrict i (b : ℤ)).H 1) := h₁
    have step : Subsingleton ((ProjectiveSpace.twistRestrict i (b : ℤ)).H 1) :=
      subsingleton_H_of_iso (λ_ _) 1
    have hpow (r : ℕ) : Nonempty ((L.tensorPow d).tensorPow r ≅
        (ProjectiveSpace.twistRestrict i 1).tensorPow r) := by
      induction r with
      | zero => exact ⟨Iso.refl _⟩
      | succ r ih => exact ⟨eL ⊗ᵢ ih.some⟩
    obtain ⟨e₁⟩ := nonempty_pullback_tensorPow_iso i (ProjectiveSpace.twist _ _ 1) b
    obtain ⟨e₂⟩ := ProjectiveSpace.nonempty_tensorPow_twist_one_iso (ULift.{u} (Fin (m + 1)))
      (Spec (.of R)) b
    let e₃ := L.tensorPowMulIso d b ≪≫ (hpow b).some ≪≫ e₁.symm ≪≫ (Scheme.Modules.pullback i).mapIso e₂
    refine ⟨d * b, ?_, subsingleton_H_of_iso e₃.symm 1⟩
    exact (by dsimp [b]; omega : n ≤ b).trans (Nat.le_mul_of_pos_left b hd)
  have hdown (n : ℕ) (h : Subsingleton ((L.tensorPow (n + 1)).H 1)) :
      Subsingleton ((L.tensorPow n).H 1) := by
    have : Subsingleton ((J.toModules ⊗ L.tensorPow n).H 1) := h
    have := hvan n
    exact subsingleton_H_one_of_cartierTwist J (L.tensorPow n)
  intro n
  obtain ⟨t, hnt, ht⟩ := hhigh n
  induction hnt with
  | refl => exact ht
  | step hnt ih => exact ih (hdown _ ht)

/-- If the restrictions of the powers through degree minus one have vanishing
first cohomology and the ideal is ample, then the dual ideal also has vanishing
first cohomology. -/
theorem subsingleton_H_one_dual_of_cartierRestriction {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsProper p]
    (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (hA : @Scheme.Modules.IsAmple X J.toModules hJ.isInvertible_toModules)
    (hvan : ∀ n : ℕ, Subsingleton (((Scheme.Modules.pullback J.subschemeι).obj (J.toModules.tensorPow n)).H 1))
    (hdual : Subsingleton (((Scheme.Modules.pullback J.subschemeι).obj J.toModulesᵛ).H 1)) :
    Subsingleton (J.toModulesᵛ.H 1) := by
  have := hJ.isInvertible_toModules
  have := hJ.isInvertible_dual_toModules
  obtain ⟨e⟩ := nonempty_tensorObj_dual_iso_unit J.toModules
  have h₀ := subsingleton_H_one_powers_of_cartierRestriction p J hJ hA hvan 0
  have : Subsingleton ((J.toModules ⊗ J.toModulesᵛ).H 1) :=
    ⟨fun a b ↦ (H.mapLinearEquiv e 1).injective
      (Subsingleton.elim (α := (J.toModules.tensorPow 0).H 1) _ _)⟩
  have := hdual
  exact subsingleton_H_one_of_cartierTwist J J.toModulesᵛ

/-- For an affine flat base change, vanishing of cohomology passes to the
pullback of a quasi-coherent module. -/
theorem subsingleton_H_of_affine_flat_baseChange {X Y S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {f : X ⟶ S} {g : T ⟶ S} {i : Y ⟶ X} {p : Y ⟶ T}
    [Flat g] [QuasiCompact f] [QuasiSeparated f] (h : IsPullback i p f g)
    (L : X.Modules) [SheafOfModules.IsQuasicoherent.{u, u, u} L]
    (n : ℕ) [Subsingleton (L.H n)] : Subsingleton (((Scheme.Modules.pullback i).obj L).H n) := by
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  obtain ⟨e⟩ := nonempty_H_baseChange_linearEquiv h L rfl n
  have : Subsingleton (Abelian.Ext.WithAction (baseAction f L)
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) n) := ‹Subsingleton (L.H n)›
  exact e.symm.injective.subsingleton

/-- A line bundle is ample on a proper scheme-theoretic fibre if its restriction
is ample on a reduced closed subscheme with the same points as the fibre. -/
theorem isAmple_on_fibre_of_isAmple_on_reducedSupport {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (q : X ⟶ Y) [IsProper q] (z : Y) (hz : IsClosed ({z} : Set Y))
    (J : X.IdealSheafData) [IsReduced J.subscheme]
    (hs : q ⁻¹' {z} = Set.range J.subschemeι) (L : X.Modules) [L.IsInvertible]
    (hL : Scheme.Modules.IsAmple J.subscheme ((Scheme.Modules.pullback J.subschemeι).obj L)) :
    Scheme.Modules.IsAmple (q.fiber z) ((Scheme.Modules.pullback (q.fiberι z)).obj L) := by
  have : IsClosedImmersion (Y.fromSpecResidueField z) := isClosed_singleton_iff_isClosedImmersion.mp hz
  let r := Y.fromSpecResidueField z
  let j := J.subschemeι
  let Z : Closeds Y := ⟨{z}, hz⟩
  have hrker : r.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    have h := Scheme.IdealSheafData.map_vanishingIdeal r (⊤ : Closeds (Spec (Y.residueField z)))
    have h' : r.ker = Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {z}) := by
      simpa [r, Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
        Scheme.IdealSheafData.map_bot, Set.image_univ, Scheme.range_fromSpecResidueField] using h
    rw [h']
    congr 1
    exact Closeds.ext hz.closure_eq
  obtain ⟨p₀, hp₀⟩ := Langlands.AlgebraicGeometry.ReducedSubscheme.exists_lift_vanishingIdeal
    (j ≫ q) Z (by
      rintro _ ⟨a, rfl⟩
      exact (hs ▸ Set.mem_range_self a : j a ∈ q ⁻¹' {z}))
  let i₀ := Scheme.IdealSheafData.subschemeι (Scheme.IdealSheafData.vanishingIdeal Z)
  have hle : r.ker ≤ (j ≫ q).ker := by
    rw [hrker, ← hp₀]
    calc Scheme.IdealSheafData.vanishingIdeal Z = i₀.ker :=
          (Scheme.IdealSheafData.vanishingIdeal Z).ker_subschemeι.symm
      _ ≤ (p₀ ≫ i₀).ker := Scheme.Hom.le_ker_comp p₀ i₀
  let p := IsClosedImmersion.lift r (j ≫ q) hle
  have hp : p ≫ r = j ≫ q := IsClosedImmersion.lift_fac r (j ≫ q) hle
  let i : J.subscheme ⟶ q.fiber z := pullback.lift j p hp.symm
  have hi : i ≫ q.fiberι z = j := pullback.lift_fst _ _ _
  have : IsClosedImmersion (q.fiberι z) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst q (Y.fromSpecResidueField z)))
  have : IsClosedImmersion (i ≫ q.fiberι z) := by
    rw [hi]
    infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i (q.fiberι z)
  have hsurj : Function.Surjective i := by
    intro a
    have hmem : q.fiberι z a ∈ Set.range j := hs ▸ (q.fiberHomeo z a).2
    obtain ⟨b, hb⟩ := hmem
    refine ⟨b, (q.fiberι z).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hi]
    exact hb
  have hhomeo : IsHomeomorph i :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, hsurj⟩
  have : LocallyOfFiniteType (q.fiberToSpecResidueField z) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd q (Y.fromSpecResidueField z)))
  have : IsNoetherian (q.fiber z) := isNoetherian_of_locallyOfFiniteType (q.fiberToSpecResidueField z)
  have : IsNoetherian J.subscheme := isNoetherian_of_locallyOfFiniteType i
  let M := (Scheme.Modules.pullback (q.fiberι z)).obj L
  have : M.IsInvertible := inferInstanceAs ((Scheme.Modules.pullback (q.fiberι z)).obj L).IsInvertible
  have : ((tensorPullback i).obj M).IsInvertible := ((invertible_pullback_tensor i).1 M).2
  obtain ⟨adj⟩ := nonempty_tensorPullbackAdjunction i
  let e : (tensorPullback i).obj M ≅ (Scheme.Modules.pullback j).obj L :=
    (adj.leftAdjointUniq (pullbackPushforwardAdjunction i)).app M ≪≫
      (pullbackComp i (q.fiberι z)).app L ≪≫ (pullbackCongr hi).app L
  exact (isAmple_iff_of_isClosedImmersion_of_isHomeomorph i hhomeo M).mp
    ((isAmple_iff_of_iso e).mpr hL)

end Langlands.AbelianScheme
