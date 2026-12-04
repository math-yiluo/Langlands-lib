import Langlands.AlgebraicGeometry.Modules.FiniteClosedSupportCohomologyProof
import Langlands.AlgebraicGeometry.Modules.RationalPointComplement
import Langlands.AlgebraicGeometry.Modules.PullbackUnit
import Mathlib.LinearAlgebra.Isomorphisms
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.DualityPairing
import WeilConjectures.AlgebraicGeometry.Cohomology.PushforwardZero
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import WeilConjectures.AlgebraicGeometry.Cohomology.Projective.Finiteness
import WeilConjectures.AlgebraicGeometry.Curve.DenseOpenFiniteComplement

/-! # The coherent normalization quotient of a proper curve -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Modules Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections

noncomputable section

namespace Langlands.AbelianScheme

attribute [local instance] SheafOfModules.IsInvertible.isFiniteLocallyFree
  SheafOfModules.IsFiniteLocallyFree.isFinitePresentation

/-- The quotient of the finite direct image of the structure module by the structure map. -/
abbrev coherentNormalizationQuotient {X Y : Scheme.{u}} (ν : Y ⟶ X) : X.Modules :=
  cokernel (unitToPushforwardUnit ν)

/-- The coherent normalization quotient is supported outside any open where the map is an
isomorphism. -/
theorem coherentNormalizationQuotient_stalkSupport_subset {X Y : Scheme.{u}}
    (ν : Y ⟶ X) (V : X.Opens)
    (hν : ∀ U : X.Opens, U ≤ V → IsIso (ν.app U)) :
    stalkSupport (coherentNormalizationQuotient ν) ⊆ (V : Set X)ᶜ := by
  let P := Scheme.Modules.pullback V.ι
  let R := Scheme.Modules.restrictFunctor V.ι
  let a := unitToPushforwardUnit ν
  haveI : IsIso (R.map a) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro W
    let U := V.ι ''ᵁ W
    have hU : U ≤ V := (V.ι.image_mono le_top).trans_eq V.ι_image_top
    haveI : IsIso (ν.app U) := hν U hU
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (ν.app U))
  haveI : IsIso (P.map a) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback V.ι) a).mp inferInstance
  haveI := (Scheme.Modules.pullbackPushforwardAdjunction V.ι).leftAdjoint_preservesColimits
  have hz : IsZero (P.obj (coherentNormalizationQuotient ν)) :=
    (isZero_cokernel_of_epi (P.map a)).of_iso (PreservesCokernel.iso P a)
  exact stalkSupport_subset_compl_of_isZero_pullback V _ hz

/-- The coherent normalization quotient has finite closed support when the normalization
is an isomorphism on a dense open of a curve. -/
theorem coherentNormalizationQuotient_hasFiniteClosedSupport {k : Type u} [Field k]
    [IsAlgClosed k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve p]
    (ν : Y ⟶ X) (V : X.Opens) (hV : Dense (V : Set X))
    (hν : ∀ U : X.Opens, U ≤ V → IsIso (ν.app U)) :
    HasFiniteClosedSupport (coherentNormalizationQuotient ν) := by
  obtain ⟨hfin, hcl, -⟩ := IsCurve.dense_open_finite_complement p V hV
  exact HasFiniteClosedSupport.of_subset hfin hcl
    (coherentNormalizationQuotient_stalkSupport_subset ν V hν)

private theorem mono_unitToPushforwardUnit_of_isSchemeTheoreticallyDominant
    {X Y : Scheme.{u}} (ν : Y ⟶ X) [QuasiCompact ν] [IsSchemeTheoreticallyDominant ν] :
    Mono (unitToPushforwardUnit ν) := by
  constructor
  intro M a b h
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  exact ν.app_injective U (congrArg (fun c ↦ Scheme.Modules.Hom.app c U s) h)

/-- The short complex from the original structure module to the normalized structure module
and its quotient. -/
def coherentNormalizationComplex {X Y : Scheme.{u}} (ν : Y ⟶ X) : ShortComplex X.Modules :=
  let a := unitToPushforwardUnit ν
  ShortComplex.mk a (cokernel.π a) (cokernel.condition a)

/-- The structure map into the finite normalization is a monomorphism if the map is
scheme-theoretically dominant. -/
theorem coherentNormalizationComplex_shortExact {X Y : Scheme.{u}} (ν : Y ⟶ X)
    [QuasiCompact ν] [IsSchemeTheoreticallyDominant ν] : (coherentNormalizationComplex ν).ShortExact := by
  let S : ShortComplex X.Modules := coherentNormalizationComplex ν
  have hE : Epi S.g := by
    change Epi (coequalizer.π (C := X.Modules) S.f 0)
    exact epi_of_isColimit_cofork (colimit.isColimit (parallelPair S.f 0))
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (unitToPushforwardUnit ν))
    (mono_unitToPushforwardUnit_of_isSchemeTheoreticallyDominant ν) hE

/-- On an affine scheme, the sections of a quasi-coherent quotient are the quotient of
sections. Here the statement uses the scalar action from the morphism to the field. -/
theorem nonempty_sectionsQuotientLinearEquiv_of_isAffine {k : Type u} [Field k]
    {X : Scheme.{u}} [IsAffine X] (p : X ⟶ Spec (.of k)) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] :
    let F := relativeGlobalSections p
    Nonempty (((F.obj S.X₂ : Type u) ⧸ LinearMap.range (F.map S.f).hom) ≃ₗ[k] F.obj S.X₃) := by
  let F := relativeGlobalSections p
  let a := (F.map S.f).hom
  let b := (F.map S.g).hom
  let z (M : X.Modules) := Scheme.Modules.H.zeroLinearEquiv M
  haveI : Subsingleton (S.X₁.H 1) := Scheme.Modules.subsingleton_H_succ_of_isAffine S.X₁ 0
  have hb : Function.Surjective b := by
    intro x
    obtain ⟨y, hy⟩ := Scheme.Modules.H.surjective_map_g hS 0 ((z S.X₃).symm x)
    refine ⟨z S.X₂ y, ?_⟩
    change S.g.app ⊤ (z S.X₂ y) = x
    rw [← Scheme.Modules.H.zeroLinearEquiv_map, hy]
    exact (z S.X₃).apply_symm_apply (show Γ(S.X₃, ⊤) from x)
  have hker : LinearMap.ker b = LinearMap.range a := by
    ext x
    let y := (z S.X₂).symm x
    have hl := SetLike.ext_iff.mp (Scheme.Modules.H.ker_map_g_eq_range_map_f hS 0) y
    constructor
    · intro hx
      have hy : Scheme.Modules.H.map S.g 0 y = 0 := by
        apply (z S.X₃).injective
        rw [Scheme.Modules.H.zeroLinearEquiv_map, map_zero]
        change S.g.app ⊤ x = 0 at hx
        rw [show z S.X₂ y = x from (z S.X₂).apply_symm_apply _]
        exact hx
      obtain ⟨w, hw⟩ := hl.mp hy
      refine ⟨z S.X₁ w, ?_⟩
      change S.f.app ⊤ (z S.X₁ w) = x
      rw [← Scheme.Modules.H.zeroLinearEquiv_map, hw]
      exact (z S.X₂).apply_symm_apply (show Γ(S.X₂, ⊤) from x)
    · rintro ⟨w, rfl⟩
      change (S.f.app ⊤ ≫ S.g.app ⊤) w = 0
      rw [← Scheme.Modules.Hom.comp_app, S.zero, Scheme.Modules.Hom.zero_app]
      rfl
  change Nonempty (((F.obj S.X₂ : Type u) ⧸ LinearMap.range a) ≃ₗ[k] F.obj S.X₃)
  rw [← hker]
  exact ⟨b.quotKerEquivOfSurjective hb⟩

private theorem finiteDimensional_H_unit_of_isProper {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (q : ℕ) :
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    FiniteDimensional k (M.H q) := by
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsInvertible :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFiniteLocallyFree :=
    SheafOfModules.IsInvertible.isFiniteLocallyFree.{u, u, u} _
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation.{u, u, u} _
  haveI := SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
  exact Scheme.Modules.finiteDimensional_H_of_isProper (k := k) (SheafOfModules.unit X.ringCatSheaf) q

private theorem finiteDimensional_H_pushforward_unit_of_isProper {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (ν : Y ⟶ X) [ν.IsOver (Spec (.of k))] [IsAffineHom ν]
    [IsProper (Y ↘ Spec (.of k))] (q : ℕ) :
    FiniteDimensional k (((Scheme.Modules.pushforward ν).obj
      (SheafOfModules.unit Y.ringCatSheaf)).H q) := by
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  haveI := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  haveI : FiniteDimensional k (O.H q) := finiteDimensional_H_unit_of_isProper (X := Y) (k := k) q
  obtain ⟨e⟩ := Scheme.Modules.nonempty_cohomologyFunctor_iso_pushforward_of_isAffineHom k ν q
  let e' : O.H q ≃ₗ[k] ((Scheme.Modules.pushforward ν).obj O).H q :=
    (e.app ⟨O, inferInstance⟩).toLinearEquiv
  exact Module.Finite.of_surjective e'.toLinearMap e'.surjective

/-- The normalization quotient has finite-dimensional global sections on a proper scheme
over a field. -/
theorem coherentNormalizationQuotient_finite_H_zero {k : Type u} [Field k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (ν : Y ⟶ X) [IsFinite ν]
    [IsSchemeTheoreticallyDominant ν] :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    FiniteDimensional k ((coherentNormalizationQuotient ν).H 0) := by
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  letI : Y.Over (Spec (.of k)) := ⟨ν ≫ p⟩
  haveI : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  haveI : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper (ν ≫ p))
  let S : ShortComplex X.Modules := coherentNormalizationComplex ν
  haveI : FiniteDimensional k (S.X₁.H (0 + 1)) := finiteDimensional_H_unit_of_isProper (X := X) (k := k) 1
  haveI : FiniteDimensional k (S.X₂.H 0) := finiteDimensional_H_pushforward_unit_of_isProper ν 0
  have hS : S.ShortExact := coherentNormalizationComplex_shortExact ν
  exact Scheme.Modules.finiteDimensional_H_of_shortExact k hS 0

private theorem coherent_five_term_finrank {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [FiniteDimensional k (S.X₁.H 0)] [FiniteDimensional k (S.X₂.H 0)]
    [FiniteDimensional k (S.X₃.H 0)] [FiniteDimensional k (S.X₁.H 1)]
    [FiniteDimensional k (S.X₂.H 1)] [Subsingleton (S.X₃.H 1)] :
    S.X₁.finrankH k 1 + S.X₂.finrankH k 0 =
      S.X₂.finrankH k 1 + S.X₁.finrankH k 0 + S.X₃.finrankH k 0 := by
  let a := Scheme.Modules.H.mapLinearMap k S.f 0
  let b := Scheme.Modules.H.mapLinearMap k S.g 0
  let c : S.X₃.H 0 →ₗ[k] S.X₁.H 1 := Scheme.Modules.H.δLinearMap k hS 0
  let d := Scheme.Modules.H.mapLinearMap k S.f 1
  have ha : Function.Injective a := Scheme.Modules.H.injective_map_zero_of_shortExact hS
  have hba : LinearMap.ker b = LinearMap.range a := by
    ext x
    exact SetLike.ext_iff.mp (Scheme.Modules.H.ker_map_g_eq_range_map_f hS 0) x
  have hcb : LinearMap.ker c = LinearMap.range b := by
    ext x
    exact SetLike.ext_iff.mp (Scheme.Modules.H.ker_δ_eq_range_map_g hS 0) x
  have hdc : LinearMap.ker d = LinearMap.range c := by
    ext x
    exact SetLike.ext_iff.mp (Scheme.Modules.H.ker_map_f_eq_range_δ hS 0) x
  have hd : Function.Surjective d := by
    intro x
    exact (SetLike.ext_iff.mp (Scheme.Modules.H.ker_map_g_eq_range_map_f hS 1) x).mp
      (Subsingleton.elim _ 0)
  have ha' := a.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr ha, finrank_bot, add_zero] at ha'
  have hb' := b.finrank_range_add_finrank_ker
  rw [hba, ha'] at hb'
  let r := Module.finrank k c.range
  have hcb' : Module.finrank k c.ker = Module.finrank k b.range :=
    congrArg (fun U : Submodule k (S.X₃.H 0) ↦ Module.finrank k U) hcb
  have hdc' : Module.finrank k d.ker = r :=
    congrArg (fun U : Submodule k (S.X₁.H 1) ↦ Module.finrank k U) hdc
  have hdr : Module.finrank k d.range = Module.finrank k (S.X₂.H 1) :=
    (congrArg (fun U : Submodule k (S.X₂.H 1) ↦ Module.finrank k U)
      (LinearMap.range_eq_top.mpr hd)).trans (finrank_top k (S.X₂.H 1))
  have hc' : r + Module.finrank k b.range = Module.finrank k (S.X₃.H 0) :=
    (congrArg (r + ·) hcb').symm.trans c.finrank_range_add_finrank_ker
  have hd' : Module.finrank k (S.X₂.H 1) + r = Module.finrank k (S.X₁.H 1) :=
    (congrArg₂ Nat.add hdr hdc').symm.trans d.finrank_range_add_finrank_ker
  change Module.finrank k (S.X₁.H 1) + Module.finrank k (S.X₂.H 0) =
    Module.finrank k (S.X₂.H 1) + Module.finrank k (S.X₁.H 0) + Module.finrank k (S.X₃.H 0)
  omega

/-- The coherent-cohomology genus formula for a finite dominant map with a quotient
supported at finitely many closed points. -/
theorem coherentNormalization_arithmeticGenus_formula {k : Type u} [Field k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (ν : Y ⟶ X) [IsFinite ν]
    [IsSchemeTheoreticallyDominant ν]
    (hQ : HasFiniteClosedSupport (coherentNormalizationQuotient ν)) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    letI : Y.Over (Spec (.of k)) := ⟨ν ≫ p⟩
    Scheme.arithmeticGenus k X + Scheme.Modules.finrankH k (SheafOfModules.unit Y.ringCatSheaf) 0 =
      Scheme.arithmeticGenus k Y + Scheme.Modules.finrankH k (SheafOfModules.unit X.ringCatSheaf) 0 +
        (coherentNormalizationQuotient ν).finrankH k 0 := by
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  letI : Y.Over (Spec (.of k)) := ⟨ν ≫ p⟩
  haveI : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  haveI : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper (ν ≫ p))
  let S : ShortComplex X.Modules := coherentNormalizationComplex ν
  have hS : S.ShortExact := coherentNormalizationComplex_shortExact ν
  haveI (q : ℕ) : FiniteDimensional k (S.X₁.H q) :=
    finiteDimensional_H_unit_of_isProper (X := X) (k := k) q
  haveI (q : ℕ) : FiniteDimensional k (S.X₂.H q) :=
    finiteDimensional_H_pushforward_unit_of_isProper ν q
  haveI : FiniteDimensional k (S.X₃.H 0) := coherentNormalizationQuotient_finite_H_zero p ν
  haveI : Subsingleton (S.X₃.H 1) := by
    let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj S.X₃
    haveI : TopCat.Presheaf.IsFlasque F.obj := FiniteClosedSupportCohomology.isFlasque hQ
    exact TopCat.Sheaf.IsFlasque.subsingleton_H 0 F
  haveI := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  have h := coherent_five_term_finrank (k := k) S hS
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let B : X.Modules := (Scheme.Modules.pushforward ν).obj P
  let Q : X.Modules := coherentNormalizationQuotient ν
  have h₀ : B.finrankH k 0 = P.finrankH k 0 :=
    Scheme.Modules.finrankH_pushforward_of_isAffineHom k ν P 0
  have h₁ : B.finrankH k 1 = P.finrankH k 1 :=
    Scheme.Modules.finrankH_pushforward_of_isAffineHom k ν P 1
  calc
    O.finrankH k 1 + P.finrankH k 0 = O.finrankH k 1 + B.finrankH k 0 :=
      congrArg (O.finrankH k 1 + ·) h₀.symm
    _ = B.finrankH k 1 + O.finrankH k 0 + Q.finrankH k 0 := h
    _ = P.finrankH k 1 + O.finrankH k 0 + Q.finrankH k 0 :=
      congrArg (fun r ↦ r + O.finrankH k 0 + Q.finrankH k 0) h₁

end Langlands.AbelianScheme
