import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.ShortExact
import WeilConjectures.AlgebraicGeometry.ClosedImmersionPushforwardFullyFaithful
import WeilConjectures.AlgebraicGeometry.Curve.DivisorIdealSheaf
import WeilConjectures.AlgebraicGeometry.Modules.ClosedImmersion
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial

/-! # The Euler-characteristic change on adjoining a Cartier component -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.IdealSheafData

private def cokernel_idealInclusionIso {X : Scheme.{u}} (J : X.IdealSheafData) :
    cokernel J.toModulesι ≅
      (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel J.toPushforwardSubscheme))

private theorem nonempty_cokernel_invertibleModuleHom_iso_pushforward
    {X : Scheme.{u}} {M N : X.Modules} [M.IsInvertible] [N.IsInvertible]
    (φ : M ⟶ N) {J : X.IdealSheafData} (hJ : J.IsInvertible) (hφ : φ.zeroLocus = J) :
    Nonempty (cokernel φ ≅ (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj N)) := by
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible M
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible N
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible Nᵛ
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (M ⊗ Nᵛ)
  let eN := (asIso (Scheme.Modules.dualEvaluation N) : N ⊗ Nᵛ ≅ Scheme.Modules.unit X)
  let ψ : M ⊗ Nᵛ ⟶ Scheme.Modules.unit X := φ ▷ Nᵛ ≫ eN.hom
  have hψ : ψ.zeroLocus = J := by
    rw [← hφ, ← φ.zeroLocus_whiskerRight Nᵛ]
    exact (Scheme.Modules.Hom.zeroLocus_eq_of_arrowIso (φ ▷ Nᵛ) ψ
      (Arrow.isoMk (Iso.refl _) eN (by simp [ψ]))).symm
  obtain ⟨d, hd⟩ := ψ.exists_iso_toModules_zeroLocus (hψ.symm ▸ hJ)
  let d' : M ⊗ Nᵛ ≅ J.toModules := d ≪≫ eqToIso (congrArg (fun I : X.IdealSheafData ↦ I.toModules) hψ)
  have hd' : d'.hom ≫ J.toModulesι = ψ := by
    cases hψ
    simpa [d'] using hd
  have := Scheme.Modules.isEquivalence_tensorRight Nᵛ
  have e : cokernel φ ⊗ Nᵛ ≅
      (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) :=
    (PreservesCokernel.iso (tensorRight Nᵛ) φ) ≪≫
      (cokernelCompIsIso (φ ▷ Nᵛ) eN.hom).symm ≪≫
      cokernelIsoOfEq hd'.symm ≪≫ cokernelEpiComp d'.hom J.toModulesι ≪≫
      cokernel_idealInclusionIso J
  obtain ⟨p⟩ := Scheme.Modules.nonempty_pushforward_pullback_iso J.subschemeι N
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ ((β_ Nᵛ N) ≪≫ eN).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso e N ≪≫ p.symm⟩

private theorem exists_shortExact_transport
    {A : Type*} [Category A] [Abelian A] {S : ShortComplex A} (hS : S.ShortExact)
    {X₁ X₂ X₃ : A} (e₁ : X₁ ≅ S.X₁) (e₂ : X₂ ≅ S.X₂) (e₃ : X₃ ≅ S.X₃) :
    ∃ (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let f := e₁.hom ≫ S.f ≫ e₂.inv
  let g := e₂.hom ≫ S.g ≫ e₃.inv
  have h : f ≫ g = 0 := by simp [f, g, Category.assoc, ← Category.assoc S.f S.g]
  let T := ShortComplex.mk f g h
  have e : T ≅ S := ShortComplex.isoMk e₁ e₂ e₃ (by simp [T, f]) (by simp [T, g])
  exact ⟨f, g, h, ShortComplex.shortExact_of_iso e.symm hS⟩

set_option maxHeartbeats 800000 in
private theorem exists_shortExact_cartierSum_pushforward {X : Scheme.{u}}
    (I J : X.IdealSheafData) (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    let M := (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj I.toModules)
    let N := (Scheme.Modules.pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules)
    let P := (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)
    ∃ (f : M ⟶ N) (g : N ⟶ P) (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let f := toModulesOfLE (I.mul_le_left' J)
  let g := I.toModulesι
  let : I.toModules.IsInvertible := hI.isInvertible_toModules
  let : (I * J).toModules.IsInvertible := (hI.mul hJ).isInvertible_toModules
  have hseq := kernelCokernelCompSequence_exact f g
  let S := hseq.sc 3 (by decide)
  have hmono : Mono S.f := by
    let T := hseq.sc 2 (by decide)
    have hzero : T.f = 0 :=
      (isZero_kernel_of_mono g).eq_of_src _ _
    exact (ShortComplex.exact_iff_mono T hzero).mp (hseq.exact 2 (by decide))
  have hepi : Epi S.g := by
    have hcπ : Epi (cokernel.π g) := coequalizer.π_epi
    have hfac : cokernel.π (f ≫ g) ≫ S.g = cokernel.π g :=
      (cokernel.π_desc _ _ _).trans (Category.id_comp _)
    exact epi_of_epi_fac hfac
  have hS : S.ShortExact := .mk' (hseq.exact 3 (by decide)) hmono hepi
  obtain ⟨e₁⟩ := nonempty_cokernel_invertibleModuleHom_iso_pushforward f hJ
    (hI.zeroLocus_toModulesOfLE_mul hJ)
  have e₂ := cokernelIsoOfEq (toModulesOfLE_toModulesι (I.mul_le_left' J)) ≪≫
    cokernel_idealInclusionIso (I * J)
  exact exists_shortExact_transport hS e₁.symm e₂.symm (cokernel_idealInclusionIso I).symm

private theorem exists_shortExact_of_closedImmersion_pushforward
    {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] (M N P : Y.Modules)
    (h : let F := Scheme.Modules.pushforward i
      ∃ (f : F.obj M ⟶ F.obj N) (g : F.obj N ⟶ F.obj P) (h : f ≫ g = 0),
        (ShortComplex.mk f g h).ShortExact) :
    ∃ (f : M ⟶ N) (g : N ⟶ P) (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let F := Scheme.Modules.pushforward i
  have hfull := (closedImmersion_pushforward_fullyFaithful i).2
  obtain ⟨f, g, hfg, hs⟩ := h
  obtain ⟨a, ha⟩ := (hfull M N).surjective f
  obtain ⟨b, hb⟩ := (hfull N P).surjective g
  have hab : a ≫ b = 0 := by
    apply (hfull M P).injective
    simpa only [Functor.map_comp, ha, hb, Functor.map_zero] using hfg
  let S := ShortComplex.mk a b hab
  have e : S.map F ≅ ShortComplex.mk f g hfg :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa [S] using ha.symm) (by simpa [S] using hb.symm)
  exact ⟨a, b, hab, CategoryTheory.ShortExact.reflects_shortExact_of_faithful F
    (ShortComplex.shortExact_of_iso e.symm hs)⟩

/-- In the sum of two effective Cartier divisors inside a proper scheme over a
field, the Euler characteristic is that of the first divisor plus that of its
ideal restricted to the second divisor. -/
theorem cartierSum_eulerChar
    {k : Type u} [Field k] {Y X : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (i : Y ⟶ X) [IsClosedImmersion i] (I J : X.IdealSheafData)
    (hI : I.IsInvertible) (hJ : J.IsInvertible)
    (fI : I.subscheme ⟶ Y) [IsClosedImmersion fI] (h1 : fI ≫ i = I.subschemeι)
    (fJ : J.subscheme ⟶ Y) [IsClosedImmersion fJ] (h2 : fJ ≫ i = J.subschemeι)
    (fIJ : (I * J).subscheme ⟶ Y) [IsClosedImmersion fIJ] (h12 : fIJ ≫ i = (I * J).subschemeι) :
    let : I.subscheme.Over (Spec (.of k)) := ⟨fI ≫ p⟩
    let : J.subscheme.Over (Spec (.of k)) := ⟨fJ ≫ p⟩
    let : (I * J).subscheme.Over (Spec (.of k)) := ⟨fIJ ≫ p⟩
    (𝟙_ (I * J).subscheme.Modules).eulerChar k =
      (𝟙_ I.subscheme.Modules).eulerChar k +
        ((Scheme.Modules.pullback J.subschemeι).obj I.toModules).eulerChar k := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : IsNoetherian Y := Scheme.Modules.isNoetherian_of_isProper k (X := Y)
  let : I.subscheme.Over (Spec (.of k)) := ⟨fI ≫ p⟩
  let : J.subscheme.Over (Spec (.of k)) := ⟨fJ ≫ p⟩
  let : (I * J).subscheme.Over (Spec (.of k)) := ⟨fIJ ≫ p⟩
  have : fI.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : fJ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : fIJ.IsOver (Spec (.of k)) := ⟨rfl⟩
  let L := (Scheme.Modules.pullback J.subschemeι).obj I.toModules
  let : I.toModules.IsInvertible := hI.isInvertible_toModules
  have : L.IsInvertible := inferInstanceAs (((Scheme.Modules.pullback J.subschemeι).obj I.toModules).IsInvertible)
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible L
  have : L.IsQuasicoherent := Scheme.Modules.IsInvertible.isQuasicoherent L
  have : L.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree L
  have : L.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation L
  let M := (Scheme.Modules.pushforward fJ).obj L
  let N := (Scheme.Modules.pushforward fIJ).obj (𝟙_ (I * J).subscheme.Modules)
  let P := (Scheme.Modules.pushforward fI).obj (𝟙_ I.subscheme.Modules)
  let eJ : (Scheme.Modules.pushforward i).obj M ≅ (Scheme.Modules.pushforward J.subschemeι).obj L :=
    (Scheme.Modules.pushforwardComp fJ i).app L ≪≫
      eqToIso (congrArg (fun j ↦ (Scheme.Modules.pushforward j).obj L) h2)
  let eIJ : (Scheme.Modules.pushforward i).obj N ≅
      (Scheme.Modules.pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules) :=
    (Scheme.Modules.pushforwardComp fIJ i).app _ ≪≫
      eqToIso (congrArg (fun j ↦ (Scheme.Modules.pushforward j).obj (𝟙_ (I * J).subscheme.Modules)) h12)
  let eI : (Scheme.Modules.pushforward i).obj P ≅
      (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) :=
    (Scheme.Modules.pushforwardComp fI i).app _ ≪≫
      eqToIso (congrArg (fun j ↦ (Scheme.Modules.pushforward j).obj (𝟙_ I.subscheme.Modules)) h1)
  obtain ⟨a, b, hab, hs⟩ := exists_shortExact_cartierSum_pushforward I J hI hJ
  obtain ⟨f, g, hfg, hS⟩ := exists_shortExact_of_closedImmersion_pushforward i M N P
    (exists_shortExact_transport hs eJ eIJ eI)
  have : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward_of_isClosedImmersion fJ _
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward_of_isClosedImmersion fIJ _
  have : P.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward_of_isClosedImmersion fI _
  have : M.IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isClosedImmersion fJ L
  have : N.IsFinitePresentation := by
    let F : (I * J).subscheme.Modules := 𝟙_ (I * J).subscheme.Modules
    have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible F
    have : F.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree F
    have : F.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation F
    exact Scheme.Modules.isFinitePresentation_pushforward_of_isClosedImmersion fIJ F
  have : P.IsFinitePresentation := by
    let F : I.subscheme.Modules := 𝟙_ I.subscheme.Modules
    have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible F
    have : F.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree F
    have : F.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation F
    exact Scheme.Modules.isFinitePresentation_pushforward_of_isClosedImmersion fI F
  obtain ⟨d, hd⟩ := Scheme.Modules.exists_forall_subsingleton_H k (X := Y)
  have := Scheme.Modules.finiteDimensional_H_of_isProper (k := k) M
  have := Scheme.Modules.finiteDimensional_H_of_isProper (k := k) N
  have := Scheme.Modules.finiteDimensional_H_of_isProper (k := k) P
  have hχ := Scheme.Modules.eulerChar_eq_add_of_shortExact k hS d (hd M) (hd N) (hd P)
  change N.eulerChar k = M.eulerChar k + P.eulerChar k at hχ
  rw [Scheme.Modules.eulerChar_pushforward_of_isAffineHom k fIJ,
    Scheme.Modules.eulerChar_pushforward_of_isAffineHom k fJ,
    Scheme.Modules.eulerChar_pushforward_of_isAffineHom k fI, add_comm] at hχ
  exact hχ

end Langlands.AbelianScheme
