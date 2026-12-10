import Langlands.Cohomology.CompactNeighborhoodCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentWeakSerre

/-! # Lifting sections near a compact set

Vanishing in degree one near a set for the kernel of an epimorphism
allows a section of the quotient to lift on a smaller neighborhood.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Langlands.Cohomology.OpenMayerVietoris

private theorem isPullback_of_shortExact {C : Type*} [Category C] [Abelian C]
    {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (p : S ⟶ T)
    [IsIso p.τ₁] : IsPullback p.τ₂ S.g T.g p.τ₃ := by
  let j : T.X₁ ⟶ pullback T.g p.τ₃ := pullback.lift T.f 0 (by simp)
  let P := ShortComplex.mk j (pullback.snd T.g p.τ₃) (by simp [j])
  have : Mono T.f := hT.mono_f
  have : Epi T.g := hT.epi_g
  have hP : P.ShortExact := by
    have hker : IsLimit (KernelFork.ofι P.f P.zero) :=
      Stacks.SheafOfModules.isLimitKernelForkPullbackSnd p.τ₃ hT.fIsKernel j (by simp [j])
        (by simp [j])
    obtain ⟨hexact, hmono⟩ := P.exact_and_mono_f_iff_f_is_kernel.mpr ⟨hker⟩
    exact ShortComplex.ShortExact.mk' hexact hmono
      (Abelian.epi_pullback_of_epi_f T.g p.τ₃)
  let r : S ⟶ P :=
    { τ₁ := p.τ₁
      τ₂ := pullback.lift p.τ₂ S.g p.comm₂₃
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply pullback.hom_ext
        · simpa [P, j] using p.comm₁₂
        · simp [P, j]
      comm₂₃ := by simp [P] }
  have : IsIso r.τ₁ := inferInstanceAs (IsIso p.τ₁)
  have : IsIso r.τ₃ := inferInstanceAs (IsIso (𝟙 S.X₃))
  have : IsIso r.τ₂ := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ r hS hP
  exact IsPullback.of_iso_pullback ⟨p.comm₂₃⟩ (asIso r.τ₂)
    (by simp [r]) (by simp [r])

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- Every section of the quotient over a neighborhood of `K` lifts on a
smaller neighborhood if the kernel has degree-one vanishing near `K`. -/
theorem exists_section_lift_of_vanishesNear
    {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)} (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) {K : Set X} (hK : CohomologyVanishesNear I 1 K)
    {U : Opens X} (hKU : K ⊆ (U : Set X)) (s : S.X₃.obj.obj (op U)) :
    ∃ (V : Opens X) (hVU : V ≤ U), K ⊆ (V : Set X) ∧
      ∃ b : S.X₂.obj.obj (op V), S.g.hom.app (op V) b = S.X₃.obj.map (homOfLE hVU).op s := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₁
  let j := e.inv ≫ I.ι.f 0
  have hj : j ≫ I.cocomplex.d 0 1 = 0 := by
    dsimp only [j]
    rw [Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
  have : Mono j := inferInstanceAs (Mono
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 S.X₁).inv ≫ I.ι.f 0))
  let T := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel j)
    (inferInstanceAs (Mono j)) (inferInstanceAs (Epi (cokernel.π j)))
  let m := cokernel.desc j (I.cocomplex.d 0 1) hj
  have hm : T.g ≫ m = I.cocomplex.d 0 1 := cokernel.π_desc _ _ _
  have hm_mono : Mono m := by
    apply (ShortComplex.Exact.mono_cokernelDesc
      (S := ShortComplex.mk j (I.cocomplex.d 0 1) hj))
    exact ShortComplex.exact_of_iso (ShortComplex.isoMk
      (S₁ := ShortComplex.mk (I.ι.f 0) (I.cocomplex.d 0 1) I.ι_f_zero_comp_complex_d)
      e (Iso.refl _) (Iso.refl _)
      (by
        change e.hom ≫ (e.inv ≫ I.ι.f 0) = I.ι.f 0 ≫ 𝟙 _
        rw [Iso.hom_inv_id_assoc, Category.comp_id])
      (by simp)) (exact₀ I)
  have hm_d : m ≫ I.cocomplex.d 1 2 = 0 := by
    apply (cancel_epi T.g).1
    rw [← Category.assoc, hm, HomologicalComplex.d_comp_d, comp_zero]
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let b₀ := Injective.factorThru j S.f
  have hb₀ : S.f ≫ b₀ = j := Injective.comp_factorThru _ _
  let c₀ : S.X₃ ⟶ T.X₃ := hS.exact.desc (b₀ ≫ T.g) (by
    rw [← Category.assoc, hb₀]
    exact T.zero)
  have hc₀ : S.g ≫ c₀ = b₀ ≫ T.g := hS.exact.g_desc _ _
  let p : S ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := b₀
      τ₃ := c₀
      comm₁₂ := by simpa [T] using hb₀.symm
      comm₂₃ := hc₀.symm }
  have : IsIso p.τ₁ := inferInstanceAs (IsIso (𝟙 S.X₁))
  let Γ (W : Opens X) := OpenDerivedEvaluation.evaluation W R
  let z (W : Opens X) := (sectionComplex I W).liftCycles ((Γ W).map (c₀ ≫ m)) 2 (by simp) (by
    change (Γ W).map (c₀ ≫ m) ≫ (Γ W).map (I.cocomplex.d 1 2) = 0
    rw [← Functor.map_comp, Category.assoc, hm_d, comp_zero, Functor.map_zero])
  obtain ⟨V, hVU, hKV, hz⟩ :=
    hK U hKU ((sectionComplex I U).homologyπ 1 (z U s))
  let sV := S.X₃.obj.map (homOfLE hVU).op s
  have hzRes : HomologicalComplex.cyclesMap (resC I hVU) 1 (z U s) = z V sV := by
    apply (ModuleCat.mono_iff_injective ((sectionComplex I V).iCycles 1)).1 inferInstance
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
      ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (z U),
      ← ConcreteCategory.comp_apply (z V), HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i]
    exact NatTrans.naturality_apply (evalRes hVU) (c₀ ≫ m) s
  have hzV : (sectionComplex I V).homologyπ 1 (z V sV) = 0 := by
    change ((sectionComplex I U).homologyπ 1 ≫
      HomologicalComplex.homologyMap (resC I hVU) 1) (z U s) = 0 at hz
    rwa [HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply, hzRes] at hz
  let D := sectionComplex I V
  let B := ShortComplex.mk (D.toCycles 0 1) (D.homologyπ 1)
    (D.toCycles_comp_homologyπ 0 1)
  have hB : B.Exact := B.exact_of_g_is_cokernel (D.homologyIsCokernel 0 1 (by simp))
  obtain ⟨x, hx⟩ :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact B).1 hB (z V sV)).mp hzV
  have : PreservesFiniteLimits (Γ V) := comp_preservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    ((CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op V))
  have hcomp : (Γ V).map T.g x = (Γ V).map c₀ sV := by
    apply (ModuleCat.mono_iff_injective ((Γ V).map m)).1 ((Γ V).map_mono m)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, hm]
    change D.d 0 1 x = (Γ V).map (c₀ ≫ m) sV
    rw [← D.toCycles_i 0 1, ConcreteCategory.comp_apply]
    exact (congrArg (fun y => D.iCycles 1 y) hx).trans
      (ConcreteCategory.congr_hom (D.liftCycles_i _ 2 (by simp) _) sV)
  let f := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let g := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ sV)
  have hw : f ≫ (Γ V).map T.g = g ≫ (Γ V).map c₀ := by
    ext
    simp [f, g, LinearMap.toSpanSingleton, hcomp]
  let q := ((Γ V).map_isPullback (isPullback_of_shortExact hS hT p)).lift f g hw
  refine ⟨V, hVU, hKV, q 1, ?_⟩
  change ((Γ V).map S.g) (q 1) = sV
  have hq : q ≫ (Γ V).map S.g = g := by
    dsimp [q, p]
    exact IsPullback.lift_snd _ _ _ _
  exact (ConcreteCategory.congr_hom hq (1 : R)).trans (LinearMap.toSpanSingleton_apply_one _ _ _)

end Langlands.Cohomology.OpenMayerVietoris
