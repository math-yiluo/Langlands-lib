import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Killing a derived class by lifting a cycle -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Langlands.Cohomology.DerivedCycleLifting

variable {C : Type*} [Category C] [Abelian C] [EnoughInjectives C]
  {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def cyclesIso (K : CochainComplex C ℕ) (Γ : C ⥤ ModuleCat.{u} R)
    [Γ.Additive] [PreservesFiniteLimits Γ] (q : ℕ) :
    Γ.obj (K.cycles q) ≅ ((Γ.mapHomologicalComplex _).obj K).cycles q :=
  (((Γ.mapHomologicalComplex _).obj K).sc q).isoCyclesOfIsLimit
    (KernelFork.mapIsLimit _ (K.sc q).cyclesIsKernel Γ)

omit [EnoughInjectives C] in
@[reassoc]
private theorem cyclesIso_hom_iCycles (K : CochainComplex C ℕ)
    (Γ : C ⥤ ModuleCat.{u} R) [Γ.Additive] [PreservesFiniteLimits Γ] (q : ℕ) :
    (cyclesIso K Γ q).hom ≫ ((Γ.mapHomologicalComplex _).obj K).iCycles q =
      Γ.map (K.iCycles q) :=
  ShortComplex.isoCyclesOfIsLimit_hom_iCycles _ _

variable {F : C} (I : InjectiveResolution F)
  (Γ Δ : C ⥤ ModuleCat.{u} R) [Γ.Additive] [Δ.Additive]
  [PreservesFiniteLimits Γ] [PreservesFiniteLimits Δ]

/-- A section of a cycle object defines a class in the right derived functor. -/
def classOfCycle (q : ℕ) : Γ.obj (I.cocomplex.cycles q) ⟶ (Γ.rightDerived q).obj F :=
  (cyclesIso I.cocomplex Γ q).hom ≫
    ((Γ.mapHomologicalComplex _).obj I.cocomplex).homologyπ q ≫
    (I.isoRightDerivedObj Γ q).inv

/-- Every class admits a cycle representative. -/
theorem classOfCycle_surjective (q : ℕ) : Function.Surjective (classOfCycle I Γ q) := by
  apply (ModuleCat.epi_iff_surjective _).mp
  dsimp only [classOfCycle]
  infer_instance

omit [EnoughInjectives C] in
/-- In an injective resolution, the differential from the term of degree `n` onto the
cycles of degree `n + 1` is an epimorphism, by exactness in positive degrees. -/
theorem epi_toCycles_succ (n : ℕ) : Epi (I.cocomplex.toCycles n (n + 1)) := by
  have hi : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
  have hk : (ComplexShape.up ℕ).next (n + 1) = n + 2 := by
    simp only [CochainComplex.next]
    rfl
  have h : (I.cocomplex.sc' n (n + 1) (n + 2)).Exact :=
    (I.cocomplex.exactAt_iff' n (n + 1) (n + 2) hi hk).mp (I.cocomplex_exactAt_succ n)
  have := h.epi_toCycles
  have he : I.cocomplex.toCycles n (n + 1) = (I.cocomplex.sc' n (n + 1) (n + 2)).toCycles ≫
      (I.cocomplex.cyclesIsoSc' n (n + 1) (n + 2) hi hk).inv := by
    rw [← HomologicalComplex.toCycles_cyclesIsoSc'_hom I.cocomplex n (n + 1) (n + 2) hi hk,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  infer_instance

/-- The first resolution term surjects onto the degree-one cycles, with
the resolved object as kernel. -/
def degreeOneCycles : ShortComplex C :=
  ShortComplex.mk (show F ⟶ I.cocomplex.X 0 from I.ι.f 0) (I.cocomplex.toCycles 0 1) (by
    rw [← cancel_mono (I.cocomplex.iCycles 1), Category.assoc, HomologicalComplex.toCycles_i,
      zero_comp, I.ι_f_zero_comp_complex_d])

/-- The short complex `degreeOneCycles I` is short exact: the augmentation is the kernel
of the differential, and the first resolution term maps onto the degree-one cycles. -/
theorem degreeOneCycles_shortExact : (degreeOneCycles I).ShortExact := by
  have : Epi (degreeOneCycles I).g := epi_toCycles_succ I 0
  have hIff ⦃W : C⦄ (a : W ⟶ I.cocomplex.X 0) :
      a ≫ I.cocomplex.d 0 1 = 0 ↔ a ≫ I.cocomplex.toCycles 0 1 = 0 := by
    rw [← cancel_mono (I.cocomplex.iCycles 1), Category.assoc,
      HomologicalComplex.toCycles_i, zero_comp]
  have h : IsLimit (KernelFork.ofι (degreeOneCycles I).f (degreeOneCycles I).zero) :=
    KernelFork.isLimitOfIsLimitOfIff' I.isLimitKernelFork _ hIff
  exact ShortComplex.ShortExact.mk' ((degreeOneCycles I).exact_of_f_is_kernel h)
    (Fork.IsLimit.mono h) inferInstance

/-- Let `τ : Γ ⟶ Δ` be a natural transformation of additive functors to modules that
preserve finite limits. If the image under `τ` of a section `c` of the cycles of degree
`n + 1` of an injective resolution is the image of a section `b` of the term of degree
`n` under the differential, then `τ` sends the derived class of `c` to zero. -/
theorem rightDerived_app_eq_zero_of_lift (τ : Γ ⟶ Δ) (n : ℕ)
    (c : Γ.obj (I.cocomplex.cycles (n + 1))) (b : Δ.obj (I.cocomplex.X n))
    (hb : Δ.map (I.cocomplex.toCycles n (n + 1)) b =
      τ.app (I.cocomplex.cycles (n + 1)) c) :
    (NatTrans.rightDerived τ (n + 1)).app F (classOfCycle I Γ (n + 1) c) = 0 := by
  let K := I.cocomplex
  let KG := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let KD := (Δ.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let φ : KG ⟶ KD := (NatTrans.mapHomologicalComplex τ _).app K
  let q := n + 1
  have hc : (cyclesIso K Γ q).hom ≫ HomologicalComplex.cyclesMap φ q =
      τ.app (K.cycles q) ≫ (cyclesIso K Δ q).hom := by
    rw [← cancel_mono (KD.iCycles q)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    erw [cyclesIso_hom_iCycles_assoc, cyclesIso_hom_iCycles]
    exact τ.naturality (K.iCycles q)
  have hd : Δ.map (K.toCycles n q) ≫ (cyclesIso K Δ q).hom = KD.toCycles n q := by
    rw [← cancel_mono (KD.iCycles q), Category.assoc, cyclesIso_hom_iCycles,
      HomologicalComplex.toCycles_i, ← Functor.map_comp, HomologicalComplex.toCycles_i]
    rfl
  have hm : classOfCycle I Γ q ≫ (NatTrans.rightDerived τ q).app F =
      (cyclesIso K Γ q).hom ≫ HomologicalComplex.cyclesMap φ q ≫
        KD.homologyπ q ≫ (I.isoRightDerivedObj Δ q).inv := by
    rw [classOfCycle, InjectiveResolution.rightDerived_app_eq τ I q]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.homologyFunctor_map]
    rw [HomologicalComplex.homologyπ_naturality_assoc]
  have hlift : (cyclesIso K Δ q).hom (τ.app (K.cycles q) c) = KD.toCycles n q b := by
    rw [← hb]
    exact ConcreteCategory.congr_hom hd b
  have hz : KD.homologyπ q (KD.toCycles n q b) = 0 := by
    change (KD.toCycles n q ≫ KD.homologyπ q) b = 0
    rw [HomologicalComplex.toCycles_comp_homologyπ]
    rfl
  change (classOfCycle I Γ q ≫ (NatTrans.rightDerived τ q).app F) c = 0
  rw [hm, ← Category.assoc (cyclesIso K Γ q).hom, hc]
  change (I.isoRightDerivedObj Δ q).inv
    (KD.homologyπ q ((cyclesIso K Δ q).hom (τ.app (K.cycles q) c))) = 0
  rw [hlift, hz, map_zero]

end Langlands.Cohomology.DerivedCycleLifting
