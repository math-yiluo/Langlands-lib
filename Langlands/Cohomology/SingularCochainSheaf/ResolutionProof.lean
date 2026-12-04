import Langlands.Cohomology.SingularCochainSheaf.ResolutionStatement
import Langlands.Cohomology.SingularCochainSheaf.ContractibleProof
import Mathlib.Topology.Sheaves.Points
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! # The sheafified singular cochains resolve the constant sheaf: proof -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

universe u

namespace Langlands.Cohomology.SingularCochainSheaf

section Fibers

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- A morphism of cochain complexes of sheaves of modules on a topological space is a
quasi-isomorphism if its fibers at all points are quasi-isomorphisms. -/
lemma quasiIso_of_sheafFiber {K L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ}
    (f : K ⟶ L)
    (h : ∀ x : X, QuasiIso
      (((Opens.pointGrothendieckTopology x).sheafFiber (A := ModuleCat.{u} R)).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.map f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  have H : ∀ (i : (Opens.pointsGrothendieckTopology X).FullSubcategory),
      IsIso (i.obj.sheafFiber.map (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) k).map f))) := by
    rintro ⟨Φ, ⟨x⟩⟩
    have hk := (h x).quasiIsoAt k
    rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff] at hk
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso
          ((Opens.pointGrothendieckTopology x).sheafFiber (A := ModuleCat.{u} R)))).app
        (Arrow.mk ((HomologicalComplex.shortComplexFunctor _ _ k).map f)))).1 hk
  exact ((Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X).jointlyReflectIsomorphisms
    (ModuleCat.{u} R)).isIso _

end Fibers

section Augmentation

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (X : TopCat.{u})

/-- The augmentation of the presheaf complex of singular cochains by the constant presheaf. -/
def presheafAugmentation :
    (CochainComplex.single₀ (X.Presheaf (ModuleCat.{u} R))).obj ((Functor.const _).obj M) ⟶
      presheafComplex R M X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨presheafConstants R M X, presheafConstants_d R M X⟩

lemma augmentation_eq :
    augmentation R M X =
      ((HomologicalComplex.singleMapHomologicalComplex
          (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) _ 0).inv.app
          ((Functor.const _).obj M)) ≫
        ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex
          _).map (presheafAugmentation R M X) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  simp [augmentation, presheafAugmentation,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The sheaf augmentation is a quasi-isomorphism if the fibers of the presheaf augmentation at
all points are. -/
lemma quasiIso_augmentation_of_presheafFiber
    (h : ∀ x : X, QuasiIso
      (((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.map (presheafAugmentation R M X))) :
    QuasiIso (augmentation R M X) := by
  have hg : QuasiIso
      (((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex
        _).map (presheafAugmentation R M X)) := by
    apply quasiIso_of_sheafFiber
    intro x
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (((Functor.mapArrowFunctor _ _).mapIso
        (Functor.mapHomologicalComplexCompIso
          ((Opens.pointGrothendieckTopology x).presheafToSheafCompSheafFiberIso
            (ModuleCat.{u} R)) (ComplexShape.up ℕ))).app
        (Arrow.mk (presheafAugmentation R M X)))).2 (h x)
  rw [augmentation_eq]
  have : QuasiIso ((HomologicalComplex.singleMapHomologicalComplex
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (ComplexShape.up ℕ) 0).inv.app
      ((Functor.const _).obj M)) := inferInstance
  exact quasiIso_comp (hφ := this) (hφ' := hg) _ _

end Augmentation

section Stalk

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {X : TopCat.{u}}

lemma exists_contractible_nhds [StronglyLocallyContractibleSpace X] {x : X} {W : Opens X}
    (hx : x ∈ W) : ∃ N : Set X, ContractibleSpace N ∧ N ⊆ W ∧ x ∈ interior N := by
  obtain ⟨N, ⟨hN, hc⟩, hNW⟩ := (contractible_basis x).mem_iff.1 (W.isOpen.mem_nhds hx)
  exact ⟨N, hc, hNW, mem_interior_iff_mem_nhds.2 hN⟩

/-- The inclusion of a subset of an open set, as a map of spaces. -/
def subsetIncl {N : Set X} {W : Opens X} (h : N ⊆ W) : TopCat.of N ⟶ (Opens.toTopCat X).obj W :=
  TopCat.ofHom ⟨fun p => ⟨p.1, h p.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of an open set into a subset containing it, as a map of spaces. -/
def openIncl {V : Opens X} {N : Set X} (h : (V : Set X) ⊆ N) :
    (Opens.toTopCat X).obj V ⟶ TopCat.of N :=
  TopCat.ofHom ⟨fun p => ⟨p.1, h p.2⟩, continuous_subtype_val.subtype_mk _⟩

lemma openIncl_comp_subsetIncl {V W : Opens X} {N : Set X} (h₁ : (V : Set X) ⊆ N)
    (h₂ : N ⊆ W) :
    openIncl h₁ ≫ subsetIncl h₂ = (Opens.toTopCat X).map (homOfLE (h₁.trans h₂)) :=
  rfl

/-- The germ at `x` of a section over an open set containing `x`. -/
abbrev germ (x : X) (U : Opens X) (hx : x ∈ U) (P : X.Presheaf (ModuleCat.{u} R)) :
    P.obj (op U) ⟶ (Opens.pointGrothendieckTopology x).presheafFiber.obj P :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber U ⟨⟨hx⟩⟩ P

lemma germ_eq_zero {x : X} {U : Opens X} {hx : x ∈ U} {P : X.Presheaf (ModuleCat.{u} R)}
    {z : P.obj (op U)} (h : germ x U hx P z = 0) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧ P.map (homOfLE hWU).op z = 0 := by
  have h' : germ x U hx P z = germ x U hx P 0 := h.trans (map_zero _).symm
  obtain ⟨W, f, ⟨⟨hW⟩⟩, -, hf⟩ :=
    ((Opens.pointGrothendieckTopology x).toPresheafFiber_eq_iff' U ⟨⟨hx⟩⟩ z 0).1 h'
  exact ⟨W, leOfHom f, hW, hf.trans (map_zero _)⟩

lemma germ_restrict {x : X} {U W : Opens X} (hWU : W ≤ U) (hx : x ∈ W)
    (P : X.Presheaf (ModuleCat.{u} R)) (z : P.obj (op U)) :
    germ x W hx P (P.map (homOfLE hWU).op z) = germ x U (hWU hx) P z :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber_w_apply (homOfLE hWU) ⟨⟨hx⟩⟩ P z

lemma germ_naturality {x : X} {U : Opens X} (hx : x ∈ U)
    {P Q : X.Presheaf (ModuleCat.{u} R)} (g : P ⟶ Q) (z : P.obj (op U)) :
    (Opens.pointGrothendieckTopology x).presheafFiber.map g (germ x U hx P z) =
      germ x U hx Q (g.app (op U) z) :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber_naturality_apply g U ⟨⟨hx⟩⟩ z

end Stalk

section Cocycle

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {X : TopCat.{u}}

lemma hom_comm_apply {K L : CochainComplex (ModuleCat.{u} R) ℕ} (g : K ⟶ L) (i j : ℕ)
    (w : K.X i) : L.d i j (g.f i w) = g.f j (K.d i j w) := by
  have := congrArg (fun φ : K.X i ⟶ L.X j => φ w) (g.comm i j)
  simp only [ConcreteCategory.comp_apply] at this
  exact this

lemma res_openIncl_subsetIncl {V W : Opens X} {N : Set X} (h₁ : (V : Set X) ⊆ N)
    (h₂ : N ⊆ W) (k : ℕ) (t : (complex R M ((Opens.toTopCat X).obj W)).X k) :
    ((complexFunctor R M).map (openIncl h₁).op).f k
        (((complexFunctor R M).map (subsetIncl h₂).op).f k t) =
      ((presheafComplex R M X).X k).map (homOfLE (h₁.trans h₂)).op t := by
  have e : (complexFunctor R M).map (subsetIncl h₂).op ≫ (complexFunctor R M).map (openIncl h₁).op =
      (complexFunctor R M).map ((Opens.toTopCat X).map (homOfLE (h₁.trans h₂))).op := by
    rw [← Functor.map_comp, ← op_comp, openIncl_comp_subsetIncl]
  have := congrArg (fun g : complex R M ((Opens.toTopCat X).obj W) ⟶
    complex R M ((Opens.toTopCat X).obj V) => g.f k t) e
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at this
  exact this

variable (M) in
lemma exists_contractible_cocycle [StronglyLocallyContractibleSpace X] (x : X) (k : ℕ)
    (y : ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).obj
      ((presheafComplex R M X).X k))
    (hy : ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).map
      ((presheafComplex R M X).d k (k + 1)) y = 0) :
    ∃ (N : Set X) (_ : ContractibleSpace N) (V : Opens X) (hVN : (V : Set X) ⊆ N) (hxV : x ∈ V)
      (w : (complex R M (TopCat.of N)).X k),
      (complex R M (TopCat.of N)).d k (k + 1) w = 0 ∧
      germ x V hxV ((presheafComplex R M X).X k)
        (((complexFunctor R M).map (openIncl hVN).op).f k w) = y := by
  obtain ⟨U, ⟨⟨hxU⟩⟩, z, rfl⟩ :=
    (Opens.pointGrothendieckTopology x).toPresheafFiber_jointly_surjective y
  change ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).map
    ((presheafComplex R M X).d k (k + 1)) (germ x U hxU _ z) = 0 at hy
  rw [germ_naturality] at hy
  obtain ⟨W, hWU, hxW, hW⟩ := germ_eq_zero hy
  obtain ⟨N, hc, hNW, hxN⟩ := exists_contractible_nhds hxW
  let V : Opens X := ⟨interior N, isOpen_interior⟩
  let zW : (complex R M ((Opens.toTopCat X).obj W)).X k :=
    ((presheafComplex R M X).X k).map (homOfLE hWU).op z
  have hzW : (complex R M ((Opens.toTopCat X).obj W)).d k (k + 1) zW = 0 := by
    have h := hom_comm_apply ((complexFunctor R M).map ((Opens.toTopCat X).map (homOfLE hWU)).op)
      k (k + 1) z
    exact h.trans hW
  refine ⟨N, hc, V, interior_subset, hxN,
    ((complexFunctor R M).map (subsetIncl hNW).op).f k zW, ?_, ?_⟩
  · exact (hom_comm_apply _ k (k + 1) zW).trans (by rw [hzW, map_zero])
  · rw [res_openIncl_subsetIncl]
    have h1 := germ_restrict (U := W) (W := V) (interior_subset.trans hNW) (show x ∈ V from hxN)
      ((presheafComplex R M X).X k) zW
    have h2 := germ_restrict hWU hxW ((presheafComplex R M X).X k) z
    exact h1.trans h2

end Cocycle

section FiberAugmentation

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (X : TopCat.{u})

lemma spaceAugmentation_f_zero (Y : TopCat.{u}) :
    (spaceAugmentation R M Y).f 0 = constants R M Y :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The fiber at `x` of the augmentation of the presheaf complex of singular cochains, as a map
from the fiber of the constant presheaf in degree zero. -/
def fiberAugmentation (x : X) :
    (CochainComplex.single₀ (ModuleCat.{u} R)).obj
        (((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).obj
          ((Functor.const _).obj M)) ⟶
      (((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).mapHomologicalComplex
        _).obj (presheafComplex R M X) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).map
        (presheafConstants R M X), by
      refine (((Opens.pointGrothendieckTopology x).presheafFiber
        (A := ModuleCat.{u} R)).map_comp _ _).symm.trans ?_
      rw [presheafConstants_d, Functor.map_zero]⟩

lemma fiberAugmentation_f_zero (x : X) :
    (fiberAugmentation R M X x).f 0 =
      ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).map
        (presheafConstants R M X) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

lemma presheafFiber_map_presheafAugmentation (x : X) :
    (HomologicalComplex.singleMapHomologicalComplex
        ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R))
        (ComplexShape.up ℕ) 0).inv.app ((Functor.const _).obj M) ≫
      (((Opens.pointGrothendieckTopology x).presheafFiber
        (A := ModuleCat.{u} R)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (presheafAugmentation R M X) = fiberAugmentation R M X x := by
  refine HomologicalComplex.from_single_hom_ext ?_
  simp [presheafAugmentation, fiberAugmentation_f_zero,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]

lemma quasiIso_fiberAugmentation [StronglyLocallyContractibleSpace X] (x : X) :
    QuasiIso (fiberAugmentation R M X x) := by
  constructor
  intro k
  cases k with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro y hy
        obtain ⟨N, hc, V, hVN, hxV, w, hw, rfl⟩ := exists_contractible_cocycle M x 0 y hy
        have h0 := (contractibleSingularCochain (TopCat.of N) R M).quasiIsoAt 0
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
          ((complex R M (TopCat.of N)).shape 0 0 (Nat.succ_ne_zero 0))] at h0
        obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 h0.1 w hw
        change ((spaceAugmentation R M (TopCat.of N)).f 0) m = w at hm
        rw [spaceAugmentation_f_zero] at hm
        refine ⟨germ x V hxV ((Functor.const _).obj M) m, ?_⟩
        change ((fiberAugmentation R M X x).f 0) (germ x V hxV ((Functor.const _).obj M) m) = _
        rw [fiberAugmentation_f_zero]
        refine (germ_naturality hxV (presheafConstants R M X) m).trans ?_
        rw [← hm]
        rfl
      · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨U, ⟨⟨hxU⟩⟩, m, rfl⟩ :=
          (Opens.pointGrothendieckTopology x).toPresheafFiber_jointly_surjective a
        change ((fiberAugmentation R M X x).f 0) (germ x U hxU ((Functor.const _).obj M) m) = 0
          at ha
        have ha' : germ x U hxU ((presheafComplex R M X).X 0)
            ((presheafConstants R M X).app (op U) m) = 0 := by
          rw [← germ_naturality hxU (presheafConstants R M X) m]
          rw [fiberAugmentation_f_zero] at ha
          exact ha
        obtain ⟨W, hWU, hxW, hW⟩ := germ_eq_zero ha'
        let σ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj W)).obj (op ⦋0⦌) :=
          (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ ⟨x, hxW⟩)
        have hm : m = 0 := congrFun hW σ
        change germ x U hxU ((Functor.const _).obj M) m = 0
        rw [hm, map_zero]
    all_goals first
      | rfl
      | exact HomologicalComplex.shape
          ((((Opens.pointGrothendieckTopology x).presheafFiber
            (A := ModuleCat.{u} R)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (presheafComplex R M X)) 0 0 (Nat.succ_ne_zero 0)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨N, hc, V, hVN, hxV, w, hw, rfl⟩ := exists_contractible_cocycle M x (n + 1) y hy
    have hC := (contractibleSingularCochain (TopCat.of N) R M).quasiIsoAt (n + 1)
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hC
    obtain ⟨ψ, hψ⟩ := hC w hw
    refine ⟨germ x V hxV ((presheafComplex R M X).X n)
      (((complexFunctor R M).map (openIncl hVN).op).f n ψ), ?_⟩
    change ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R)).map
      ((presheafComplex R M X).d n (n + 1)) (germ x V hxV _ _) = _
    refine (germ_naturality hxV ((presheafComplex R M X).d n (n + 1)) _).trans ?_
    congr 1
    exact (hom_comm_apply _ n (n + 1) ψ).trans
      (congrArg (fun t => ((complexFunctor R M).map (openIncl hVN).op).f (n + 1) t) hψ)

end FiberAugmentation

end Langlands.Cohomology.SingularCochainSheaf

namespace Langlands.Cohomology

open SingularCochainSheaf

/-- On a strongly locally contractible space the sheafified singular cochains resolve the
constant sheaf. -/
theorem singularCochainSheafResolution : SingularCochainSheafResolutionStatement.{u} := by
  intro X _ R _ M
  apply quasiIso_augmentation_of_presheafFiber
  intro x
  have e : (((Opens.pointGrothendieckTopology x).presheafFiber
      (A := ModuleCat.{u} R)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (presheafAugmentation R M X) =
      (HomologicalComplex.singleMapHomologicalComplex
        ((Opens.pointGrothendieckTopology x).presheafFiber (A := ModuleCat.{u} R))
        (ComplexShape.up ℕ) 0).hom.app ((Functor.const _).obj M) ≫ fiberAugmentation R M X x := by
    rw [← presheafFiber_map_presheafAugmentation, Iso.hom_inv_id_app_assoc]
  rw [e]
  have h₁ := quasiIso_fiberAugmentation R M X x
  exact quasiIso_comp (hφ := inferInstance) (hφ' := h₁) _ _

end Langlands.Cohomology
