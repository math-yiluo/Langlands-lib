import Langlands.Endoscopy.MW.SplitCenter
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Torus.RelativeMonomorphismClosedImmersion
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Construction of the fixed split center -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace
open scoped TensorProduct

universe u

namespace Langlands.Endoscopy.MW

namespace SplitCenter

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {A S : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem cancel {H K : GroupScheme (Spec (CommRingCat.of F))}
    {i : K ⟶ G} (hi : IsClosedSubgroup i) {a b : H ⟶ K} (h : a ≫ i = b ≫ i) :
    a = b := by
  have := hi.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

theorem hom_ext (C : SplitCenter θ) {a b : S ⟶ C.torus}
    (h : CommGroupScheme.groupHom a ≫ C.i = CommGroupScheme.groupHom b ≫ C.i) : a = b :=
  congrArg Additive.ofMul (cancel C.central.1.2 h)

private theorem restrict [IsAffineHom G.X.hom] (θ : G ≅ G)
    {j : A.toGrp ⟶ G} (hj : IsSplitComponent j) :
    ∃ d : A ⟶ A, CommGroupScheme.groupHom d ≫ j = j ≫ θ.hom := by
  obtain ⟨d, hd⟩ := hj.exists_factor hj.1.1.1 (hj.1.2.comp_iso θ)
  exact ⟨Additive.ofMul d, hd⟩

private theorem fixed_factor {j : A.toGrp ⟶ G} (hj : IsSplitComponent j)
    {d : A ⟶ A} (hd : CommGroupScheme.groupHom d ≫ j = j ≫ θ.hom)
    (a : S ⟶ A) :
    a ≫ d = a ↔ (CommGroupScheme.groupHom a ≫ j) ≫ θ.hom = CommGroupScheme.groupHom a ≫ j := by
  rw [Category.assoc, ← hd, ← Category.assoc]
  change a ≫ d = a ↔ CommGroupScheme.groupHom (a ≫ d) ≫ j = CommGroupScheme.groupHom a ≫ j
  exact ⟨fun h => by rw [h], fun h => congrArg Additive.ofMul (cancel hj.1.1.2 h)⟩

theorem exists_of_reductive (θ : G ≅ G) (hG : IsConnectedReductive G) :
    Nonempty (SplitCenter θ) := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨A, j, hj⟩ := (splitComponentStatement F G hG).1
  obtain ⟨d, hd⟩ := restrict θ hj
  have hA := hj.1.1.1
  obtain ⟨hfree, hfin⟩ := hA.free_finite_cocharacterLattice
  let φ := cocharacterMapInt d - LinearMap.id
  have hφ : ∀ ν, ν ∈ LinearMap.ker φ ↔ ν ≫ d = ν := by
    intro ν
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  obtain ⟨π, hπ⟩ := exists_retraction_ker φ
  let R := hA.splitSubtorusRetract (LinearMap.ker φ) π hπ
  have hRd : R.hom ≫ d = R.hom :=
    R.isSplit.hom_ext_of_cocharacters_over_field fun ν => by
      rw [← Category.assoc]
      exact (hφ _).mp (R.cocharacter_mem ν)
  let i := CommGroupScheme.groupHom R.hom ≫ j
  have hmono : Mono i.hom.hom := by
    have : Mono (CommGroupScheme.groupHom R.hom).hom.hom := by
      have := R.mono_hom
      exact Over.mono_of_mono_left _
    have := hj.1.1.2.mono_overHom
    rw [Grp.comp_hom_hom]
    infer_instance
  have hc : IsCentralSplitTorus i :=
    ⟨⟨R.isSplit, R.isSplit.isClosedSubgroup_of_mono i⟩, hj.1.2.comp _⟩
  refine ⟨⟨R.torus, i, hc, (fixed_factor hj hd R.hom).mp hRd, ?_⟩⟩
  intro S f hS hf hfix
  obtain ⟨g, hg⟩ := hj.exists_factor hS hf
  let a : S ⟶ A := Additive.ofMul g
  have ha : CommGroupScheme.groupHom a ≫ j = f := hg
  have had : a ≫ d = a := (fixed_factor hj hd a).mpr (by rw [ha, hfix])
  have hfac := R.retraction_hom_of_cocharacters hS a fun ν =>
    (hφ _).mpr (by rw [Category.assoc, had])
  refine ⟨a ≫ R.retraction, ?_⟩
  change CommGroupScheme.groupHom ((a ≫ R.retraction) ≫ R.hom) ≫ j = f
  rw [hfac, ha]

theorem unique_iso (C D : SplitCenter θ) :
    ∃! e : C.torus ≅ D.torus, CommGroupScheme.groupHom e.hom ≫ D.i = C.i := by
  obtain ⟨a, ha⟩ := D.universal _ C.i C.central.1.1 C.central.2 C.fixed
  obtain ⟨b, hb⟩ := C.universal _ D.i D.central.1.1 D.central.2 D.fixed
  have hab : a ≫ b = 𝟙 _ := by
    apply C.hom_ext
    change CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom b ≫ C.i = 𝟙 _ ≫ C.i
    rw [hb, ha, Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    apply D.hom_ext
    change CommGroupScheme.groupHom b ≫ CommGroupScheme.groupHom a ≫ D.i = 𝟙 _ ≫ D.i
    rw [ha, hb, Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha, fun e he => Iso.ext (D.hom_ext (he.trans ha.symm))⟩

theorem finite_parameters (C : SplitCenter θ) : FiniteDimensional ℝ C.parameters := by
  have := C.central.1.1.free_finite_cocharacterLattice.2
  exact inferInstanceAs (Module.Finite ℝ (ℝ ⊗[ℤ] cocharacterLattice C.torus))

private theorem extend_fixed {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (a : M →ₗ[ℤ] N) (d : N →ₗ[ℤ] N) (ha : Function.Injective a)
    (hd : ∀ ν, ν ∈ LinearMap.range a ↔ d ν = ν) :
    Function.Injective (a.baseChange ℝ) ∧
    ∀ v, v ∈ LinearMap.range (a.baseChange ℝ) ↔ d.baseChange ℝ v = v := by
  have hex : Function.Exact a (d - LinearMap.id : N →ₗ[ℤ] N) := by
    intro ν
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact (hd ν).symm
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) a ha, fun v => ?_⟩
  have h := Module.Flat.lTensor_exact ℝ hex v
  rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at h
  exact h.symm

private theorem comparison [IsAffineHom G.X.hom] (C : SplitCenter θ) (j : A.toGrp ⟶ G)
    (hj : IsSplitComponent j) :
    ∃ (d : A ⟶ A) (u : C.torus ⟶ A),
      CommGroupScheme.groupHom d ≫ j = j ≫ θ.hom ∧
      CommGroupScheme.groupHom u ≫ j = C.i ∧
      Function.Injective (cocharacterMapInt u) ∧
      (∀ ν : cocharacterLattice A, ν ∈ LinearMap.range (cocharacterMapInt u) ↔ ν ≫ d = ν) ∧
      Function.Injective (cocharacterMapReal u) ∧
      (∀ v : V A, v ∈ LinearMap.range (cocharacterMapReal u) ↔ cocharacterMapReal d v = v) := by
  obtain ⟨d, hd⟩ := restrict θ hj
  obtain ⟨g, hg⟩ := hj.exists_factor C.central.1.1 C.central.2
  let u : C.torus ⟶ A := Additive.ofMul g
  have hu : CommGroupScheme.groupHom u ≫ j = C.i := hg
  have hud := (fixed_factor hj hd u).mpr (by rw [hu, C.fixed])
  have hinj : Function.Injective (cocharacterMapInt u) := by
    intro a b h
    change a ≫ u = b ≫ u at h
    apply C.hom_ext
    rw [← hu, ← Category.assoc, ← Category.assoc]
    change CommGroupScheme.groupHom (a ≫ u) ≫ j = CommGroupScheme.groupHom (b ≫ u) ≫ j
    rw [h]
  have hr : ∀ ν : cocharacterLattice A, ν ∈ LinearMap.range (cocharacterMapInt u) ↔ ν ≫ d = ν := by
    intro ν
    constructor
    · rintro ⟨a, rfl⟩
      change (a ≫ u) ≫ d = a ≫ u
      rw [Category.assoc, hud]
    · intro h
      obtain ⟨a, ha⟩ := C.universal _ _ isSplitTorus_gm (hj.1.2.comp _)
        ((fixed_factor hj hd ν).mp h)
      rw [← hu, ← Category.assoc] at ha
      exact ⟨a, congrArg Additive.ofMul (cancel hj.1.1.2 ha)⟩
  exact ⟨d, u, hd, hu, hinj, hr, extend_fixed _ (cocharacterMapInt d) hinj hr⟩

theorem ordinary (C : SplitCenter (Iso.refl G)) : IsSplitComponent C.i := by
  refine ⟨C.central, ?_⟩
  intro A j hj f hf
  obtain ⟨a, ha⟩ := C.universal _ j hj.1.1 hj.2 (Category.comp_id _)
  refine ⟨CommGroupScheme.groupHom a, cancel C.central.1.2 ?_, cancel hj.1.2 ?_⟩
  · rw [Category.assoc, ha, hf, Category.id_comp]
  · rw [Category.assoc, hf, ha, Category.id_comp]

end SplitCenter

theorem splitCenterStatement : SplitCenterStatement.{u} := by
  intro F _ G θ
  exact ⟨SplitCenter.exists_of_reductive θ, SplitCenter.unique_iso, SplitCenter.finite_parameters,
    fun C _ j => SplitCenter.comparison C j, SplitCenter.ordinary⟩

end Langlands.Endoscopy.MW
