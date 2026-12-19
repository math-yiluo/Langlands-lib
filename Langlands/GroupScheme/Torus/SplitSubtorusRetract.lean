import Langlands.GroupScheme.Torus.CocharacterSublattice

/-! # Split subtori with a retraction, from a direct summand of the cocharacters -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {F : Type u} [Field F]

local notation "B" => Spec (CommRingCat.of F)

namespace SplitSubtorusRetract

/-- Realize an integral cocharacter map by summing the coordinate projections followed by
the corresponding images of the coordinate cocharacters. -/
def homOfCocharacterMap {I : Type u} [Fintype I] {A C : CommGroupScheme B}
    (e : A ≅ splitTorus.commGroupScheme B I)
    (f : cocharacterLattice A →ₗ[ℤ] cocharacterLattice C) : A ⟶ C :=
  e.hom ≫ ∑ i, splitTorus.proj B I i ≫ f (splitTorus.single B I i ≫ e.inv)

theorem comp_homOfCocharacterMap {I : Type u} [Fintype I] {A C : CommGroupScheme B}
    (e : A ≅ splitTorus.commGroupScheme B I)
    (f : cocharacterLattice A →ₗ[ℤ] cocharacterLattice C) (ν : cocharacterLattice A) :
    ν ≫ homOfCocharacterMap e f = f ν := by
  let c := splitTorus.cocharacterLatticeEquiv F I (ν ≫ e.hom)
  have hν : ∑ i, c i • (splitTorus.single B I i ≫ e.inv) = ν := by
    calc
      _ = (∑ i, c i • splitTorus.single B I i) ≫ e.inv := by
        simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
      _ = (ν ≫ e.hom) ≫ e.inv := by
        rw [← splitTorus.cocharacterLatticeEquiv_symm_eq]
        exact congrArg (fun v => v ≫ e.inv)
          ((splitTorus.cocharacterLatticeEquiv F I).symm_apply_apply (ν ≫ e.hom))
      _ = ν := by simp
  calc
    ν ≫ homOfCocharacterMap e f =
        ∑ i, c i • f (splitTorus.single B I i ≫ e.inv) := by
      rw [homOfCocharacterMap, ← Category.assoc, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (ν ≫ e.hom) ≫ splitTorus.proj B I i = c i • 𝟙 (Gm B) :=
        eq_gmEndEquiv_zsmul F _
      rw [← Category.assoc, hi, Preadditive.zsmul_comp, Category.id_comp]
    _ = f ν := by simp only [← map_smul, ← map_sum, hν]

theorem hom_ext_of_cocharacters {I : Type u} [Fintype I] {A C : CommGroupScheme B}
    (e : A ≅ splitTorus.commGroupScheme B I) {f g : A ⟶ C}
    (h : ∀ ν : cocharacterLattice A, ν ≫ f = ν ≫ g) : f = g := by
  apply (cancel_epi e.inv).mp
  let d := ∑ i, splitTorus.proj B I i ≫ splitTorus.single B I i
  have hd : d = 𝟙 _ := splitTorus.sum_proj_comp_single B I
  calc
    e.inv ≫ f = d ≫ (e.inv ≫ f) := by rw [hd, Category.id_comp]
    _ = d ≫ (e.inv ≫ g) := by
      simp only [d, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Category.assoc] using
        congrArg (fun v : cocharacterLattice C => splitTorus.proj B I i ≫ v)
          (h (splitTorus.single B I i ≫ e.inv))
    _ = e.inv ≫ g := by rw [hd, Category.id_comp]

end SplitSubtorusRetract

open SplitSubtorusRetract

/-- Homomorphisms out of a split torus are determined by their values on cocharacters. -/
theorem IsSplitTorus.hom_ext_of_cocharacters_over_field {A C : CommGroupScheme B}
    (hA : IsSplitTorus A.toGrp) {f g : A ⟶ C}
    (h : ∀ ν : cocharacterLattice A, ν ≫ f = ν ≫ g) : f = g := by
  let I := hA.choose
  let : Finite I := hA.choose_spec.choose
  let : Fintype I := Fintype.ofFinite I
  let eA : A ≅ splitTorus.commGroupScheme B I :=
    CommGroupScheme.isoOfGroupIso hA.choose_spec.choose_spec.some
  exact SplitSubtorusRetract.hom_ext_of_cocharacters eA h

/-- Every `ℤ`-linear map of cocharacter lattices out of a split torus is induced by a
homomorphism of commutative group schemes. -/
theorem IsSplitTorus.exists_hom_of_cocharacterMap {A C : CommGroupScheme B}
    (hA : IsSplitTorus A.toGrp) (f : cocharacterLattice A →ₗ[ℤ] cocharacterLattice C) :
    ∃ h : A ⟶ C, ∀ ν : cocharacterLattice A, ν ≫ h = f ν := by
  let I := hA.choose
  let : Finite I := hA.choose_spec.choose
  let : Fintype I := Fintype.ofFinite I
  let eA : A ≅ splitTorus.commGroupScheme B I :=
    CommGroupScheme.isoOfGroupIso hA.choose_spec.choose_spec.some
  exact ⟨homOfCocharacterMap eA f, comp_homOfCocharacterMap eA f⟩

/-- The cocharacter lattice of a split torus is a free `ℤ`-module of finite rank. -/
theorem IsSplitTorus.free_finite_cocharacterLattice {A : CommGroupScheme B}
    (hA : IsSplitTorus A.toGrp) :
    Module.Free ℤ (cocharacterLattice A) ∧ Module.Finite ℤ (cocharacterLattice A) := by
  let I := hA.choose
  let : Finite I := hA.choose_spec.choose
  let : Fintype I := Fintype.ofFinite I
  let eA : A ≅ splitTorus.commGroupScheme B I :=
    CommGroupScheme.isoOfGroupIso hA.choose_spec.choose_spec.some
  let cA : cocharacterLattice A ≃ₗ[ℤ] (I → ℤ) := ((cocharacterLattice.congr eA).trans
    (splitTorus.cocharacterLatticeEquiv F I)).toIntLinearEquiv
  exact ⟨Module.Free.of_equiv cA.symm, Module.Finite.equiv cA.symm⟩

/-- The kernel of a `ℤ`-linear map from a finitely generated module to a torsion-free module
is a direct summand: it has a linear retraction. -/
theorem exists_retraction_ker {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ N] (φ : M →ₗ[ℤ] N) :
    ∃ π : M →ₗ[ℤ] LinearMap.ker φ, ∀ x : LinearMap.ker φ, π x = x := by
  have : Module.Finite ℤ (LinearMap.range φ) := Module.Finite.range φ
  have : Module.Free ℤ (LinearMap.range φ) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  have hker (x : M) : x - s (φ.rangeRestrict x) ∈ LinearMap.ker φ := by
    have h : φ (s (φ.rangeRestrict x)) = φ x :=
      congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  refine ⟨(LinearMap.id - s ∘ₗ φ.rangeRestrict).codRestrict (LinearMap.ker φ) hker, ?_⟩
  intro x
  apply Subtype.ext
  have hx : φ.rangeRestrict x = 0 := Subtype.ext (by simp)
  simp [hx]

/-- A split torus `torus` with a homomorphism `hom` to `S` and a retraction `retraction` of
it, whose cocharacters map isomorphically onto the submodule `L` of the cocharacters of `S`. -/
structure SplitSubtorusRetract {F : Type u} [Field F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (L : Submodule ℤ (cocharacterLattice S)) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  isSplit : IsSplitTorus torus.toGrp
  latticeEquiv : cocharacterLattice torus ≃ₗ[ℤ] L
  hom : torus ⟶ S
  retraction : S ⟶ torus
  hom_cocharacter (ν : cocharacterLattice torus) :
    ν ≫ hom = (latticeEquiv ν : cocharacterLattice S)
  hom_retraction : hom ≫ retraction = 𝟙 torus

namespace SplitSubtorusRetract

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {L : Submodule ℤ (cocharacterLattice S)} (R : SplitSubtorusRetract L)

theorem cocharacter_mem (ν : cocharacterLattice R.torus) : ν ≫ R.hom ∈ L := by
  rw [R.hom_cocharacter]
  exact (R.latticeEquiv ν).2

theorem exists_cocharacter {c : cocharacterLattice S} (h : c ∈ L) :
    ∃ ν : cocharacterLattice R.torus, ν ≫ R.hom = c :=
  ⟨R.latticeEquiv.symm ⟨c, h⟩, by rw [R.hom_cocharacter, LinearEquiv.apply_symm_apply]⟩

theorem cocharacter_injective :
    Function.Injective (fun ν : cocharacterLattice R.torus => ν ≫ R.hom) := by
  intro ν μ h
  have h' : ν ≫ R.hom = μ ≫ R.hom := h
  rw [R.hom_cocharacter, R.hom_cocharacter] at h'
  exact R.latticeEquiv.injective (Subtype.ext h')

/-- A homomorphism from a split torus whose cocharacters lie in `L` factors through `hom`,
by its composite with the retraction. -/
theorem retraction_hom_of_cocharacters {C : CommGroupScheme B} (hC : IsSplitTorus C.toGrp)
    (h : C ⟶ S) (hL : ∀ ν : cocharacterLattice C, ν ≫ h ∈ L) :
    (h ≫ R.retraction) ≫ R.hom = h := by
  apply hC.hom_ext_of_cocharacters_over_field
  intro ν
  obtain ⟨μ, hμ⟩ := R.exists_cocharacter (hL ν)
  rw [← Category.assoc, ← Category.assoc, ← hμ, Category.assoc μ R.hom, R.hom_retraction,
    Category.comp_id]

/-- The underlying morphism of schemes of `hom` is a monomorphism, since `hom` has a
retraction. -/
theorem mono_hom : Mono (CommGroupScheme.groupHom R.hom).hom.hom.left := by
  have h : (CommGroupScheme.groupHom R.hom).hom.hom.left ≫
      (CommGroupScheme.groupHom R.retraction).hom.hom.left = 𝟙 _ := by
    change (CommGroupScheme.groupHom (R.hom ≫ R.retraction)).hom.hom.left = 𝟙 _
    rw [R.hom_retraction]
    rfl
  exact ⟨fun g g' hgg => by
    have := congrArg (fun k => k ≫ (CommGroupScheme.groupHom R.retraction).hom.hom.left) hgg
    simpa only [Category.assoc, h, Category.comp_id] using this⟩

end SplitSubtorusRetract

/-- A direct summand `L` of the cocharacters of a split torus `S`, given by a linear
retraction `π`, is realized by a split torus with a homomorphism to `S` and a retraction. -/
def IsSplitTorus.splitSubtorusRetract {S : CommGroupScheme B} (hS : IsSplitTorus S.toGrp)
    (L : Submodule ℤ (cocharacterLattice S)) (π : cocharacterLattice S →ₗ[ℤ] L)
    (hπ : ∀ x : L, π x = x) : SplitSubtorusRetract L := by
  let I := hS.choose
  letI : Finite I := hS.choose_spec.choose
  letI : Fintype I := Fintype.ofFinite I
  let eS : S ≅ splitTorus.commGroupScheme B I :=
    CommGroupScheme.isoOfGroupIso hS.choose_spec.choose_spec.some
  let cS : cocharacterLattice S ≃ₗ[ℤ] (I → ℤ) := ((cocharacterLattice.congr eS).trans
    (splitTorus.cocharacterLatticeEquiv F I)).toIntLinearEquiv
  let b := Submodule.basisOfPid ((Pi.basisFun ℤ I).map cS.symm) L
  let J := ULift.{u} (Fin b.1)
  let bL : Module.Basis J ℤ L := b.2.reindex Equiv.ulift.symm
  let A := splitTorus.commGroupScheme B J
  let eL : cocharacterLattice A ≃ₗ[ℤ] L :=
    (splitTorus.cocharacterLatticeEquiv F J).toIntLinearEquiv.trans bL.equivFun.symm
  let h : A ⟶ S := homOfCocharacterMap (Iso.refl A) (L.subtype.comp eL.toLinearMap)
  let r : S ⟶ A := homOfCocharacterMap eS (eL.symm.toLinearMap.comp π)
  have hh (ν : cocharacterLattice A) : ν ≫ h = (eL ν : cocharacterLattice S) :=
    comp_homOfCocharacterMap (Iso.refl A) _ ν
  have hr (ν : cocharacterLattice S) : ν ≫ r = eL.symm (π ν) :=
    comp_homOfCocharacterMap eS _ ν
  exact
    { torus := A
      isSplit := isSplitTorus_splitTorus J
      latticeEquiv := eL
      hom := h
      retraction := r
      hom_cocharacter := hh
      hom_retraction := by
        apply SplitSubtorusRetract.hom_ext_of_cocharacters (Iso.refl A)
        intro ν
        rw [← Category.assoc, hh, hr, Category.comp_id, hπ, LinearEquiv.symm_apply_apply] }

end Langlands.GroupScheme
