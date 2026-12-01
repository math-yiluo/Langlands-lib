import Langlands.Representation.Category.DecompositionCenterAssembly
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.CuspidalSupport.CenterActionSpan
import Langlands.Representation.Jacquet.SmallFixedVectorGenerator
import Mathlib.LinearAlgebra.DFinsupp

/-! # Center admissibility from generators of the smooth representation blocks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uG uV uI

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]

set_option hygiene false in
local notation "Rep" => SmoothRep.{0, uG, uV} ℂ G
local notation "Z" => CatCenter Rep
local notation "Alg" => MonoidAlgebra ℂ G

private abbrev moduleMap {A B : Rep} (f : A ⟶ B) :
    A.representation.asModule →ₗ[Alg] B.representation.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f)

private theorem generatorRanges_eq_top {I : Type uI} {P : I → ObjectProperty Rep}
    (hP : Renard.IsCategoryDecomposition P) (B : I → Rep)
    (hgen : ∀ i {X Y : Rep}, P i X → P i Y → ∀ f g : X ⟶ Y,
      f ≠ g → ∃ h : B i ⟶ X, h ≫ f ≠ h ≫ g) (A : Rep) :
    (⨆ f : Σ i, B i ⟶ A, LinearMap.range (moduleMap f.2)) = ⊤ := by
  classical
  let S := ⨆ f : Σ i, B i ⟶ A, LinearMap.range (moduleMap f.2)
  let U := Subrepresentation.ofSubmodule' S
  let q := mkQ A U
  have hqf (i : I) (f : B i ⟶ A) : f ≫ q = 0 := by
    apply ObjectProperty.hom_ext
    ext v
    change Submodule.Quotient.mk (hom f v) = 0
    apply (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr
    exact (le_iSup (fun f : Σ i, B i ⟶ A => LinearMap.range (moduleMap f.2)) ⟨i, f⟩)
      ⟨v, rfl⟩
  obtain ⟨X, incl, hX, ⟨hc⟩⟩ := hP.1 A
  obtain ⟨Y, incl', hY, ⟨hc'⟩⟩ := hP.1 (quotient A U)
  have hq : q = 0 := by
    apply Cofan.IsColimit.hom_ext hc
    intro i
    let f := (incl i ≫ q) ≫ cofanProjection hc' i
    have hf : f = 0 := by
      by_contra hne
      obtain ⟨h, hh⟩ := hgen i (hX i) (hY i) f 0 hne
      apply hh
      have he := hqf i (h ≫ incl i)
      change h ≫ (incl i ≫ q) ≫ cofanProjection hc' i = h ≫ 0
      simpa only [Category.assoc, comp_zero, zero_comp] using
        congrArg (fun a => a ≫ cofanProjection hc' i) he
    have he := comp_cofanComponent hP.2 hY hc' (incl i ≫ q) i (hX i)
    change f ≫ incl' i = incl i ≫ q at he
    rw [hf, zero_comp] at he
    change incl i ≫ q = incl i ≫ 0
    rw [comp_zero]
    exact he.symm
  apply top_unique
  intro v _
  have hv := congrArg (fun f => hom f v) hq
  change Submodule.Quotient.mk v = 0 at hv
  exact (Submodule.Quotient.mk_eq_zero U.toSubmodule).mp hv

private abbrev Fixed (K : Subgroup G) (A : Rep) := ↥(fixedVectors A.representation K)

private def fixedCenterAction (K : Subgroup G) (A : Rep) : Z →+* Module.End ℂ (Fixed K A) where
  toFun z := fixedVectorsMap (hom (z.app A)) K
  map_one' := by ext x; rfl
  map_mul' z w := by
    rw [CatCenter.mul_app']
    ext x
    rfl
  map_zero' := by ext x; rfl
  map_add' z w := by ext x; rfl

local instance fixedCenterModule (K : Subgroup G) (A : Rep) : Module Z (Fixed K A) :=
  Module.compHom _ (fixedCenterAction K A)

private def centerFixedMap (K : Subgroup G) {A B : Rep} (f : A ⟶ B) :
    Fixed K A →ₗ[Z] Fixed K B where
  toFun := fixedVectorsMap (hom f) K
  map_add' := map_add (fixedVectorsMap (hom f) K)
  map_smul' z x := by
    apply Subtype.ext
    exact congrArg (fun g => hom g x.val) (z.naturality f).symm

private theorem exists_fixed_sum [IsTopologicalGroup G] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) {I : Type uI} {B : I → Rep} {A : Rep}
    (f : ∀ i, B i ⟶ A) (t : Finset I) (x : Fixed K.toSubgroup A)
    (hx : A.representation.asModuleEquiv.symm x.val ∈
      ⨆ i ∈ t, LinearMap.range (moduleMap (f i))) :
    ∃ v : ∀ i, Fixed K.toSubgroup (B i), (∑ i ∈ t, centerFixedMap K.toSubgroup (f i) (v i)) = x := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hx
  choose v hv using fun i => (w i).property
  have hsum : (∑ i ∈ t, hom (f i) (v i)) = x.val := by
    have h := congrArg A.representation.asModuleEquiv hw
    rw [map_sum, LinearEquiv.apply_symm_apply] at h
    rw [Finset.sum_congr rfl (fun i _ => congrArg A.representation.asModuleEquiv (hv i).symm)] at h
    exact h
  refine ⟨fun i => ⟨Compact.averageMap (B i).representation (B i).isSmooth K hK (v i),
    Compact.averageMap_mem_fixedVectors _ _ _ _ _⟩, ?_⟩
  apply Subtype.ext
  change (fixedVectors A.representation K.toSubgroup).subtype (∑ i ∈ t, _) = x.val
  rw [map_sum, ← Compact.averageMap_id _ A.isSmooth K hK x.val x.property, ← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact LinearMap.congr_fun
    (Compact.averageMap_commute _ _ (B i).isSmooth A.isSmooth K hK (hom (f i))) (v i)

private theorem finite_fixed_of_finite_end [IsTopologicalGroup G] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) [Small.{uV} (G ⧸ K.toSubgroup)]
    {I : Type uI} {P : I → ObjectProperty Rep}
    (hP : Renard.IsCategoryDecomposition P) (B : I → Rep) (hB : ∀ i, P i (B i))
    (hgen : ∀ A : Rep, (⨆ f : Σ i, B i ⟶ A, LinearMap.range (moduleMap f.2)) = ⊤)
    (i : I) {n : ℕ} (e : Fin n → (B i ⟶ B i))
    (he : ∀ f : B i ⟶ B i, ∃ z : Fin n → Z, f = ∑ j, e j ≫ (z j).app (B i)) :
    Module.Finite Z (Fixed K.toSubgroup (B i)) := by
  classical
  let D : Rep := Jacquet.smallFixedVectorGenerator K
  let unit := Jacquet.smallFixedVectorUnit.{uG, uV} K
  obtain ⟨A, incl, hA, ⟨hc⟩⟩ := hP.1 D
  let projection := cofanProjection hc i
  let y : Fixed K.toSubgroup (A i) := fixedVectorsMap (hom projection) K.toSubgroup unit
  have hranges : (⨆ f : B i ⟶ A i, LinearMap.range (moduleMap f)) = ⊤ := by
    rw [← hgen (A i)]
    refine le_antisymm (iSup_le fun f =>
      le_iSup (fun p : Σ j, B j ⟶ A i => LinearMap.range (moduleMap p.2)) ⟨i, f⟩) (iSup_le ?_)
    rintro ⟨j, f⟩
    by_cases h : j = i
    · subst j
      exact le_iSup (fun f : B i ⟶ A i => LinearMap.range (moduleMap f)) f
    · rw [hP.2 j i h _ _ (hB j) (hA i) f]
      have : moduleMap (0 : B j ⟶ A i) = 0 := by ext; rfl
      rw [this, LinearMap.range_zero]
      exact bot_le
  have hy : (A i).representation.asModuleEquiv.symm y.val ∈
      ⨆ f : B i ⟶ A i, LinearMap.range (moduleMap f) := hranges ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Submodule.exists_finset_of_mem_iSup _ hy
  obtain ⟨v, hv⟩ := exists_fixed_sum K hK (fun f : B i ⟶ A i => f) t y ht
  let s : ↥t × Fin n → Fixed K.toSubgroup (B i) :=
    fun j => centerFixedMap K.toSubgroup (e j.2) (v j.1.val)
  let W := Submodule.span Z (Set.range s)
  have htop : W = ⊤ := by
    apply top_unique
    intro x _
    let f : D ⟶ B i := ofHom (Jacquet.smallFixedVectorLift K (B i).representation x)
    let g : A i ⟶ B i := incl i ≫ f
    have hfactor : projection ≫ g = f := by
      apply Cofan.IsColimit.hom_ext hc
      intro j
      change incl j ≫ projection ≫ g = incl j ≫ f
      rw [← Category.assoc]
      by_cases h : j = i
      · subst j
        rw [inj_cofanProjection_self, Category.id_comp]
      · rw [inj_cofanProjection_ne hc h, zero_comp, hP.2 j i h _ _ (hA j) (hB i) (incl j ≫ f)]
    have hx : centerFixedMap K.toSubgroup g y = x := by
      apply Subtype.ext
      change hom (projection ≫ g) unit.val = x.val
      rw [hfactor]
      exact Jacquet.smallFixedVectorLift_unit K _ x
    have hsum : x = ∑ f ∈ t, centerFixedMap K.toSubgroup (f ≫ g) (v f) := by
      rw [← hx, ← hv, map_sum]
      rfl
    rw [hsum]
    apply Submodule.sum_mem
    intro f hf
    obtain ⟨z, hz⟩ := he (f ≫ g)
    have happly : centerFixedMap K.toSubgroup (f ≫ g) (v f) =
        ∑ j, z j • s (⟨f, hf⟩, j) := by
      apply Subtype.ext
      let eval : (B i ⟶ B i) →+ B i :=
        { toFun := fun a => hom a (v f).val
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change eval (f ≫ g) = (fixedVectors (B i).representation K.toSubgroup).subtype _
      rw [hz, map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [happly]
    exact Submodule.sum_mem _ fun j _ =>
      W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f := s) (⟨f, hf⟩, j)))
  exact Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (Set.finite_range s))

/-- With a generator in each block, finite generation of its endomorphisms over the
categorical center implies center admissibility of all finite-type smooth representations. -/
theorem isCenterAdmissible_of_finiteType_of_block_generators
    [IsTopologicalGroup G] {I : Type uI}
    {P : I → ObjectProperty (SmoothRep.{0, uG, max uG uV} ℂ G)}
    (hP : Renard.IsCategoryDecomposition P)
    (B : I → SmoothRep.{0, uG, max uG uV} ℂ G) (hB : ∀ i, P i (B i))
    (hgen : ∀ i {X Y : SmoothRep.{0, uG, max uG uV} ℂ G}, P i X → P i Y →
      ∀ f g : X ⟶ Y, f ≠ g → ∃ h : B i ⟶ X, h ≫ f ≠ h ≫ g)
    (hEnd : ∀ i, ∃ (n : ℕ) (e : Fin n → (B i ⟶ B i)),
      ∀ f : B i ⟶ B i, ∃ z : Fin n → CatCenter (SmoothRep.{0, uG, max uG uV} ℂ G),
        f = ∑ j, e j ≫ (z j).app (B i))
    (A : SmoothRep.{0, uG, max uG uV} ℂ G)
    (hA : Module.Finite Alg A.representation.asModule) : A.IsCenterAdmissible := by
  classical
  intro K hK
  let index := Σ i, B i ⟶ A
  let source : index → SmoothRep.{0, uG, max uG uV} ℂ G := fun f => B f.1
  let f (j : index) : source j ⟶ A := j.2
  have hranges := generatorRanges_eq_top hP B hgen
  obtain ⟨t, ht⟩ := ((Submodule.fg_iff_compact _).mp hA.fg_top).exists_finset_of_le_iSup
    (fun j : index => LinearMap.range (moduleMap (f j))) (hranges A).symm.le
  have hfin (i : I) : Module.Finite (CatCenter (SmoothRep.{0, uG, max uG uV} ℂ G))
      (Fixed K.toSubgroup (B i)) := by
    obtain ⟨_, e, he⟩ := hEnd i
    exact finite_fixed_of_finite_end K hK hP B hB hranges i e he
  let W := ⨆ j ∈ t, LinearMap.range (centerFixedMap K.toSubgroup (f j))
  have hW : W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v, rfl⟩ := exists_fixed_sum K hK f t x (ht Submodule.mem_top)
    exact Submodule.sum_mem _ fun j hj =>
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl) :
        LinearMap.range (centerFixedMap K.toSubgroup (f j)) ≤ W) ⟨v j, rfl⟩
  have hfg : W.FG := Submodule.fg_biSup t _ fun j _ => by
    let := hfin j.1
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  let : Module.Finite (CatCenter (SmoothRep.{0, uG, max uG uV} ℂ G)) (Fixed K.toSubgroup A) :=
    Module.Finite.of_fg_top (hW ▸ hfg)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := CatCenter (SmoothRep.{0, uG, max uG uV} ℂ G))
    (M := Fixed K.toSubgroup A)
  refine ⟨n, fun i => (s i).val, fun i g hg => (s i).property ⟨g, hg⟩, ?_⟩
  intro x hx
  let y : Fixed K.toSubgroup A := ⟨x, fun g => hx g g.property⟩
  have hy : y ∈ Submodule.span _ (Set.range s) := hs ▸ Submodule.mem_top
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  refine ⟨z, ?_⟩
  have he := congrArg (fixedVectors A.representation K.toSubgroup).subtype hz.symm
  rw [map_sum] at he
  exact he

end Langlands.SmoothRep
