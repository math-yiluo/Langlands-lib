import Langlands.Sheaf.Equivariant.LocallyConstantDescent
import Langlands.Cohomology.CompactScalarExtension
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Extension of scalars for orbit coefficient sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open scoped TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Sheaf.Equivariant.OrbitSheafBaseChange

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module K W]

/-- Extension of scalars of a representation. -/
def baseChangeRep (ρ : Representation K G W) : Representation L G (L ⊗[K] W) where
  toFun g := (ρ g).baseChange L
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_comp _ _

theorem baseChangeRep_tmul (ρ : Representation K G W) (g : G) (z : L) (w : W) :
    baseChangeRep (L := L) ρ g (z ⊗ₜ[K] w) = z ⊗ₜ[K] ρ g w :=
  rfl

variable {B : Type} (b : Module.Basis B K L)

/-- Coordinates of `L ⊗[K] W` along a basis of `L`. -/
def coords : L ⊗[K] W ≃ₗ[K] (B →₀ W) :=
  (b.repr.rTensor W) ≪≫ₗ TensorProduct.finsuppScalarLeft K W B

theorem coords_symm_single (i : B) (w : W) :
    (coords (W := W) b).symm (Finsupp.single i w) = b i ⊗ₜ[K] w := by
  simp [coords, TensorProduct.finsuppScalarLeft_symm_apply_single]

theorem coords_tmul_apply (z : L) (w : W) (i : B) :
    coords b (z ⊗ₜ[K] w) i = b.repr z i • w := by
  simp [coords, TensorProduct.finsuppScalarLeft_apply_tmul_apply]

theorem coords_baseChangeRep (ρ : Representation K G W) (g : G) (v : L ⊗[K] W) :
    coords b (baseChangeRep (L := L) ρ g v) =
      Finsupp.mapRange (ρ g) (map_zero _) (coords b v) := by
  induction v using TensorProduct.inductionOn with
  | tmul z w =>
    ext i
    rw [baseChangeRep_tmul, coords_tmul_apply, Finsupp.mapRange_apply, coords_tmul_apply,
      map_smul]
  | add v₁ v₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add, Finsupp.mapRange_add (map_add (ρ g))]

section Sheaves

open LocallyConstantDescent Langlands.Cohomology.CompactScalarExtension
open Langlands.Sheaf.LocallyFiniteSum Langlands.Cohomology.CompactDirectSum

variable {X Y : TopCat.{0}} [MulAction G X] (p : X ⟶ Y)
  (hp : ∀ (g : G) (x : X), p (g • x) = p x) (ρ : Representation K G W)

/-- The `K`-sheaf of the representation. -/
abbrev FK : TopCat.Sheaf (ModuleCat.{0} K) Y := orbitSheaf p ρ hp

/-- The `L`-sheaf of its extension of scalars. -/
abbrev FL : TopCat.Sheaf (ModuleCat.{0} L) Y := orbitSheaf p (baseChangeRep (L := L) ρ) hp

/-- The `L`-sections over `V`, as a `K`-module. -/
abbrev resSections (V : Set Y) : ModuleCat.{0} K :=
  (ModuleCat.restrictScalars (algebraMap K L)).obj
    (ModuleCat.of L (orbitSections p (baseChangeRep (L := L) ρ) V))

/-- Sections of `F_K` become sections of `F_L` by `w ↦ 1 ⊗ w`. -/
def oneTmulFun (V : Set Y) (f : orbitSections p ρ V) :
    orbitSections p (baseChangeRep (L := L) ρ) V :=
  ⟨fun x => (1 : L) ⊗ₜ[K] f.val x, f.property.1.comp ((1 : L) ⊗ₜ[K] ·), fun g x y h => by
    change (1 : L) ⊗ₜ[K] f.val y = baseChangeRep (L := L) ρ g ((1 : L) ⊗ₜ[K] f.val x)
    rw [f.property.2 g x y h, baseChangeRep_tmul]⟩

/-- `oneTmulFun` as a `K`-linear map. -/
def oneTmul (V : Set Y) : orbitSections p ρ V →ₗ[K] resSections (L := L) p ρ V where
  toFun f := oneTmulFun p ρ V f
  map_add' f f' := Subtype.ext (funext fun x => TensorProduct.tmul_add _ _ _)
  map_smul' k f := by
    change oneTmulFun (L := L) p ρ V (k • f) = algebraMap K L k • oneTmulFun (L := L) p ρ V f
    apply Subtype.ext
    funext x
    change (1 : L) ⊗ₜ[K] (k • f.val x) = algebraMap K L k • ((1 : L) ⊗ₜ[K] f.val x)
    rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- The morphism `F_K ⟶ F_L` given by `w ↦ 1 ⊗ w`. -/
def phi : FK p hp ρ ⟶ (res Y K L).obj (FL (L := L) p hp ρ) :=
  ObjectProperty.homMk
    { app V := let φ := ModuleCat.ofHom (oneTmul (L := L) p ρ (V.unop : Set Y)); φ
      naturality U V i := by
        ext f
        rfl }

end Sheaves

section Families

open LocallyConstantDescent Langlands.Cohomology.CompactScalarExtension
open Langlands.Sheaf.LocallyFiniteSum Langlands.Cohomology.CompactDirectSum

variable {X Y : TopCat.{0}} [MulAction G X] (p : X ⟶ Y)
  (hp : ∀ (g : G) (x : X), p (g • x) = p x) (ρ : Representation K G W)

/-- A member of a family of sections of `F_K`, as an equivariant function. -/
abbrev member {V : Opens Y} (s : submodule B (FK p hp ρ) V) (j : B) :
    orbitSections p ρ (V : Set Y) :=
  s.1 j

theorem member_eq_zero {V V' : Opens Y} (s : submodule B (FK p hp ρ) V) (hV' : V' ≤ V)
    (j : B) (h : LocallyFiniteSum.res (FK p hp ρ) hV' (s.1 j) = 0)
    (x : p ⁻¹' (V : Set Y)) (hx : p x.val ∈ V') : (member p hp ρ s j).val x = 0 :=
  congrArg (fun t : orbitSections p ρ (V' : Set Y) => t.val ⟨x.val, hx⟩) h

theorem finite_support {V : Opens Y} (s : submodule B (FK p hp ρ) V)
    (x : p ⁻¹' (V : Set Y)) : (Function.support fun j => (member p hp ρ s j).val x).Finite := by
  obtain ⟨V', hV', hx', S, hS⟩ := s.2 (p x.val) x.property
  refine S.finite_toSet.subset fun j hj => ?_
  by_contra hjS
  exact hj (member_eq_zero p hp ρ s hV' j (hS j hjS) x hx')

/-- The coefficients at a point of a locally finite family. -/
def pointFamily {V : Opens Y} (s : submodule B (FK p hp ρ) V) (x : p ⁻¹' (V : Set Y)) :
    B →₀ W :=
  Finsupp.ofSupportFinite (fun j => (member p hp ρ s j).val x) (finite_support p hp ρ s x)

theorem pointFamily_apply {V : Opens Y} (s : submodule B (FK p hp ρ) V)
    (x : p ⁻¹' (V : Set Y)) (j : B) : pointFamily p hp ρ s x j = (member p hp ρ s j).val x :=
  rfl

theorem pointFamily_eq_sum {V V' : Opens Y} (s : submodule B (FK p hp ρ) V) (hV' : V' ≤ V)
    (S : Finset B) (hS : ∀ j ∉ S, LocallyFiniteSum.res (FK p hp ρ) hV' (s.1 j) = 0)
    (x : p ⁻¹' (V : Set Y)) (hx : p x.val ∈ V') :
    pointFamily p hp ρ s x = ∑ j ∈ S, Finsupp.single j ((member p hp ρ s j).val x) := by
  ext j
  rw [Finsupp.finsetSum_apply, pointFamily_apply]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single j (fun k _ hk => Finsupp.single_eq_of_ne' hk)
      (fun h => absurd hj h), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero (fun k hk => Finsupp.single_eq_of_ne' (by rintro rfl; exact hj hk)),
      member_eq_zero p hp ρ s hV' j (hS j hj) x hx]

theorem isLocallyConstant_sum {V : Opens Y} (s : submodule B (FK p hp ρ) V) (T : Finset B) :
    IsLocallyConstant (fun y : p ⁻¹' (V : Set Y) =>
      ∑ j ∈ T, Finsupp.single j ((member p hp ρ s j).val y)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const _
  | insert j T hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((member p hp ρ s j).property.1.comp (Finsupp.single j)).add ih

/-- The `L ⊗ W`-valued function of a locally finite family: its value at `x` has
coordinates the values at `x` of the members. -/
def sumSection {V : Opens Y} (s : submodule B (FK p hp ρ) V) :
    orbitSections p (baseChangeRep (L := L) ρ) (V : Set Y) :=
  ⟨fun x => (coords b).symm (pointFamily p hp ρ s x), by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨V', hV', hx', S, hS⟩ := s.2 (p x.val) x.property
    have hg := isLocallyConstant_sum p hp ρ s S
    refine ⟨{y | p y.val ∈ V'} ∩ {y | (∑ j ∈ S, Finsupp.single j ((member p hp ρ s j).val y)) =
      ∑ j ∈ S, Finsupp.single j ((member p hp ρ s j).val x)}, ?_, ⟨hx', rfl⟩, ?_⟩
    · exact (V'.isOpen.preimage (p.hom.continuous.comp continuous_subtype_val)).inter
        (hg.isOpen_fiber _)
    · rintro y ⟨hy, hyg⟩
      rw [pointFamily_eq_sum p hp ρ s hV' S hS y hy, pointFamily_eq_sum p hp ρ s hV' S hS x hx']
      exact congrArg _ hyg,
   fun g x y h => by
    change (coords b).symm (pointFamily p hp ρ s y) =
      baseChangeRep (L := L) ρ g ((coords b).symm (pointFamily p hp ρ s x))
    apply (coords b).injective
    rw [LinearEquiv.apply_symm_apply, coords_baseChangeRep, LinearEquiv.apply_symm_apply]
    ext j
    exact (member p hp ρ s j).property.2 g x y h⟩

/-- The members of the coordinates of a section of `F_L`. -/
def component (V : Set Y) (t : orbitSections p (baseChangeRep (L := L) ρ) V) (j : B) :
    orbitSections p ρ V :=
  ⟨fun x => coords b (t.val x) j, t.property.1.comp (fun v => coords b v j), fun g x y h => by
    change coords b (t.val y) j = ρ g (coords b (t.val x) j)
    rw [t.property.2 g x y h, coords_baseChangeRep, Finsupp.mapRange_apply]⟩

variable {p} in
theorem isLocallyFinite_component (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ x y : X, p x = p y → ∃ g : G, y = g • x) (V : Opens Y)
    (t : orbitSections p (baseChangeRep (L := L) ρ) (V : Set Y)) :
    IsLocallyFinite B (FK p hp ρ)
      (fun j => (component b p ρ (V : Set Y) t j : (FK p hp ρ).obj.obj (op V))) := by
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  have hxV : x ∈ p ⁻¹' (V : Set Y) := hy
  obtain ⟨T, hT, hxT, hconst⟩ := (IsLocallyConstant.iff_exists_open _).1 t.property.1 ⟨x, hxV⟩
  have hT' : IsOpen (Subtype.val '' T : Set X) :=
    (V.isOpen.preimage p.hom.continuous).isOpenMap_subtype_val _ hT
  let V' : Opens Y := ⟨p '' (Subtype.val '' T), hopen _ hT'⟩
  have hV' : V' ≤ V := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
    exact z.property
  refine ⟨V', hV', ⟨x, ⟨⟨x, hxV⟩, hxT, rfl⟩, rfl⟩, (coords b (t.val ⟨x, hxV⟩)).support,
    fun j hj => ?_⟩
  apply Subtype.ext
  funext z
  change coords b (t.val ⟨z.val, hV' z.property⟩) j = 0
  obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := z.property
  obtain ⟨g, hg⟩ := horb w.val z.val hwz
  rw [t.property.2 g w ⟨z.val, hV' z.property⟩ hg, coords_baseChangeRep, Finsupp.mapRange_apply,
    hconst w hw, Finsupp.notMem_support_iff.1 hj, map_zero]

theorem family_ext {V : Opens Y} {s t : submodule B (FK p hp ρ) V}
    (h : ∀ j x, (member p hp ρ s j).val x = (member p hp ρ t j).val x) : s = t :=
  Subtype.ext (funext fun j => Subtype.ext (funext fun x => h j x))

theorem sumSection_add {V : Opens Y} (s t : submodule B (FK p hp ρ) V) :
    sumSection (L := L) b p hp ρ (s + t) = sumSection b p hp ρ s + sumSection b p hp ρ t := by
  apply Subtype.ext
  funext x
  change (coords b).symm (pointFamily p hp ρ (s + t) x) =
    (coords b).symm (pointFamily p hp ρ s x) + (coords b).symm (pointFamily p hp ρ t x)
  rw [← map_add]
  exact congrArg (coords b).symm (Finsupp.ext fun j => rfl)

theorem sumSection_smul {V : Opens Y} (k : K) (s : submodule B (FK p hp ρ) V) :
    sumSection (L := L) b p hp ρ (k • s) = algebraMap K L k • sumSection b p hp ρ s := by
  apply Subtype.ext
  funext x
  change (coords b).symm (pointFamily p hp ρ (k • s) x) =
    algebraMap K L k • (coords b).symm (pointFamily p hp ρ s x)
  rw [algebraMap_smul, ← map_smul]
  exact congrArg (coords b).symm (Finsupp.ext fun j => rfl)

theorem component_add (V : Set Y) (t t' : orbitSections p (baseChangeRep (L := L) ρ) V) (j : B) :
    component b p ρ V (t + t') j = component b p ρ V t j + component b p ρ V t' j := by
  apply Subtype.ext
  funext x
  change coords b (t.val x + t'.val x) j = coords b (t.val x) j + coords b (t'.val x) j
  rw [map_add]
  rfl

theorem component_smul (V : Set Y) (k : K) (t : orbitSections p (baseChangeRep (L := L) ρ) V)
    (j : B) : component b p ρ V (algebraMap K L k • t) j = k • component b p ρ V t j := by
  apply Subtype.ext
  funext x
  change coords b (algebraMap K L k • t.val x) j = k • coords b (t.val x) j
  rw [algebraMap_smul, map_smul]
  rfl

variable {p} in
/-- Over each open set, locally finite families of sections of `F_K` are the sections of
`F_L`: a family goes to the section whose coordinates along `b` are its members. -/
def sectionsEquiv (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ x y : X, p x = p y → ∃ g : G, y = g • x) (V : Opens Y) :
    submodule B (FK p hp ρ) V ≃ₗ[K] resSections (L := L) p ρ (V : Set Y) where
  toFun s := sumSection b p hp ρ s
  invFun t := ⟨fun j => (component b p ρ (V : Set Y) t j : (FK p hp ρ).obj.obj (op V)),
    isLocallyFinite_component b hp ρ hopen hsurj horb V t⟩
  map_add' s t := sumSection_add b p hp ρ s t
  map_smul' k s := sumSection_smul b p hp ρ k s
  left_inv s := by
    apply family_ext
    intro j x
    change coords b ((coords b).symm (pointFamily p hp ρ s x)) j = (member p hp ρ s j).val x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  right_inv t := by
    apply Subtype.ext
    funext x
    change (coords b).symm (pointFamily p hp ρ _ x) =
      (t : orbitSections p (baseChangeRep (L := L) ρ) (V : Set Y)).val x
    rw [LinearEquiv.symm_apply_eq]
    ext j
    rfl

variable {p} in
/-- The sheaf of locally finite `B`-families of sections of `F_K` is `F_L` seen over `K`. -/
def familyIso (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ x y : X, p x = p y → ∃ g : G, y = g • x) :
    LocallyFiniteSum.sheaf B (FK p hp ρ) ≅ (res Y K L).obj (FL (L := L) p hp ρ) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V => let e := (sectionsEquiv b hp ρ hopen hsurj horb V.unop).toModuleIso; e)
    (by
      intro U V i
      ext s
      apply Subtype.ext
      funext x
      exact congrArg (coords b).symm (Finsupp.ext fun j => rfl)))

/-- A section of `F_K` over `V`, as an equivariant function. -/
abbrev asSection {V : Opens Y} (a : (FK p hp ρ).obj.obj (op V)) : orbitSections p ρ (V : Set Y) :=
  a

theorem member_single (i j : B) (V : Opens Y) (a : (FK p hp ρ).obj.obj (op V)) :
    member p hp ρ (singleLinear (FK p hp ρ) i V a) j =
      (Pi.single i a : B → (FK p hp ρ).obj.obj (op V)) j :=
  rfl

theorem pointFamily_single (i : B) (V : Opens Y) (a : (FK p hp ρ).obj.obj (op V))
    (x : p ⁻¹' (V : Set Y)) :
    pointFamily p hp ρ (singleLinear (FK p hp ρ) i V a) x =
      Finsupp.single i ((asSection p hp ρ a).val x) := by
  ext j
  rw [pointFamily_apply, member_single]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Finsupp.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj]
    rfl

variable {p} in
theorem familyIso_single (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (horb : ∀ x y : X, p x = p y → ∃ g : G, y = g • x) (i : B) :
    (singleNat i).app (FK p hp ρ) ≫ (familyIso b hp ρ hopen hsurj horb).hom =
      phi p hp ρ ≫ (res Y K L).map (smulEnd (FL (L := L) p hp ρ) (b i)) := by
  apply ObjectProperty.hom_ext
  ext V a
  apply Subtype.ext
  funext x
  change (coords b).symm (pointFamily p hp ρ (singleLinear (FK p hp ρ) i V.unop a) x) =
    b i • ((1 : L) ⊗ₜ[K] (asSection p hp ρ a).val x)
  rw [pointFamily_single, coords_symm_single, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Families

section Cohomology

open LocallyConstantDescent Langlands.Cohomology.TopologicalDerivedSections

variable {X Y : TopCat.{0}} [MulAction G X] {p : X ⟶ Y}
  (hp : ∀ (g : G) (x : X), p (g • x) = p x) (ρ : Representation K G W)

/-- **Extension of scalars for orbit coefficient sheaves.** Let `p : X → Y` be an open
surjection onto a compact Hausdorff space whose fibers are the orbits of `G`. For a
representation `ρ` of `G` over `K` and a field extension `L` of `K`, the cohomology over `L` of
the coefficient sheaf of `L ⊗[K] ρ` is the extension of scalars of the cohomology over `K` of
the coefficient sheaf of `ρ`. -/
theorem nonempty_orbitSheaf_baseChange [CompactSpace Y] [T2Space Y] (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (horb : ∀ x y : X, p x = p y → ∃ g : G, y = g • x)
    (n : ℕ) :
    Nonempty (L ⊗[K] ((ordinaryCohomology Y K n).obj (orbitSheaf p ρ hp)) ≃ₗ[L]
      ((ordinaryCohomology Y L n).obj (orbitSheaf p (baseChangeRep (L := L) ρ) hp))) :=
  Langlands.Cohomology.CompactScalarExtension.nonempty_baseChange_linearEquiv
    (FK p hp ρ) (FL p hp ρ) (phi p hp ρ) (Module.Free.chooseBasis K L)
    (familyIso _ hp ρ hopen hsurj horb) (familyIso_single _ hp ρ hopen hsurj horb) n

end Cohomology

end Langlands.Sheaf.Equivariant.OrbitSheafBaseChange
