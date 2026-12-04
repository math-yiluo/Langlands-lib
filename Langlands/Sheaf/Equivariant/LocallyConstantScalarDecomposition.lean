import Langlands.Sheaf.Equivariant.LocalSectionDescent
import Langlands.Cohomology.CompactScalarExtension
import Mathlib.Topology.LocallyConstant.Basic

/-! # Scalar decomposition of descended locally constant sheaves

For a cover `p : X ⟶ Y` with labelled relations, `sheafK` and `sheafΛ` are the descended sheaves
of equivariant locally constant functions with values in a `K`-module `W` and in a `Λ`-module
`M`. Given coordinates `c : M ≃ₗ[K] (B →₀ W)` compatible with the transformations,
`decomposition` identifies the restriction of scalars of `sheafΛ` with the sheaf of locally
finite `B`-families of sections of `sheafK`, and `singleNat_comp_decomposition` describes it on
single families for coordinates adapted to a basis `b` of `Λ` over `K`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

set_option autoImplicit false

namespace Langlands.Sheaf.Equivariant.LocallyConstantScalarDecomposition

open LocalSectionDescent Langlands.Cohomology.CompactScalarExtension
  Langlands.Cohomology.CompactDirectSum Langlands.Sheaf

/-- The locally constant `M`-valued functions on the open subsets of `X`. -/
def locallyConstant (X : TopCat.{0}) (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] : LocalSubmodules X R M where
  carrier O :=
    { carrier := {f | IsLocallyConstant f}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c _ hf => hf.comp (c • ·) }
  restrict h f hf := hf.comp_continuous (continuous_subtype_val.subtype_mk _)
  isLocal {O} f hf := by
    apply (IsLocallyConstant.iff_exists_open f).2
    intro x
    obtain ⟨O', h, hxO', hf'⟩ := hf x
    let incl : O' → O := fun z => ⟨z.1, h z.2⟩
    have hoi : IsOpenMap incl := O'.isOpen.isOpenMap_subtype_val.subtype_mk _
    obtain ⟨U, hU, hxU, hc⟩ := (show IsLocallyConstant _ from hf').exists_open ⟨x.1, hxO'⟩
    refine ⟨incl '' U, hoi _ hU, ⟨⟨x.1, hxO'⟩, hxU, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hc z hz

theorem mem_locallyConstant {X : TopCat.{0}} {R : Type} [CommRing R] {M : Type}
    [AddCommGroup M] [Module R M] (O : Opens X) (f : O → M) :
    f ∈ (locallyConstant X R M).carrier O ↔ IsLocallyConstant f :=
  Iff.rfl

variable {X Y : TopCat.{0}} (p : X ⟶ Y) {Lb : Type} (r : Lb → X → X → Prop)
  (hr : ∀ (k : Lb) (x y : X), r k x y → p x = p y)
  {K Λ : Type} [Field K] [Field Λ] [Algebra K Λ]
  {W : Type} [AddCommGroup W] [Module K W]
  {M : Type} [AddCommGroup M] [Module Λ M] [Module K M] [IsScalarTower K Λ M]
  (aK : Lb → X → X → W →ₗ[K] W) (aΛ : Lb → X → X → M →ₗ[Λ] M)

/-- The descended sheaf of `K`-modules of locally constant `W`-valued functions. -/
abbrev sheafK : TopCat.Sheaf (ModuleCat.{0} K) Y :=
  LocalSectionDescent.sheaf p (locallyConstant X K W) r aK hr

/-- The descended sheaf of `Λ`-modules of locally constant `M`-valued functions. -/
abbrev sheafΛ : TopCat.Sheaf (ModuleCat.{0} Λ) Y :=
  LocalSectionDescent.sheaf p (locallyConstant X Λ M) r aΛ hr

/-- The sections of `sheafK` over `V`. -/
abbrev SecK (V : Opens Y) : Submodule K ((Opens.map p).obj V → W) :=
  LocalSectionDescent.sections p (locallyConstant X K W) r aK V

/-- The sections of `sheafΛ` over `V`. -/
abbrev SecΛ (V : Opens Y) : Submodule Λ ((Opens.map p).obj V → M) :=
  LocalSectionDescent.sections p (locallyConstant X Λ M) r aΛ V

section Map

variable (j : W →ₗ[K] M) (ha : ∀ (k : Lb) (x y : X) (w : W), aΛ k x y (j w) = j (aK k x y w))

include j ha in
/-- Composition with `j` on sections over `V`, as a map of `K`-modules. -/
def toSections (V : (Opens Y)ᵒᵖ) :
    (sheafK p r hr aK).obj.obj V ⟶
      (ModuleCat.restrictScalars (algebraMap K Λ)).obj ((sheafΛ p r hr aΛ).obj.obj V) :=
  ModuleCat.ofHom (X := SecK p r aK V.unop)
    (Y := (ModuleCat.restrictScalars (algebraMap K Λ)).obj ((sheafΛ p r hr aΛ).obj.obj V))
    { toFun := fun f => (⟨fun x => j ((f : SecK p r aK V.unop).1 x),
        (f : SecK p r aK V.unop).2.1.comp j, fun k x y h => by
          change j ((f : SecK p r aK V.unop).1 y) =
            aΛ k x.1 y.1 (j ((f : SecK p r aK V.unop).1 x))
          rw [(f : SecK p r aK V.unop).2.2 k x y h, ha]⟩ : SecΛ p r aΛ V.unop)
      map_add' := fun f g => Subtype.ext (funext fun x =>
        map_add j ((f : SecK p r aK V.unop).1 x) ((g : SecK p r aK V.unop).1 x))
      map_smul' := fun c f => Subtype.ext (funext fun x => by
        change j (c • (f : SecK p r aK V.unop).1 x) =
          (algebraMap K Λ c) • j ((f : SecK p r aK V.unop).1 x)
        rw [map_smul, algebraMap_smul]) }

include j ha in
/-- The map of sheaves induced by `j : W → M`. -/
def toSheafΛ : sheafK p r hr aK ⟶ (res Y K Λ).obj (sheafΛ p r hr aΛ) :=
  ObjectProperty.homMk
    { app V := toSections p r hr aK aΛ j ha V
      naturality _ _ _ := rfl }

theorem toSheafΛ_app_apply (V : (Opens Y)ᵒᵖ) (f : SecK p r aK V.unop)
    (x : (Opens.map p).obj V.unop) :
    ((show SecΛ p r aΛ V.unop from
      ((toSheafΛ p r hr aK aΛ j ha).hom.app V).hom f).1 x) = j (f.1 x) :=
  rfl

end Map

section Decomposition

variable {B : Type} (c : M ≃ₗ[K] (B →₀ W))
  (hcoord : ∀ (k : Lb) (x y : X) (m : M),
    c (aΛ k x y m) = Finsupp.mapRange.linearMap (aK k x y) (c m))

/-- The value at a point of a section of `sheafK`. -/
abbrev val {V : Opens Y} (t : (sheafK p r hr aK).obj.obj (op V)) :
    (Opens.map p).obj V → W :=
  (t : SecK p r aK V).1

omit [Module Λ M] [Module K M] [IsScalarTower K Λ M] in
/-- At each point only finitely many members of a locally finite family are nonzero. -/
theorem finite_support {V : Opens Y} (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V)
    (x : (Opens.map p).obj V) : (Function.support fun i => val p r hr aK (s.1 i) x).Finite := by
  obtain ⟨V', hV', hxV', S, hS⟩ := s.2 (p x.1) x.2
  refine S.finite_toSet.subset fun i hi => ?_
  by_contra h
  apply hi
  exact congrArg (fun t => val p r hr aK t ⟨x.1, hxV'⟩) (hS i h)

/-- The coordinates at a point of a locally finite family of sections. -/
def familyAt {V : Opens Y} (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V)
    (x : (Opens.map p).obj V) : B →₀ W :=
  Finsupp.ofSupportFinite _ (finite_support p r hr aK s x)

omit [Module Λ M] [Module K M] [IsScalarTower K Λ M] in
theorem familyAt_apply {V : Opens Y} (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V)
    (x : (Opens.map p).obj V) (i : B) :
    familyAt p r hr aK s x i = val p r hr aK (s.1 i) x :=
  rfl

omit [Module Λ M] [Module K M] [IsScalarTower K Λ M] in
theorem isLocallyConstant_familyAt {V : Opens Y}
    (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V) :
    IsLocallyConstant (familyAt p r hr aK s) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨V', hV', hxV', S, hS⟩ := s.2 (p x.1) x.2
  have hopen : IsOpen {x' : (Opens.map p).obj V | p x'.1 ∈ V'} :=
    V'.isOpen.preimage (p.hom.continuous.comp continuous_subtype_val)
  have h₁ : ∀ᶠ x' in 𝓝 x, p x'.1 ∈ V' := hopen.mem_nhds hxV'
  have h₂ : ∀ᶠ x' in 𝓝 x, ∀ i ∈ S, val p r hr aK (s.1 i) x' = val p r hr aK (s.1 i) x :=
    (Filter.eventually_all_finset S).2 fun i _ =>
      ((s.1 i : SecK p r aK V).2.1 : IsLocallyConstant _).eventually_eq x
  filter_upwards [h₁, h₂] with x' hx' hx''
  ext i
  rw [familyAt_apply, familyAt_apply]
  by_cases hi : i ∈ S
  · exact hx'' i hi
  · have e₁ : val p r hr aK (s.1 i) x' = 0 :=
      congrArg (fun t => val p r hr aK t ⟨x'.1, hx'⟩) (hS i hi)
    have e₂ : val p r hr aK (s.1 i) x = 0 :=
      congrArg (fun t => val p r hr aK t ⟨x.1, hxV'⟩) (hS i hi)
    rw [e₁, e₂]

include hcoord in
/-- The section of `sheafΛ` assembled from a locally finite family of sections of `sheafK`. -/
def assemble {V : Opens Y} (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V) :
    SecΛ p r aΛ V :=
  ⟨fun x => c.symm (familyAt p r hr aK s x), (isLocallyConstant_familyAt p r hr aK s).comp _,
    fun k x y h => by
      apply c.injective
      rw [hcoord, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      ext i
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, familyAt_apply,
        familyAt_apply]
      exact (s.1 i : SecK p r aK V).2.2 k x y h⟩

omit [Algebra K Λ] [IsScalarTower K Λ M] in
theorem assemble_apply {V : Opens Y} (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V)
    (x : (Opens.map p).obj V) :
    (assemble p r hr aK aΛ c hcoord s).1 x = c.symm (familyAt p r hr aK s x) :=
  rfl

variable (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
  (horb : ∀ x x' : X, p x = p x' → ∃ k : Lb, r k x x')

include hcoord in
/-- The `i`-th coordinate of a section of `sheafΛ`. -/
def coordinate {V : Opens Y} (g : SecΛ p r aΛ V) (i : B) : SecK p r aK V :=
  ⟨fun x => c (g.1 x) i, g.2.1.comp (fun m => c m i), fun k x y h => by
    change c (g.1 y) i = aK k x.1 y.1 (c (g.1 x) i)
    rw [g.2.2 k x y h, hcoord]
    rfl⟩

omit [Algebra K Λ] [IsScalarTower K Λ M] in
include hopen hsurj horb in
/-- The coordinates of a section of `sheafΛ` form a locally finite family. -/
theorem isLocallyFinite_coordinate {V : Opens Y} (g : SecΛ p r aΛ V) :
    LocallyFiniteSum.IsLocallyFinite B (sheafK p r hr aK)
      (fun i => (coordinate p r aK aΛ c hcoord g i : (sheafK p r hr aK).obj.obj (op V))) := by
  intro y hy
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hx₀V : x₀ ∈ (Opens.map p).obj V := by
    change p x₀ ∈ V
    rw [hx₀]
    exact hy
  obtain ⟨O, hO, hx₀O, hconst⟩ := (g.2.1 : IsLocallyConstant _).exists_open ⟨x₀, hx₀V⟩
  let V' : Opens Y := ⟨p '' (Subtype.val '' O),
    hopen _ (((Opens.map p).obj V).isOpen.isOpenMap_subtype_val _ hO)⟩
  have hV' : V' ≤ V := by
    rintro _ ⟨_, ⟨o, -, rfl⟩, rfl⟩
    exact o.2
  refine ⟨V', hV', ⟨x₀, ⟨⟨x₀, hx₀V⟩, hx₀O, rfl⟩, hx₀⟩, (c (g.1 ⟨x₀, hx₀V⟩)).support,
    fun i hi => ?_⟩
  apply Subtype.ext
  funext x
  obtain ⟨_, ⟨o, ho, rfl⟩, hox⟩ := x.2
  obtain ⟨k, hk⟩ := horb o.1 x.1 hox
  change c (g.1 ⟨x.1, hV' x.2⟩) i = 0
  rw [g.2.2 k o ⟨x.1, hV' x.2⟩ hk, hcoord, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, hconst o ho, Finsupp.notMem_support_iff.mp hi, map_zero]

include hopen hsurj horb in
/-- The identification over `V` of locally finite families of sections of `sheafK` with sections
of `sheafΛ`, given by the coordinates `c`. -/
def sectionsEquiv (V : Opens Y) :
    LocallyFiniteSum.submodule B (sheafK p r hr aK) V ≃ₗ[K]
      (ModuleCat.restrictScalars (algebraMap K Λ)).obj ((sheafΛ p r hr aΛ).obj.obj (op V)) where
  toFun s := (assemble p r hr aK aΛ c hcoord s : SecΛ p r aΛ V)
  invFun g := ⟨fun i => (coordinate p r aK aΛ c hcoord (g : SecΛ p r aΛ V) i :
      (sheafK p r hr aK).obj.obj (op V)),
    isLocallyFinite_coordinate p r hr aK aΛ c hcoord hopen hsurj horb g⟩
  map_add' s t := Subtype.ext (funext fun x => by
    change c.symm (familyAt p r hr aK (s + t) x) =
      c.symm (familyAt p r hr aK s x) + c.symm (familyAt p r hr aK t x)
    rw [← map_add]
    congr 1
    ext i
    rw [Finsupp.add_apply, familyAt_apply, familyAt_apply, familyAt_apply]
    rfl)
  map_smul' k s := Subtype.ext (funext fun x => by
    change c.symm (familyAt p r hr aK (k • s) x) =
      algebraMap K Λ k • c.symm (familyAt p r hr aK s x)
    rw [algebraMap_smul, ← map_smul]
    congr 1
    ext i
    rw [Finsupp.smul_apply, familyAt_apply, familyAt_apply]
    rfl)
  left_inv s := Subtype.ext (funext fun i => Subtype.ext (funext fun x => by
    change c (c.symm (familyAt p r hr aK s x)) i = val p r hr aK (s.1 i) x
    rw [LinearEquiv.apply_symm_apply]
    rfl))
  right_inv g := Subtype.ext (funext fun x => by
    change c.symm (familyAt p r hr aK _ x) = (g : SecΛ p r aΛ V).1 x
    rw [LinearEquiv.symm_apply_eq]
    ext i
    rfl)

include hopen hsurj horb in
/-- The sheaf of locally finite `B`-families of sections of `sheafK` is the restriction of
scalars of `sheafΛ`. -/
def decomposition :
    LocallyFiniteSum.sheaf B (sheafK p r hr aK) ≅ (res Y K Λ).obj (sheafΛ p r hr aΛ) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V => (sectionsEquiv p r hr aK aΛ c hcoord hopen hsurj horb V.unop).toModuleIso)
    (fun _ => rfl))

theorem decomposition_hom_app_apply (V : (Opens Y)ᵒᵖ)
    (s : LocallyFiniteSum.submodule B (sheafK p r hr aK) V.unop) (x : (Opens.map p).obj V.unop) :
    ((show SecΛ p r aΛ V.unop from
      ((decomposition p r hr aK aΛ c hcoord hopen hsurj horb).hom.hom.app V).hom s).1 x) =
      c.symm (familyAt p r hr aK s x) :=
  rfl

variable (j : W →ₗ[K] M) (ha : ∀ (k : Lb) (x y : X) (w : W), aΛ k x y (j w) = j (aK k x y w))
  (b : Module.Basis B K Λ) (hsingle : ∀ (i : B) (w : W), c.symm (Finsupp.single i w) = b i • j w)

omit [IsScalarTower K Λ M] in
include ha hsingle in
/-- The coordinates are equivariant once `j` is. -/
theorem hcoord_of (k : Lb) (x y : X) (m : M) :
    c (aΛ k x y m) = Finsupp.mapRange.linearMap (aK k x y) (c m) := by
  apply c.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨v, rfl⟩ := c.symm.surjective m
  rw [LinearEquiv.apply_symm_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single i w =>
    rw [hsingle, map_smul, ha, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hsingle]

include hsingle in
/-- The family supported at `i` with value `t` corresponds to `b i • j ∘ t`. -/
theorem singleNat_comp_decomposition (i : B) :
    (singleNat i).app (sheafK p r hr aK) ≫
        (decomposition p r hr aK aΛ c hcoord hopen hsurj horb).hom =
      toSheafΛ p r hr aK aΛ j ha ≫ (res Y K Λ).map (smulEnd (sheafΛ p r hr aΛ) (b i)) := by
  classical
  apply ObjectProperty.hom_ext
  ext V t
  apply Subtype.ext
  funext x
  change c.symm (familyAt p r hr aK _ x) = b i • j (val p r hr aK t x)
  rw [← hsingle]
  congr 1
  ext l
  change val p r hr aK
      (Pi.single (M := fun _ : B => (sheafK p r hr aK).obj.obj (op V.unop)) i t l) x =
    Finsupp.single i (val p r hr aK t x) l
  by_cases hl : l = i
  · subst hl
    rw [Finsupp.single_eq_same, Pi.single_eq_same]
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h => absurd h.symm hl,
      Pi.single_eq_of_ne hl]
    rfl

end Decomposition

end Langlands.Sheaf.Equivariant.LocallyConstantScalarDecomposition
