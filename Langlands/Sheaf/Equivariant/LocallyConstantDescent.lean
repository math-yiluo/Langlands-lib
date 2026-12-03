import Langlands.Sheaf.Equivariant.LocallyConstant
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Descent of locally constant coefficient functions -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Sheaf.Equivariant.LocallyConstantDescent

variable {X Y : TopCat.{0}} {R : Type} [CommRing R]
  {M : Type} [AddCommGroup M] [Module R M]
  {L : Type} (p : X ⟶ Y) (r : L → X → X → Prop) (a : L → M →ₗ[R] M)

/-- Locally constant functions on a preimage, with prescribed transformations along
the given labelled pairs in its fibers. -/
def sections (V : Set Y) : Submodule R (p ⁻¹' V → M) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (k : L) (x y : p ⁻¹' V), r k x.val y.val → f y = a k (f x)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun k _ _ _ => (map_zero (a k)).symm⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun k x y h => by
    change _ + _ = a k (_ + _)
    rw [map_add, hf.2 k x y h, hg.2 k x y h]⟩
  smul_mem' c f hf := ⟨hf.1.comp (c • ·), fun k x y h => by
    change c • _ = a k (c • _)
    rw [map_smul, hf.2 k x y h]⟩

/-- Restriction is the underlying restriction of coefficient functions. -/
def restrict {V W : Set Y} (h : V ⊆ W) : sections p r a W →ₗ[R] sections p r a V where
  toFun f := ⟨f.val ∘ Set.inclusion (Set.preimage_mono h),
    f.property.1.comp_continuous (continuous_inclusion _),
    fun _ _ _ hr => f.property.2 _ _ _ hr⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The presheaf of locally constant sections with the given descent equations. -/
def presheaf : TopCat.Presheaf (ModuleCat.{0} R) Y where
  obj V := ModuleCat.of R (sections p r a (V.unop : Set Y))
  map f := ModuleCat.ofHom (restrict p r a f.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- These equations glue because each pair of points lies in the same fiber. -/
theorem isSheaf (hr : ∀ (k : L) (x y : X), r k x y → p x = p y) :
    (presheaf p r a).IsSheaf := by
  classical
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hcover (x : p ⁻¹' ((iSup U : Opens Y) : Set Y)) : ∃ i, p x.val ∈ U i :=
    Opens.mem_iSup.mp x.property
  choose idx hidx using hcover
  have hcompat (i j : ι) (x : X) (hi : p x ∈ U i) (hj : p x ∈ U j) :
      (sf i).val ⟨x, hi⟩ = (sf j).val ⟨x, hj⟩ :=
    congrArg (fun t : sections p r a (↑(U i ⊓ U j) : Set Y) => t.val ⟨x, hi, hj⟩)
      (hsf i j)
  let f : p ⁻¹' ((iSup U : Opens Y) : Set Y) → M :=
    fun x => (sf (idx x)).val ⟨x.val, hidx x⟩
  have hf (x : p ⁻¹' ((iSup U : Opens Y) : Set Y)) (i : ι) (hi : p x.val ∈ U i) :
      f x = (sf i).val ⟨x.val, hi⟩ := hcompat _ _ _ _ _
  have hmem : f ∈ sections p r a (↑(iSup U : Opens Y) : Set Y) := by
    refine ⟨?_, ?_⟩
    · apply (IsLocallyConstant.iff_exists_open f).2
      intro x
      let i := idx x
      have hx : p x.val ∈ U i := hidx x
      let incl : (p ⁻¹' (↑(U i) : Set Y)) → p ⁻¹' ((iSup U : Opens Y) : Set Y) :=
        Set.inclusion (Set.preimage_mono (le_iSup U i))
      have hoi : IsOpenMap incl :=
        ((U i).isOpen.preimage p.hom.continuous).isOpenMap_subtype_val.subtype_mk _
      obtain ⟨T, hT, hxT, hconst⟩ := (sf i).property.1.exists_open ⟨x.val, hx⟩
      refine ⟨incl '' T, hoi _ hT, ⟨⟨x.val, hx⟩, hxT, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hf (incl z) i z.property).trans ((hconst z hz).trans (hf x i hx).symm)
    · intro k x y h
      have hy : p y.val ∈ U (idx x) := hr k x.val y.val h ▸ hidx x
      rw [hf y (idx x) hy, hf x (idx x) (hidx x)]
      exact (sf (idx x)).property.2 k ⟨x.val, hidx x⟩ ⟨y.val, hy⟩ h
  refine ⟨⟨f, hmem⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hf ⟨x.val, (le_iSup U i) x.property⟩ i x.property
  · intro s hs
    apply Subtype.ext
    funext x
    exact congrArg (fun t : sections p r a (↑(U (idx x)) : Set Y) =>
      t.val ⟨x.val, hidx x⟩) (hs (idx x))

/-- The same presheaf, with the verified sheaf condition. -/
def sheaf (hr : ∀ (k : L) (x y : X), r k x y → p x = p y) :
    TopCat.Sheaf (ModuleCat.{0} R) Y :=
  ⟨presheaf p r a, isSheaf p r a hr⟩

section Orbit

variable {G : Type} [Group G] [MulAction G X] (ρ : Representation R G M)

/-- Sections on a quotient with monodromy `ρ`, written as equivariant functions
on the covering space. -/
abbrev orbitSections (V : Set Y) : Submodule R (p ⁻¹' V → M) :=
  sections p (fun (g : G) x y => y = g • x) ρ V

/-- The coefficient sheaf defined by the actual orbit action. -/
def orbitSheaf (hp : ∀ (g : G) (x : X), p (g • x) = p x) :
    TopCat.Sheaf (ModuleCat.{0} R) Y :=
  sheaf p (fun (g : G) x y => y = g • x) ρ
    (fun g x _ h => (hp g x).symm.trans (congrArg p h.symm))

end Orbit

end Langlands.Sheaf.Equivariant.LocallyConstantDescent
