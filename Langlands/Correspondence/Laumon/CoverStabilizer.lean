import Langlands.Correspondence.Laumon.SpecialCoverMonodromy
import Langlands.CategoryTheory.Galois.FiberKernels
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ConstantCover

/-!
# The fundamental group of a connected finite étale cover

Let `f : Y ⟶ X` be a finite étale morphism of connected schemes and `y` a geometric point of
`Y`. In the theory of the étale fundamental group the homomorphism `π₁(Y, y) → π₁(X, f(y))`
identifies `π₁(Y, y)` with the open subgroup of `π₁(X, f(y))` fixing the point `y` of the fibre of
the cover `Y` of `X`. This module proves the inclusion needed to lift elements, which serves to
compare the monodromy of a cover of `X` with that of its inverse image to `Y`, as for the
coverings tested after inverse image under `𝔾_m,K' → 𝔾_m,K` in Katz (1986), p. 77: every element of
`π₁(X, y ≫ f)` fixing that point is in the image of `π₁(Y, y)`
(`stabilizer_tautologicalPoint_le_range`), for weil-conjectures's `pullbackPathHom`.

The module also records two facts about a fibre functor `F` on a Galois category: an
automorphism that agrees on every fibre with an element of the image of a compact group lies in
that image (`mem_range_of_forall_exists_mem_fiberKernel`), and the preimage of a subgroup of a
finite quotient of `Aut F` with open kernel is the stabilizer of a point of a fibre
(`exists_stabilizer_eq_comap`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois

namespace Langlands.CategoryTheory.Galois

section Range

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

omit [PreGaloisCategory C] [FiberFunctor F] in
/-- An automorphism of `F` acting trivially on every fibre is the identity. -/
theorem eq_one_of_forall_mem_fiberKernel {σ : Aut F} (h : ∀ X : C, σ ∈ fiberKernel F X) :
    σ = 1 := by
  apply Aut.ext
  apply Iso.ext
  ext X x
  have hx := (mem_fiberKernel_iff F).mp (h X) x
  rw [mulAction_def] at hx
  exact hx

/-- Let `φ : G → Aut F` be a continuous homomorphism from a compact group. If an automorphism `g`
of `F` agrees on every fibre with some `φ a`, then `g` lies in the range of `φ`. -/
theorem mem_range_of_forall_exists_mem_fiberKernel {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (φ : G →* Aut F) (hφ : Continuous φ) (g : Aut F)
    (h : ∀ X : C, ∃ a : G, (φ a)⁻¹ * g ∈ fiberKernel F X) : g ∈ φ.range := by
  classical
  let S : C → Set G := fun X => (fun a => (φ a)⁻¹ * g) ⁻¹' (fiberKernel F X : Set (Aut F))
  have hS : ∀ X, IsClosed (S X) := fun X =>
    (isClosed_fiberKernel F X).preimage (hφ.inv.mul continuous_const)
  by_contra hg
  have hst : Disjoint (Set.univ : Set G) (⋂ X, S X) := by
    refine Set.disjoint_left.mpr fun a _ ha => hg ⟨a, ?_⟩
    have h1 : (φ a)⁻¹ * g = 1 :=
      eq_one_of_forall_mem_fiberKernel F fun X => Set.mem_iInter.mp ha X
    exact inv_mul_eq_one.mp h1
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed S hS hst
  obtain ⟨a, ha⟩ := h (listCoprod u.toList)
  refine Set.disjoint_left.mp hu (Set.mem_univ a) (Set.mem_iInter₂.mpr fun X hX => ?_)
  exact (mem_fiberKernel_listCoprod_iff F u.toList _).mp ha X (Finset.mem_toList.mpr hX)

end Range

section Stabilizer

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

open scoped FintypeCatDiscrete in
/-- **Stabilizers pulled back from a finite quotient.** Let `q : Aut F →* Q` be a homomorphism to
a finite group whose kernel is open, and `H` a subgroup of `Q`. There are an object `X` and a
point of its fibre whose stabilizer is `q⁻¹(H)`: the finite set `Q ⧸ H`, on which `Aut F` acts
through `q` by left multiplication, is realized as a fibre by Mathlib's equivalence between `C`
and finite continuous `Aut F`-sets (`PreGaloisCategory.functorToContAction`). -/
theorem exists_stabilizer_eq_comap {Q : Type w} [Group Q] [Finite Q] (q : Aut F →* Q)
    (hq : IsOpen (q.ker : Set (Aut F))) (H : Subgroup Q) :
    ∃ (X : C) (x : F.obj X), MulAction.stabilizer (Aut F) x = H.comap q := by
  classical
  let : Fintype (Q ⧸ H) := Fintype.ofFinite _
  let : MulAction (Aut F) (Q ⧸ H) := MulAction.compHom _ q
  let U : OpenSubgroup (Aut F) := ⟨q.ker, hq⟩
  have hX : (Action.FintypeCat.ofMulAction (Aut F) (FintypeCat.of (Q ⧸ H))).IsContinuous := by
    refine Action.trivialOnSet_le_isContinuous U _ fun g hg => ?_
    have hg1 : q g = 1 := hg
    ext y
    let y' : Q ⧸ H := y
    change q g • y' = y'
    rw [hg1, one_smul]
  let A : ContAction FintypeCat (Aut F) := ⟨_, hX⟩
  let X := (functorToContAction F).objPreimage A
  let i := (functorToContAction F).objObjPreimageIso A
  let j := (ObjectProperty.ι _ ⋙ forget₂ (Action FintypeCat (Aut F)) FintypeCat).mapIso i
  let a : F.obj X → Q ⧸ H := fun x => j.hom x
  let b : Q ⧸ H → F.obj X := fun y => j.inv y
  have hji (x : F.obj X) : b (a x) = x := ConcreteCategory.congr_hom j.hom_inv_id x
  have hij (y : Q ⧸ H) : a (b y) = y := ConcreteCategory.congr_hom j.inv_hom_id y
  have hjeq (g : Aut F) (x : F.obj X) : a (g • x) = q g • a x :=
    ConcreteCategory.congr_hom (i.hom.hom.comm g) x
  have ha : Function.Injective a := fun x y hxy => by rw [← hji x, hxy, hji]
  refine ⟨X, b (QuotientGroup.mk 1), ?_⟩
  ext σ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, ← ha.eq_iff, hjeq, hij,
    MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
    one_mul]

end Stabilizer

end Langlands.CategoryTheory.Galois

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Etale f]

/-- A finite étale morphism `f : Y ⟶ X`, as a finite étale cover of `X`. -/
def ofFiniteEtaleHom : X.FiniteEtale :=
  ⟨MorphismProperty.Over.mk ⊤ f inferInstance,
    by change IsFinite f; infer_instance⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)

/-- The tautological point of the fibre of the cover `f : Y ⟶ X` at the image `y ≫ f` of a
geometric point `y` of `Y`: the point `y` itself. -/
def tautologicalPoint : (fiber (y ≫ f)).obj (ofFiniteEtaleHom f) :=
  fiberMk (y ≫ f) (ofFiniteEtaleHom f) y rfl

/-- Let `f : Y ⟶ X` be finite étale with `Y` connected and `y` a geometric point of `Y`. A point
`z` of the fibre at `y ≫ f` of a finite étale cover `Z` of `X` that is fixed by the image of
`π₁(Y, y)` is the image of the tautological point under a morphism of covers from `Y` to `Z`. -/
theorem exists_hom_map_tautologicalPoint_eq [ConnectedSpace Y] (Z : X.FiniteEtale)
    (z : (fiber (y ≫ f)).obj Z) (hz : ∀ σ : Aut (fiber y), pullbackPathHom f y σ • z = z) :
    ∃ φ : ofFiniteEtaleHom f ⟶ Z, (fiber (y ≫ f)).map φ (tautologicalPoint f y) = z := by
  let F := fiber y
  let z' : F.obj ((pullback f).obj Z) := (pullbackFiberIso f y).inv.app Z z
  have hz'z : (pullbackFiberIso f y).hom.app Z z' = z :=
    ConcreteCategory.congr_hom ((pullbackFiberIso f y).inv_hom_id_app Z) z
  have hfix : ∀ σ : Aut F, σ • z' = z' := by
    intro σ
    have h1 := pullbackFiberIso_hom_app_smul f y σ Z z'
    rw [hz'z, hz σ] at h1
    have h2 : (pullbackFiberIso f y).inv.app Z ((pullbackFiberIso f y).hom.app Z (σ • z')) =
        σ • z' :=
      ConcreteCategory.congr_hom ((pullbackFiberIso f y).hom_inv_id_app Z) (σ • z')
    rw [← h2, h1]
  obtain ⟨C, i, c, hc, hconn, hmono⟩ := fiber_in_connected_component F ((pullback f).obj Z) z'
  have hsub : ∀ c' : F.obj C, c' = c := by
    intro c'
    have : MulAction.IsPretransitive (Aut F) (F.obj C) := FiberFunctor.isPretransitive_of_isConnected F C
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut F) c c'
    have hinj : Function.Injective (F.map i) := injective_of_mono (FintypeCat.incl.map (F.map i))
    apply hinj
    rw [← hσ, ← mulAction_naturality, hc, hfix σ]
  let I : Y.FiniteEtale := ofFiniteEtaleHom (𝟙 Y)
  let t : C ⟶ I := ObjectProperty.homMk (MorphismProperty.Over.homMk C.obj.hom
    (by exact Category.comp_id _))
  have hI : ∀ b : F.obj I, b.left = y := fun b => by
    have h := fiber_left_comp y b
    exact (Category.comp_id _).symm.trans h
  have hbij : Function.Bijective (F.map t) :=
    ⟨fun a b _ => (hsub a).trans (hsub b).symm,
      fun b => ⟨c, fiber_ext y ((hI _).trans (hI b).symm)⟩⟩
  have : IsIso (F.map t) := (ConcreteCategory.isIso_iff_bijective (F.map t)).mpr hbij
  have hiso : IsIso t := isIso_of_reflects_iso t F
  let ψ : I ⟶ C := inv t
  let a : Y ⟶ C.obj.left := ψ.hom.left
  let b : C.obj.left ⟶ Limits.pullback Z.obj.hom f := i.hom.left
  have hm : (a ≫ b ≫ Limits.pullback.fst Z.obj.hom f) ≫ Z.obj.hom = f := by
    have h1 : b ≫ Limits.pullback.snd Z.obj.hom f = C.obj.hom := hom_left_comp i
    have h2 : a ≫ C.obj.hom = 𝟙 Y := hom_left_comp ψ
    rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc b,
      h1, ← Category.assoc, h2, Category.id_comp]
  let φ : ofFiniteEtaleHom f ⟶ Z := ObjectProperty.homMk (MorphismProperty.Over.homMk
    (a ≫ b ≫ Limits.pullback.fst Z.obj.hom f) (by exact hm))
  let pt : F.obj I := fiberMk y I y (Category.comp_id y)
  have hcpt : c = F.map ψ pt := (hsub _).symm
  have e1 : z.left = z'.left ≫ Limits.pullback.fst Z.obj.hom f :=
    (congrArg (fun w => w.left) hz'z).symm
  have e2 : z'.left = c.left ≫ i.hom.left := (congrArg (fun w => w.left) hc).symm
  have e3 : c.left = y ≫ ψ.hom.left := congrArg (fun w => w.left) hcpt
  refine ⟨φ, fiber_ext _ ?_⟩
  rw [fiber_map_left, e1, e2, e3]
  exact (Category.assoc y a (b ≫ Limits.pullback.fst Z.obj.hom f)).symm.trans
    (Category.assoc (y ≫ a) b (Limits.pullback.fst Z.obj.hom f)).symm

/-- **The fundamental group of a connected finite étale cover.** Let `f : Y ⟶ X` be a finite
étale morphism of connected schemes and `y` a geometric point of `Y`. Every element of
`π₁(X, y ≫ f)` fixing the tautological point of the fibre of `Y` lies in the image of
`π₁(Y, y)`. -/
theorem stabilizer_tautologicalPoint_le_range [ConnectedSpace X] [ConnectedSpace Y] :
    MulAction.stabilizer (Aut (fiber (y ≫ f))) (tautologicalPoint f y) ≤
      (pullbackPathHom f y).range := by
  intro g hg
  refine mem_range_of_forall_exists_mem_fiberKernel (fiber (y ≫ f)) (pullbackPathHom f y)
    (continuous_pullbackPathHom f y) g fun E => ?_
  let t := MulAction.toPermHom (Aut (fiber (y ≫ f))) ((fiber (y ≫ f)).obj E)
  have hq := isOpen_fiberKernel (fiber (y ≫ f)) E
  rw [show fiberKernel (fiber (y ≫ f)) E = t.rangeRestrict.ker from
    (MonoidHom.ker_rangeRestrict t).symm] at hq
  obtain ⟨Z, z, hZ⟩ := exists_stabilizer_eq_comap (fiber (y ≫ f)) t.rangeRestrict hq
    ((pullbackPathHom f y).range.map t.rangeRestrict)
  have hz : ∀ σ : Aut (fiber y), pullbackPathHom f y σ • z = z := by
    intro σ
    have : pullbackPathHom f y σ ∈ MulAction.stabilizer (Aut (fiber (y ≫ f))) z := by
      rw [hZ]
      exact Subgroup.mem_comap.mpr (Subgroup.mem_map_of_mem _ ⟨σ, rfl⟩)
    exact this
  obtain ⟨φ, hφ⟩ := exists_hom_map_tautologicalPoint_eq f y Z z hz
  have hgz : g ∈ MulAction.stabilizer (Aut (fiber (y ≫ f))) z := by
    rw [MulAction.mem_stabilizer_iff, ← hφ, mulAction_naturality,
      MulAction.mem_stabilizer_iff.mp hg]
  rw [hZ] at hgz
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hgz)
  refine ⟨a, ?_⟩
  have h1 : t.rangeRestrict ((pullbackPathHom f y a)⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, ha, inv_mul_cancel]
  have h2 : t ((pullbackPathHom f y a)⁻¹ * g) = 1 := congrArg Subtype.val h1
  exact h2

end AlgebraicGeometry.Scheme.FiniteEtale
