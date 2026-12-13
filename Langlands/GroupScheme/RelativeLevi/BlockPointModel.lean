import Langlands.GroupScheme.RelativeLevi.BlockCoordinates
import Langlands.GroupScheme.RelativeLevi.BlockPresentation
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.CorepresentedClosedSubgroup

/-! # A general linear block presentation from coordinates on points -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open BlockCoordinates Langlands.GroupScheme.GeneralLinear

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {R : CommRingCat.{u}}
  {G P U : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}

/-- A natural faithful system of matrix and scalar coordinates on all tests.
The units for which both directions respect the block labels lift to points. -/
structure BlockPointModel (d : J → Fin n → ℕ) (G : GroupScheme (Spec R)) where
  coord (V : Over (Spec R)) : (V ⟶ G.X) →* Data J n Γ(V.left, ⊤)
  restrict {V V' : Over (Spec R)} (a : V' ⟶ V) (x : V ⟶ G.X) :
    coord V' (a ≫ x) = ((fun b => ((coord V x).1 b).map a.left.appTop),
      a.left.appTop ∘ (coord V x).2)
  faithful (V : Over (Spec R)) : Function.Injective (coord V)
  supported (V : Over (Spec R)) (x : V ⟶ G.X) : Supported d (coord V x)
  lift (V : Over (Spec R)) (x : (Data J n Γ(V.left, ⊤))ˣ) :
    Supported d x.val → Supported d x.inv → ∃ y, coord V y = x.val

namespace BlockPointModel

variable {d : J → Fin n → ℕ} (C : BlockPointModel d G)

private def pointHom (V : Over (Spec R)) : (V ⟶ G.X) →* (V ⟶ (groupScheme (Index J n) R).X) :=
  (pointsEquiv (Index J n) R V).symm.toMonoidHom.comp (combine.comp (C.coord V)).toHomUnits

private theorem pointHom_val (V : Over (Spec R)) (x : V ⟶ G.X) :
    (pointsEquiv (Index J n) R V (C.pointHom V x)).val = combine (C.coord V x) := by
  rw [pointHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

private theorem pointHom_natural {V V' : Over (Spec R)} (a : V' ⟶ V) (x : V ⟶ G.X) :
    C.pointHom V' (a ≫ x) = a ≫ C.pointHom V x := by
  apply (pointsEquiv _ _ _).injective
  apply Units.ext
  rw [pointHom_val, pointsEquiv_naturality, C.restrict]
  change _ = (pointsEquiv (Index J n) R V (C.pointHom V x)).val.map a.left.appTop.hom
  rw [pointHom_val, combine_map]

/-- The combined general linear representation. -/
def hom : G ⟶ groupScheme (Index J n) R := homOfPoints C.pointHom C.pointHom_natural

theorem hom_val (V : Over (Spec R)) (x : V ⟶ G.X) :
    (pointsEquiv (Index J n) R V (x ≫ C.hom.hom.hom)).val = combine (C.coord V x) := by
  rw [hom, comp_homOfPoints, pointHom_val]

theorem mono : Mono C.hom.hom.hom := by
  constructor
  intro V x y h
  apply C.faithful V
  apply combine_injective
  rw [← C.hom_val, ← C.hom_val, h]

theorem range_hom : SubgroupFunctor.range C.hom = blockLevi (Index J n) R (weight d) := by
  apply SubgroupFunctor.ext
  intro V
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_range, mem_blockLevi]
  constructor
  · rintro ⟨y, rfl⟩
    rw [hom_val, weight_combine]
    exact C.supported V y
  · intro hx
    obtain ⟨z,hz,hz',he⟩ := exists_of_mem_levi d (pointsEquiv _ _ _ x) hx
    obtain ⟨y,hy⟩ := C.lift V z hz hz'
    refine ⟨y, (pointsEquiv _ _ _).injective (Units.ext ?_)⟩
    rw [hom_val, hy, he]

theorem closed : IsClosedSubgroup C.hom := by
  have h : (blockLevi _ _ (weight d)).IsRepresentedBy C.hom := ⟨C.mono, C.range_hom⟩
  exact h.isClosedSubgroup (isRepresentedBy_blockLevi _ _ _) (isClosedSubgroup_blockLeviHom _ _ _)

/-- Membership in the torus is tested on off-diagonal entries. -/
def Diagonal (t : T.toGrp ⟶ G) : Prop := ∀ (V : Over (Spec R)) (x : V ⟶ G.X),
  x ∈ (SubgroupFunctor.range t).carrier V ↔ ∀ a i j, i ≠ j → (C.coord V x).1 a i j = 0

/-- Membership in the Borel is tested below the diagonal. -/
def Triangular (p : P ⟶ G) : Prop := ∀ (V : Over (Spec R)) (x : V ⟶ G.X),
  x ∈ (SubgroupFunctor.range p).carrier V ↔ ∀ a i j, j < i → (C.coord V x).1 a i j = 0

variable {t : T.toGrp ⟶ G} {p : P ⟶ G}

theorem range_diagonal (ht : C.Diagonal t) :
    SubgroupFunctor.range (t ≫ C.hom) = blockLevi (Index J n) R (regular J n) := by
  apply SubgroupFunctor.ext
  intro V
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc, mem_blockLevi]
    rw [hom_val, diagonal_condition]
    exact (ht V _).mp ⟨y,rfl⟩
  · intro hx
    have hb : x ∈ (SubgroupFunctor.range C.hom).carrier V := by
      rw [range_hom, mem_blockLevi]
      rw [mem_blockLevi] at hx
      exact fun i j h => hx i j (regular_injective.ne (ne_of_apply_ne _ h))
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hb
    rw [mem_blockLevi] at hx
    rw [hom_val, diagonal_condition] at hx
    obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp ((ht V _).mpr hx)
    rw [SubgroupFunctor.mem_range, Grp.comp_hom_hom]
    exact ⟨z, (Category.assoc z t.hom.hom C.hom.hom.hom).symm⟩

theorem range_triangular (hp : C.Triangular p) :
    SubgroupFunctor.range p = (blockParabolic (Index J n) R (regular J n)).comap C.hom := by
  apply SubgroupFunctor.ext
  intro V
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_comap, mem_blockParabolic]
  rw [hom_val, triangular_condition]
  exact hp V x

/-- The block presentation induced by point coordinates and the diagonal and
upper triangular tests for closed subgroup inclusions. -/
def presentation (ht : IsClosedSubgroup t) (hp : IsClosedSubgroup p)
    (h₁ : C.Diagonal t) (h₂ : C.Triangular p) : BlockPresentation t p where
  I := Index J n
  j := C.hom
  w := weight d
  e := regular J n
  distinct := regular_injective
  closed := C.closed
  torus_closed := ht
  triangular_closed := hp
  blocks := C.range_hom
  diagonal := C.range_diagonal h₁
  triangular := C.range_triangular h₂

/-- The diagonal entries and multiplier detect the radical inside the Borel. -/
def Unitriangular (p : P ⟶ G) (r : U ⟶ P) : Prop := ∀ (V : Over (Spec R)) (y : V ⟶ P.X),
  y ∈ (SubgroupFunctor.range r).carrier V ↔
    (C.coord V (y ≫ p.hom.hom)).2 = 1 ∧ ∀ a i, (C.coord V (y ≫ p.hom.hom)).1 a i i = 1

theorem range_unitriangular {r : U ⟶ P} (hp : C.Triangular p) (hr : C.Unitriangular p r) :
    SubgroupFunctor.range (r ≫ p) = (blockUnipotent (Index J n) R (regular J n)).comap C.hom := by
  apply SubgroupFunctor.ext
  intro V
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_comap, mem_blockUnipotent, hom_val, unipotent_condition, ← hp,
    SubgroupFunctor.mem_range, Grp.comp_hom_hom]
  constructor
  · rintro ⟨y,rfl⟩
    rw [← Category.assoc]
    exact ⟨⟨_,rfl⟩, (hr V _).mp ⟨y,rfl⟩⟩
  · rintro ⟨hy,h⟩
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hy
    obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp ((hr V y).mpr h)
    exact ⟨z, (Category.assoc z r.hom.hom p.hom.hom).symm⟩

theorem radical {k : Type u} [Field k] {G P U : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G} {p : P ⟶ G}
    (C : BlockPointModel d G) (ht : IsClosedSubgroup t) (hp : IsClosedSubgroup p)
    (h₁ : C.Diagonal t) (h₂ : C.Triangular p) (hG : IsConnectedReductive G)
    {r : U ⟶ P} (hr : IsClosedSubgroup r) (h₃ : C.Unitriangular p r) :
    LeviSubgroup.IsGeometricUnipotentRadical r :=
  (C.presentation ht hp h₁ h₂).radical hG r hr (C.range_unitriangular h₂ h₃)

end BlockPointModel
end Langlands.GroupScheme
