import Langlands.Correspondence.Laumon.TameExtendOverOrigin

/-!
# Composite covers

For a finite étale morphism `q : Y ⟶ X` and a finite étale cover `Z` of `Y`, the composite
`Z → Y → X` is a finite étale cover of `X` (`pushforwardCover q Z`). Composite covers produce
covers of `𝔾_m` over a field `K` from covers of `𝔾_m` over a finite extension `K'` taken after
an `N`-th power map, the situation of the proof of Katz (1986), Main Theorem (1.4.1),
pp. 77–78; there such covers are instead descended along the action of the group
`μ_N(K') ⋊ Gal(K'/K)`.

The module relates the monodromy of the composite cover to that of `Z`: the image of
`π₁(Y, z)` in `π₁(X, z ≫ q)` acts on the points of the fibre of the composite cover lying in the
fibre of `Z` at `z` as `π₁(Y, z)` acts on that fibre (`pullbackPathHom_smul_pushforwardPoint`).
Consequently an element of `π₁(X)` acting trivially on the fibre of the cover `Y → X` has a
`p`-power power acting trivially on the fibre of the composite cover when `Z` has `p`-group
monodromy (`exists_pow_mem_fiberKernel_pushforwardCover`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois

namespace Langlands.CategoryTheory.Galois

/-- If every point of a finite set is fixed by some `p`-power power of `g`, a single `p`-power
power of `g` fixes all points. -/
theorem exists_pow_smul_eq_of_forall {G S : Type*} [Group G] [MulAction G S] [Finite S] (g : G)
    (p : ℕ) (h : ∀ s : S, ∃ m : ℕ, g ^ p ^ m • s = s) : ∃ m : ℕ, ∀ s : S, g ^ p ^ m • s = s := by
  classical
  have := Fintype.ofFinite S
  choose m hm using h
  refine ⟨Finset.univ.sup m, fun s => ?_⟩
  have hle : m s ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ s)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, pow_mul]
  exact MulAction.mem_stabilizer_iff.mp
    (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.mpr (hm s)) _)

end Langlands.CategoryTheory.Galois

namespace AlgebraicGeometry.Scheme.FiniteEtale

section Push

variable {X Y : Scheme.{u}} (q : Y ⟶ X) [IsFinite q] [Etale q]

/-- **The composite cover.** For a finite étale morphism `q : Y ⟶ X` and a finite étale cover
`Z` of `Y`, the composite `Z → Y → X`, as a finite étale cover of `X`. -/
def pushforwardCover (Z : Y.FiniteEtale) : X.FiniteEtale :=
  have : Etale Z.obj.hom := Z.obj.prop
  have : IsFinite Z.obj.hom := Z.property
  ofFiniteEtaleHom (Z.obj.hom ≫ q)

/-- The structure morphism of the composite cover. -/
theorem pushforwardCover_hom (Z : Y.FiniteEtale) :
    (pushforwardCover q Z).obj.hom = Z.obj.hom ≫ q :=
  rfl

/-- The morphism from the composite cover `Z → Y → X` to the cover `Y → X`. -/
def pushforwardCoverProj (Z : Y.FiniteEtale) : pushforwardCover q Z ⟶ ofFiniteEtaleHom q :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk Z.obj.hom rfl)

/-- The section `Z ⟶ q^* (Z → Y → X)` over `Y`: the graph of the structure morphism of `Z`. -/
def pushforwardUnit (Z : Y.FiniteEtale) : Z ⟶ (pullback q).obj (pushforwardCover q Z) :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk
    (Limits.pullback.lift (𝟙 Z.obj.left) Z.obj.hom (Category.id_comp _))
    (Limits.pullback.lift_snd _ _ _))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A point of the fibre of `Z` at a geometric point `z` of `Y`, as a point of the fibre of the
composite cover at `z ≫ q`. -/
def pushforwardPoint (z : Spec (.of Ω) ⟶ Y) (Z : Y.FiniteEtale) (t : (fiber z).obj Z) :
    (fiber (z ≫ q)).obj (pushforwardCover q Z) :=
  fiberMk (z ≫ q) (pushforwardCover q Z) t.left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (fiber_left_comp z t)))

@[simp]
theorem pushforwardPoint_left (z : Spec (.of Ω) ⟶ Y) (Z : Y.FiniteEtale) (t : (fiber z).obj Z) :
    (pushforwardPoint q z Z t).left = t.left :=
  rfl

/-- **The action on the composite cover.** The image in `π₁(X, z ≫ q)` of an automorphism `h` of
the fibre functor at a geometric point `z` of `Y` acts on the points of the fibre of the
composite cover `Z → Y → X` coming from the fibre of `Z` at `z` as `h` acts on the latter. -/
theorem pullbackPathHom_smul_pushforwardPoint (z : Spec (.of Ω) ⟶ Y) (h : Aut (fiber z))
    (Z : Y.FiniteEtale) (t : (fiber z).obj Z) :
    (pullbackPathHom q z h • pushforwardPoint q z Z t).left = (h • t).left := by
  have h1 : (pullbackFiberIso q z).inv.app (pushforwardCover q Z) (pushforwardPoint q z Z t) =
      (fiber z).map (pushforwardUnit q Z) t := by
    refine fiber_ext _ ?_
    rw [pullbackFiberIso_inv_app_left, fiber_map_left]
    apply Limits.pullback.hom_ext
    · refine (Limits.pullback.lift_fst _ _ _).trans ?_
      exact ((Category.assoc _ _ _).trans
        ((congrArg (t.left ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
          (Category.comp_id _))).symm
    · refine (Limits.pullback.lift_snd _ _ _).trans ?_
      exact ((Category.assoc _ _ _).trans
        ((congrArg (t.left ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
          (fiber_left_comp z t))).symm
  rw [pullbackPathHom_smul_left]
  refine (congrArg (fun w : (fiber z).obj ((pullback q).obj (pushforwardCover q Z)) =>
    (h • w).left ≫ Limits.pullback.fst (pushforwardCover q Z).obj.hom q) h1).trans ?_
  rw [mulAction_naturality, fiber_map_left]
  exact (Category.assoc _ _ _).trans
    ((congrArg ((h • t).left ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans (Category.comp_id _))

/-- If the image in `π₁(X, z ≫ q)` of an automorphism `h` of the fibre functor at `z` acts
trivially on the fibre of the composite cover `Z → Y → X`, then `h` acts trivially on the fibre
of `Z`. -/
theorem mem_fiberKernel_of_pullbackPathHom_mem_fiberKernel_pushforwardCover
    (z : Spec (.of Ω) ⟶ Y) (h : Aut (fiber z)) (Z : Y.FiniteEtale)
    (hh : pullbackPathHom q z h ∈ fiberKernel (fiber (z ≫ q)) (pushforwardCover q Z)) :
    h ∈ fiberKernel (fiber z) Z := by
  rw [mem_fiberKernel_iff] at hh ⊢
  intro t
  refine fiber_ext _ ?_
  rw [← pullbackPathHom_smul_pushforwardPoint q z h Z t, hh]
  rfl

end Push

section Identity

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s s' : Spec (.of Ω) ⟶ Y}

/-- Automorphisms related along the identity act in the same way on points with the same
underlying morphism. -/
theorem ActRel.smul_left_eq {b : Aut (fiber s)} {b' : Aut (fiber s')}
    (h : ActRel (RingHom.id Ω) b b') (P : Y.FiniteEtale) (z : (fiber s).obj P)
    (z' : (fiber s').obj P) (hz : z'.left = z.left) : (b' • z').left = (b • z).left := by
  have h1 := h P z z' (by rw [specMap_ofHom_id, Category.id_comp]; exact hz)
  rwa [specMap_ofHom_id, Category.id_comp] at h1

end Identity

section PGroup

variable {X Y : Scheme.{u}} (q : Y ⟶ X) [IsFinite q] [Etale q] [ConnectedSpace X]
  [ConnectedSpace Y] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **`p`-power monodromy of a composite cover above its first step.** Let `q : Y ⟶ X` be a
finite étale morphism of connected schemes and `Z` a finite étale cover of `Y` with `p`-group
monodromy at every geometric point of `Y` with values in `Ω`. For a geometric point `s` of `X`
with values in `Ω`, every automorphism of the fibre functor at `s` acting trivially on the fibre
of the cover `Y → X` has a `p`-power power acting trivially on the fibre of the composite cover
`Z → Y → X`. -/
theorem exists_pow_mem_fiberKernel_pushforwardCover (p : ℕ) (Z : Y.FiniteEtale)
    (hZ : ∀ z : Spec (.of Ω) ⟶ Y, Langlands.Henniart.Laumon.HasPGroupMonodromy p z Z)
    (s : Spec (.of Ω) ⟶ X) (g : Aut (fiber s))
    (hg : g ∈ fiberKernel (fiber s) (ofFiniteEtaleHom q)) :
    ∃ m : ℕ, g ^ p ^ m ∈ fiberKernel (fiber s) (pushforwardCover q Z) := by
  have key : ∀ w : (fiber s).obj (pushforwardCover q Z), ∃ m : ℕ, g ^ p ^ m • w = w := by
    intro w
    have hzs : (w.left ≫ Z.obj.hom) ≫ q = s :=
      (Category.assoc _ _ _).trans (fiber_left_comp s w)
    obtain ⟨g', hg'⟩ := ActRel.exists_of_eq hzs.symm g
    have htaut : g' • tautologicalPoint q (w.left ≫ Z.obj.hom) =
        tautologicalPoint q (w.left ≫ Z.obj.hom) := by
      have h1 := hg'.smul_left_eq (ofFiniteEtaleHom q)
        ((fiber s).map (pushforwardCoverProj q Z) w) (tautologicalPoint q (w.left ≫ Z.obj.hom))
        rfl
      rw [(mem_fiberKernel_iff _).mp hg] at h1
      exact fiber_ext _ h1
    obtain ⟨h, rfl⟩ := stabilizer_tautologicalPoint_le_range q (w.left ≫ Z.obj.hom)
      (MulAction.mem_stabilizer_iff.mpr htaut)
    obtain ⟨m, hm⟩ := (hasPGroupMonodromy_iff (w.left ≫ Z.obj.hom) p Z).mp (hZ _) h
    refine ⟨m, fiber_ext _ ?_⟩
    have h2 := (hg'.pow (p ^ m)).smul_left_eq (pushforwardCover q Z) w
      (pushforwardPoint q (w.left ≫ Z.obj.hom) Z (fiberMk (w.left ≫ Z.obj.hom) Z w.left rfl))
      rfl
    rw [← map_pow, pullbackPathHom_smul_pushforwardPoint,
      (mem_fiberKernel_iff _).mp hm] at h2
    exact h2.symm
  obtain ⟨m, hm⟩ := exists_pow_smul_eq_of_forall g p key
  exact ⟨m, (mem_fiberKernel_iff _).mpr hm⟩

end PGroup

end AlgebraicGeometry.Scheme.FiniteEtale
