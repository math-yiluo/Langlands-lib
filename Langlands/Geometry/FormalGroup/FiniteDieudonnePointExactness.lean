import Langlands.Geometry.FormalGroup.FiniteDieudonneEssentialImage
import Langlands.Geometry.FormalGroup.DieudonneCovectorLeftExact
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Exactness on affine points in the primitive covector realization -/

noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory WithConv
open scoped CategoryTheory.MonObj

namespace Langlands.FiniteDieudonneModule

open DieudonneCovectors WittCovector GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

section Modules

variable {M N P : FiniteDieudonneModule p k} {B : Type u} [CommRing B] [Algebra k B] [CharP B p]
  {f : M.Hom N} {g : N.Hom P}

theorem precompose_injective (hg : Function.Surjective g.val) :
    Function.Injective (precompose (B := B) g) := by
  intro a b he
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hg x
  exact congrArg (fun z : N.points B => z.val y) he

theorem precompose_exact (he : Function.Exact f.val g.val) (hg : Function.Surjective g.val) :
    Function.Exact (precompose (B := B) g) (precompose (B := B) f) := by
  intro a
  constructor
  · intro ha
    have hl : LinearMap.ker g.val ≤ LinearMap.ker a.val := by
      intro y hy
      obtain ⟨x,rfl⟩ := (he y).mp hy
      exact congrArg (fun z : M.points B => z.val x) ha
    let b := LinearMap.liftOfSurjective hg ⟨a.val,hl⟩
    have hb (x : N.X) : b (g.val x) = a.val x := LinearMap.equivOfSurjective_apply hg hl
    refine ⟨⟨b,?_,?_⟩,Subtype.ext (LinearMap.ext hb)⟩
    · intro z
      obtain ⟨y,rfl⟩ := hg z
      rw [← g.property.1,hb,hb,a.property.1]
    · intro z
      obtain ⟨y,rfl⟩ := hg z
      rw [← g.property.2,hb,hb,a.property.2]
  · rintro ⟨b,rfl⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change b.val (g.val (f.val x)) = 0
    rw [(he _).mpr ⟨x,rfl⟩,map_zero]

end Modules

attribute [local instance] coordinateCharP

local notation "K" => CommRingCat.of k
local notation "D" => finiteModule p k
local notation "test" => CommGroupScheme.affineTest

variable (T U Z : FinitePGroupScheme p k) (B : CommAlgCat.{u} (CommRingCat.of k)) [CharP B p]

/-- Affine test points identified with covector-valued points by reconstruction. -/
def affineEquiv (h : HasAffinePointReconstruction p k T) :
    (test B ⟶ T.G.X) ≃ (D T).points B :=
  (affinePointEquiv T.G B).symm.toEquiv.trans ((WithConv.equiv _).trans
    (Equiv.ofBijective (evalPoint T) (evalPoint_bijective T h)))

theorem affineEquiv_one (h : HasAffinePointReconstruction p k T) :
    affineEquiv T B h 1 = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  let y : ofGroupScheme p k T.G := x
  change (evaluate y ((affinePointEquiv T.G B).symm 1)).toAdd = 0
  rw [map_one,map_one]; rfl

theorem affineEquiv_comp (h : PrimitiveAffinePointReconstructionStatement p k)
    (i : T.G ⟶ U.G) (x : test B ⟶ T.G.X) :
    affineEquiv U B (h U) (x ≫ i.toMul.hom.hom) =
      precompose (finitePullback p k T U i) (affineEquiv T B (h T) x) := by
  obtain ⟨a,rfl⟩ := (affinePointEquiv T.G B).surjective x
  rw [← affinePointEquiv_comp_hom i a.ofConv]
  change evalPoint U ((affinePointEquiv U.G B).symm (affinePointEquiv U.G B _)).ofConv =
    precompose _ (evalPoint T ((affinePointEquiv T.G B).symm (affinePointEquiv T.G B a)).ofConv)
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  apply entry_ext
  intro y
  rfl

variable {T U Z}

theorem pullback_surjective_of_affine_injective (h : PrimitiveAffinePointReconstructionStatement p k)
    {i : T.G ⟶ U.G} (hi : ∀ R : CommAlgCat.{u} K,
      Function.Injective (fun x : test R ⟶ T.G.X => x ≫ i.toMul.hom.hom)) :
    Function.Surjective (finitePullback p k T U i).val := by
  apply surjective_of_precompose_injective
  let R := CommAlgCat.of K (CartierSeries.C p k)
  intro x y he
  obtain ⟨a,rfl⟩ := (affineEquiv T R (h T)).surjective x
  obtain ⟨b,rfl⟩ := (affineEquiv T R (h T)).surjective y
  apply congrArg
  apply hi R
  apply (affineEquiv U R (h U)).injective
  rw [affineEquiv_comp T U R h, affineEquiv_comp T U R h]
  exact he

theorem finitePullback_exact_of_fppf (h : PrimitiveAffinePointReconstructionStatement p k)
    {i : T.G ⟶ U.G} {q : U.G ⟶ Z.G} (he : CommGroupScheme.AffineFppfShortExact i q) :
    Function.Injective (finitePullback p k U Z q).val ∧
      Function.Exact (finitePullback p k U Z q).val (finitePullback p k T U i).val ∧
      Function.Surjective (finitePullback p k T U i).val :=
  ⟨pullbackCovector_injective_of_fppf (p := p) he,pullbackCovector_exact_of_fppf (p := p) he,
    pullback_surjective_of_affine_injective h he.1⟩

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
private theorem trivial_affine_test (T : FinitePGroupScheme p k) (R : CommAlgCat.{u} K)
    [Subsingleton R] : Subsingleton (test R ⟶ T.G.X) := by
  constructor
  intro x y
  apply (affinePointEquiv T.G R).symm.injective
  apply WithConv.ofConv_injective
  exact AlgHom.ext fun _ => Subsingleton.elim _ _

theorem affine_injective_of_pullback_surjective (h : PrimitiveAffinePointReconstructionStatement p k)
    {i : T.G ⟶ U.G} (hi : Function.Surjective (finitePullback p k T U i).val)
    (R : CommAlgCat.{u} K) :
    Function.Injective (fun x : test R ⟶ T.G.X => x ≫ i.toMul.hom.hom) := by
  rcases subsingleton_or_nontrivial R with ht|ht
  · have := trivial_affine_test T R
    exact fun _ _ _ => Subsingleton.elim _ _
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k _).injective p
  intro x y he
  apply (affineEquiv T R (h T)).injective
  apply precompose_injective (g := finitePullback p k T U i) hi
  rw [← affineEquiv_comp T U R h, ← affineEquiv_comp T U R h]
  exact congrArg (affineEquiv U R (h U)) he

theorem affine_kernel_of_pullback_exact (h : PrimitiveAffinePointReconstructionStatement p k)
    {i : T.G ⟶ U.G} {q : U.G ⟶ Z.G}
    (he : Function.Exact (finitePullback p k U Z q).val (finitePullback p k T U i).val)
    (hi : Function.Surjective (finitePullback p k T U i).val)
    (R : CommAlgCat.{u} K) (x : test R ⟶ U.G.X) :
    x ≫ q.toMul.hom.hom = 1 ↔ ∃ y : test R ⟶ T.G.X, y ≫ i.toMul.hom.hom = x := by
  rcases subsingleton_or_nontrivial R with ht|ht
  · have := trivial_affine_test U R
    have := trivial_affine_test Z R
    exact iff_of_true (Subsingleton.elim _ _) ⟨1,Subsingleton.elim _ _⟩
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k _).injective p
  rw [← (affineEquiv Z R (h Z)).injective.eq_iff, affineEquiv_one, affineEquiv_comp U Z R h,
    precompose_exact (f := finitePullback p k U Z q) (g := finitePullback p k T U i) he hi]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨y,rfl⟩ := (affineEquiv T R (h T)).surjective a
    exact ⟨y,(affineEquiv U R (h U)).injective ((affineEquiv_comp T U R h i y).trans ha)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(affineEquiv_comp T U R h i y).symm⟩

end Langlands.FiniteDieudonneModule
