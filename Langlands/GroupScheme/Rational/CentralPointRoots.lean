import Langlands.GroupScheme.Reductive.SplitSemisimpleRootSpanSufficiency
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Roots are trivial on central rational points

Over a separably closed field `K`, a rational point of a smooth separated group scheme `G` that
commutes with every rational point is central in the scheme-theoretic sense (it lies in
`center G`), because rational points are dense. A torus point whose image in `G` is
scheme-theoretically central acts trivially through `Ad`, so every root takes the value `1`
at it. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- **Commuting with rational points gives centrality.** Over a separably closed field `K`, a
rational point `g` of a smooth separated group scheme `G` that commutes with every rational point
lies in the scheme-theoretic centre: it commutes with every point over every test scheme. The
morphisms `x ↦ g x` and `x ↦ x g` of `G` agree on rational points, which are dense. -/
theorem mem_center_of_commute_rationalPoints {K : Type u} [Field K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [Smooth G.X.hom] [IsSeparated G.X.hom]
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X)
    (hg : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X, Commute g p) :
    g ∈ (center G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
  have hu : ∀ {T' : Over (Spec (CommRingCat.of K))}
      (a b : T' ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))), a = b :=
    fun a b => Over.OverMorphism.ext (by simpa using (Over.w a).trans (Over.w b).symm)
  let t : G.X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) := Over.homMk G.X.hom (by simp)
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ G.X.hom
  have hφ : (t ≫ g) * 𝟙 G.X = 𝟙 G.X * (t ≫ g) := by
    apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
      (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
        K G.X)
    intro p
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, hu (p ≫ t) (𝟙 _), Category.id_comp,
      Category.comp_id]
    exact hg p
  intro T' a h
  have h1 := congrArg (h ≫ ·) hφ
  simp only [MonObj.comp_mul, Category.comp_id] at h1
  rw [hu a (h ≫ t), Category.assoc]
  exact h1

/-- A point of the scheme-theoretic centre acts trivially through the adjoint action. -/
theorem adjoint_eq_of_mem_center {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
    [IsAffineHom G.X.hom] {B : Type u} [CommRing B] [Algebra R B] (g : Lie.AffinePoints G B)
    (hg : g ∈ (center G).carrier ((algSpec R).obj (op (CommAlgCat.of R B))))
    (X : Additive (lieKernel G B)) :
    adjoint G B g X = X := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val]
  have hc : Commute (Lie.constant G g) X.toMul.val := by
    have h := hg _
      ((algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom R B B)).op) X.toMul.val
    simpa only [Lie.constant, Lie.affineMap_apply, Category.assoc] using h
  rw [hc.eq, mul_inv_cancel_right]

section Field

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- **Roots are trivial on central torus points over test algebras.** If the image in `G` of a
`B`-point `s` of `T` is scheme-theoretically central, every root of `T` in `G` takes the value
`1` at `s`. -/
theorem characterValue_root_eq_one_of_mem_center (i : T.toGrp ⟶ G)
    {B : Type u} [CommRing B] [Algebra k B] (s : Lie.AffinePoints T.toGrp B)
    (hs : s ≫ i.hom.hom ∈
      (center G).carrier ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B))))
    {α : characterLattice T} (hα : α ∈ roots i) :
    Lie.characterValue α s = 1 := by
  obtain ⟨X, hXmem, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hw := (mem_weightSpace.1 hXmem) B s
  have hz := adjoint_eq_of_mem_center (s ≫ i.hom.hom) hs
    (lieKernelMapLinear G (Algebra.ofId k B) X)
  rw [hw] at hz
  have h0 : ((Lie.characterValue α s : B) - 1) ⊗ₜ[k] X = 0 := by
    apply (Lie.kernelScalarExtension G B).injective
    rw [Lie.kernelScalarExtension_tmul, LinearEquiv.map_zero, sub_smul, one_smul, hz, sub_self]
  exact Units.ext (sub_eq_zero.1 (eq_zero_of_tmul_eq_zero hX0 h0))

/-- **Roots are trivial on central torus points.** If the image in `G` of a point `x` of `T` over
an affine test scheme is scheme-theoretically central, every root of `T` in `G` takes the value
`1` at `x`. -/
theorem pointCharacters_root_eq_one_of_mem_center (i : T.toGrp ⟶ G)
    (U : Over (Spec (CommRingCat.of k))) [IsAffine U.left] (x : U ⟶ T.X)
    (hx : x ≫ i.hom.hom ∈ (center G).carrier U)
    {α : characterLattice T} (hα : α ∈ roots i) :
    characterLattice.pointCharacters T U x (.ofAdd α) = 1 := by
  obtain ⟨A, ⟨e⟩⟩ := (essImage_algSpec (G := U)).2 inferInstance
  let s : Lie.AffinePoints T.toGrp A.unop := e.hom ≫ x
  have hs : s ≫ i.hom.hom ∈ (center G).carrier ((algSpec (CommRingCat.of k)).obj A) := by
    intro T' a h
    have := hx T' (a ≫ e.hom) h
    simpa only [s, Category.assoc] using this
  have hp := pointCharacters_algSpec_eq_one s
    (characterValue_root_eq_one_of_mem_center i s hs hα)
  have hn := characterLattice.pointCharacters_naturality T e.inv s α
  rw [hp, map_one] at hn
  simpa only [s, Category.assoc, Iso.inv_hom_id_assoc] using hn

end Field

end Langlands.GroupScheme
