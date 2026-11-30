import Langlands.AbelianScheme.Tate.PointHomPrimeAdic
import Langlands.AbelianScheme.Tate.MultiplicativePrimeAffine
import Langlands.AbelianScheme.Tate.TwistRankProof
import Langlands.AbelianScheme.NeronModelPoints
import Langlands.GroupScheme.Torus.Lattice

/-! # Prime-adic Tate maps of monomorphisms and of split tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Tate.PrimeAdic

variable {S : Scheme.{u}} (T : Over S) (p : ℕ) [Fact p.Prime]
variable {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X]

/-- The trivial homomorphism induces the zero map on rational Tate modules. -/
lemma rationalMap_one : rationalMap T p (1 : G ⟶ H) = 0 := by
  have h := rationalMap_mul T p (1 : G ⟶ H) 1
  rw [one_mul] at h
  exact left_eq_add.mp h

/-- The Tate map of a homomorphism of group schemes is the Tate map of postcomposition on
points. -/
lemma map_eq_pointMap (f : G ⟶ H) : map T p f = pointMap p (postcompPoints T f) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  apply toSection_injective H T (p ^ n)
  rfl

/-- The rational Tate map of a homomorphism of group schemes is the rational Tate map of
postcomposition on points. -/
lemma rationalMap_eq_rationalPointMap (f : G ⟶ H) :
    rationalMap T p f = rationalPointMap p (postcompPoints T f) := by
  rw [rationalMap, rationalPointMap, map_eq_pointMap]

/-- A homomorphism of group schemes whose underlying morphism of schemes is a monomorphism
induces an injective map on rational Tate modules. -/
lemma rationalMap_injective_of_mono (f : G ⟶ H) [Mono f.hom.hom.left] :
    Function.Injective (rationalMap T p f) := by
  rw [rationalMap_eq_rationalPointMap]
  apply rationalPointMap_injective
  intro x y h
  apply Over.OverMorphism.ext
  exact (cancel_mono f.hom.hom.left).mp (congrArg CommaMorphism.left h)

/-- Over a separably closed field in which `p` is nonzero, the rational `p`-adic Tate module
of the multiplicative group is nonzero. -/
lemma nontrivial_rational_gm (k : Type u) [Field k] [IsSepClosed k] (hp : (p : k) ≠ 0) :
    Nontrivial (Rational (Gm (Spec (.of k))).toGrp (Over.mk (𝟙 (Spec (.of k)))) p) := by
  obtain ⟨e⟩ := TateTwist.integralRankOne k p inferInstance hp
  let e₁ := Gm.TateComparison.affinePrimeRationalEquiv p (𝟙 (Spec (CommRingCat.of k)))
  let e₂ : TateTwist.Rational (CommRingCat.of k) p ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℤ_[p]] ℤ_[p] :=
    (e.baseChange ℤ_[p] ℚ_[p] _ _).symm
  let e₃ : ℚ_[p] ⊗[ℤ_[p]] ℤ_[p] ≃ₗ[ℤ_[p]] ℚ_[p] := TensorProduct.rid ℤ_[p] ℚ_[p]
  exact (e₁.toEquiv.trans (e₂.toEquiv.trans e₃.toEquiv)).nontrivial

/-- The rational Tate maps of the coordinate cocharacters of a split torus. -/
abbrev rationalSingle (I : Type u) [Finite I] (i : I) :=
  rationalMap T p (CommGroupScheme.groupHom (splitTorus.single S I i))

/-- The rational Tate maps of the coordinate characters of a split torus. -/
abbrev rationalProj (I : Type u) [Finite I] (i : I) :=
  rationalMap T p (CommGroupScheme.groupHom (splitTorus.proj S I i))

open Classical in
/-- The coordinate characters and cocharacters are dual on rational Tate modules. -/
lemma rationalProj_rationalSingle (I : Type u) [Finite I] (i j : I)
    (v : Rational (Gm S).toGrp T p) :
    rationalProj T p I j (rationalSingle T p I i v) = if i = j then v else 0 := by
  rw [rationalProj, rationalSingle, ← LinearMap.comp_apply, ← rationalMap_comp]
  change rationalMap T p (CommGroupScheme.groupHom
    (splitTorus.single S I i ≫ splitTorus.proj S I j)) v = _
  rw [splitTorus.single_comp_proj]
  split_ifs
  · change rationalMap T p (𝟙 (Gm S).toGrp) v = v
    rw [rationalMap_id]
    rfl
  · change rationalMap T p (1 : (Gm S).toGrp ⟶ (Gm S).toGrp) v = 0
    rw [rationalMap_one]
    rfl

/-- The images of a nonzero vector under the coordinate cocharacters of a split torus are
linearly independent. -/
lemma linearIndependent_rationalSingle (I : Type u) [Finite I]
    {v : Rational (Gm S).toGrp T p} (hv : v ≠ 0) :
    LinearIndependent ℚ_[p] fun i : I => rationalSingle T p I i v := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := congrArg (rationalProj T p I i) hc
  rw [map_sum, map_zero] at h
  have h2 : ∑ j ∈ s, rationalProj T p I i (c j • rationalSingle T p I j v) = c i • v := by
    rw [Finset.sum_eq_single i]
    · rw [map_smul, rationalProj_rationalSingle]
      simp
    · intro b _ hb
      rw [map_smul, rationalProj_rationalSingle]
      simp [hb]
    · intro h'
      exact absurd hi h'
  rw [h2] at h
  exact (smul_eq_zero.mp h).resolve_right hv

/-- Over a separably closed field `k` in which `p` is nonzero, the rational `p`-adic Tate
module of the split torus `𝔾_m^I` contains a linearly independent family indexed by `I`. -/
theorem exists_linearIndependent_rational_splitTorus (k : Type u) [Field k] [IsSepClosed k]
    (hp : (p : k) ≠ 0) (I : Type u) [Finite I] :
    ∃ x : I → Rational (splitTorus (Spec (.of k)) I) (Over.mk (𝟙 (Spec (.of k)))) p,
      LinearIndependent ℚ_[p] x := by
  have := nontrivial_rational_gm p k hp
  obtain ⟨v, hv⟩ := exists_ne (0 : Rational (Gm (Spec (.of k))).toGrp
    (Over.mk (𝟙 (Spec (.of k)))) p)
  exact ⟨_, linearIndependent_rationalSingle _ p I hv⟩

end Langlands.GroupScheme.Tate.PrimeAdic
