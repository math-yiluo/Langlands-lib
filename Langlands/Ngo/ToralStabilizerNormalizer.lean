import Langlands.Ngo.ToralStabilizerConjugation
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.RelativeWeylGroupRestrictProof
import Langlands.GroupScheme.Rational.TorusNormalizerRigidity
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # From the toral stabilizer to the normalizer and its field-valued points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.ToralStabilizer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "T" => p.torus.toGrp
local notation "iT" => p.inclusion.hom.hom
local notation "R" => CommRingCat.of k

section Tests

variable {A : Type u} [CommRing A] [Algebra k A]
    {ξ : lieKernel p.torus.toGrp A} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    {g : Lie.AffinePoints G A}

theorem commute_refinement (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    {V : Over (Spec R)} (a : V ⟶ (algSpec R).obj (op (CommAlgCat.of k A))) (s t : V ⟶ p.torus.X) :
    Commute (s ≫ iT) ((a ≫ g) * (t ≫ iT) * (a ≫ g)⁻¹) := by
  let := p.isSplitTorus.isAffineHom
  let B : CommAlgCat R := unop ((algΓ R).obj V)
  let f : A →ₐ[k] B := (((algΓAlgSpecAdjunction R).homEquiv V
    (op (CommAlgCat.of k A))).symm a).unop.hom
  have ha : (algΓAlgSpecAdjunction R).unit.app V ≫
      (algSpec R).map (CommAlgCat.ofHom f).op = a :=
    ((algΓAlgSpecAdjunction R).homEquiv V (op (CommAlgCat.of k A))).apply_symm_apply a
  have hc := commute_conj p (tangent_map p hx f) (hu.map f) (fixed_map p hg f)
    (Lie.affinizationFactor T s) (Lie.affinizationFactor T t)
  have he := congrArg (fun q => (algΓAlgSpecAdjunction R).unit.app V ≫ q) hc.eq
  simp only [MonObj.comp_mul, GrpObj.comp_inv, Lie.affineMap_apply, ← Category.assoc,
    ha, Lie.unit_affinizationFactor] at he
  exact he

theorem conj_mem_range (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ)
    {V : Over (Spec R)} (a : V ⟶ (algSpec R).obj (op (CommAlgCat.of k A))) (t : V ⟶ p.torus.X) :
    (a ≫ g) * (t ≫ iT) * (a ≫ g)⁻¹ ∈ (SubgroupFunctor.range p.inclusion).carrier V := by
  rw [← maximalTorusCentralizer k G p.isConnectedReductive _ _ p.isMaximalTorus]
  intro W b s
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
    ← Category.assoc]
  exact (commute_refinement p hx hu hg (b ≫ a) s (b ≫ t)).symm

theorem normalizes (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ) :
    g ∈ (torusNormalizer p.inclusion).carrier ((algSpec R).obj (op (CommAlgCat.of k A))) := by
  rintro V a _ ⟨t, rfl⟩
  refine ⟨conj_mem_range p hx hu hg a t, ?_⟩
  have hi := conj_mem_range p hx hu (fixed_inv p hg) a t
  rw [GrpObj.comp_inv, inv_inv] at hi
  exact hi

open TorusConjugation in
/-- A normalizing point centralizes as soon as its field-valued specializations do. -/
theorem centralizes_of_fields (hn : g ∈ (torusNormalizer p.inclusion).carrier ((algSpec R).obj (op (CommAlgCat.of k A))))
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (f : A →ₐ[k] K),
      Lie.affineMap G f g ∈ (torusCentralizer p.inclusion).carrier ((algSpec R).obj (op (CommAlgCat.of k K)))) :
    g ∈ (torusCentralizer p.inclusion).carrier ((algSpec R).obj (op (CommAlgCat.of k A))) := by
  classical
  let U := (algSpec R).obj (op (CommAlgCat.of k A))
  have : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  obtain ⟨I, hI, ⟨e⟩⟩ := p.isSplitTorus
  let := Fintype.ofFinite I
  suffices h1 : ActsBy e hn 1 (𝟙 U) by
    simpa only [Category.id_comp] using (actsBy_one_iff e hn (𝟙 U)).mp h1
  apply actsBy_of_forall_actsAtPoint
  intro z
  let K := U.left.residueField z
  let y : Spec K ⟶ Spec (CommRingCat.of A) := U.left.fromSpecResidueField z
  let φ : A →+* K := (Spec.preimage y).hom
  let : Algebra k K := (φ.comp (algebraMap k A)).toAlgebra
  let f : A →ₐ[k] K := ⟨φ, fun _ => rfl⟩
  let b : (algSpec R).obj (op (CommAlgCat.of k K)) ⟶ U := (algSpec R).map (CommAlgCat.ofHom f).op
  exact (actsBy_congr e hn 1 (overHom (U := U) y) b (Spec.map_preimage y).symm).mpr
    ((actsBy_one_iff e hn b).mpr (h K f))

end Tests

/-- Over a field a stabilizer point in the normalizer differs from a constant
representative by a torus point. Hence the representative also fixes the vector. -/
theorem centralizes_of_constant {K : Type u} [Field K] [Algebra k K]
    {ξ : lieKernel p.torus.toGrp K} {g : Lie.AffinePoints G K}
    (hn : g ∈ (torusNormalizer p.inclusion).carrier ((algSpec R).obj (op (CommAlgCat.of k K))))
    (hg : adjoint G K g (toralVector p ξ) = toralVector p ξ)
    (h : ∀ n : normalizerPoints p.inclusion,
      adjoint G K (G.constantPoint n.val ((algSpec R).obj (op (CommAlgCat.of k K))))
        (toralVector p ξ) = toralVector p ξ → n.val ∈ centralizerPoints p.inclusion) :
    g ∈ (torusCentralizer p.inclusion).carrier ((algSpec R).obj (op (CommAlgCat.of k K))) := by
  let U := (algSpec R).obj (op (CommAlgCat.of k K))
  have : ConnectedSpace U.left := by
    change ConnectedSpace (Spec (CommRingCat.of K))
    infer_instance
  obtain ⟨w, hw⟩ := (relativeWeylGroupRestrict_bijective k G p.isConnectedReductive
    p.torus p.inclusion (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) U).2
    (QuotientGroup.mk ⟨g, hn⟩)
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [relativeWeylGroupRestrict_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hw
  let a := G.constantPoint n.val U
  have hz : a⁻¹ * g ∈ (torusCentralizer p.inclusion).carrier U := hw
  have ht := hz
  rw [maximalTorusCentralizer k G p.isConnectedReductive _ _ p.isMaximalTorus,
    SubgroupFunctor.mem_range] at ht
  obtain ⟨t, ht⟩ := ht
  have hi : adjoint G K a⁻¹ (toralVector p ξ) = toralVector p ξ := by
    have he := toralVector_fixed p ξ t
    rw [ht, map_mul, Module.End.mul_apply, hg] at he
    exact he
  have ha : a ∈ (torusCentralizer p.inclusion).carrier U := by
    apply normalizerPointsRestrict_mem_torusCentralizer p.inclusion U (n := n)
    apply h
    have hf := fixed_inv p hi
    rwa [inv_inv] at hf
  have hprod := ((torusCentralizer p.inclusion).carrier U).mul_mem ha hz
  rwa [mul_inv_cancel_left] at hprod

end Langlands.Ngo.ToralStabilizer
