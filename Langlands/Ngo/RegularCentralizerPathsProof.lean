import Langlands.Ngo.RegularCentralizerPaths
import Langlands.Ngo.PartialPrincipalTorusProof
import Langlands.Ngo.JointCentralizerProof
import Langlands.GroupScheme.SimpleRootKernelPathsProof
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.Ngo.RegularCentralizerNormalFormProof
import Langlands.Ngo.RegularCentralizerBorelProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.JordanCentralizerProof
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.UnipotentTangent
import Langlands.GroupScheme.Rational.Characters
import Langlands.Ngo.PrincipalBorelIdentificationProof

/-! # Connected families in centralizers of regular elements

This file proves `RegularCentralizerPathsStatement`: over an algebraically
closed field `k` of good characteristic, every rational point of the
scheme-theoretic centralizer of a regular Lie element is joined to a point of
the centre by a finite chain of connected families inside the centralizer.

By `regularCentralizerNormalForm` the element is a conjugate `Ad(v)(t + n)`,
with `t` toral of degree zero and `n = partialPrincipalPlus p S` a sum of
pinned simple root vectors commuting with `t`. Conjugation by the constant
point `v` transports connected families (`joinedByFamilies_conjugate`), so it
suffices to treat `t + n`. By `regularCentralizerBorel` its centralizer lies
in the principal Borel. Since `t` is semisimple and `n` nilpotent, the Jordan
equality `Lie.jordanCentralizer` identifies the centralizer with the
intersection of the centralizers of `t` and `n`. In that intersection
`partialCentralizerPaths_of` combines the polynomial contraction
`jointCentralizerContraction` to a torus point with the paths
`simpleRootKernelPaths` from such a torus point to the centre.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- A point of a subgroup functor over the polynomial ring `k[X]` is a
connected family: its values at `1` and at `0` are joined in the subgroup
functor, since the affine line `Spec k[X]` is connected. -/
theorem joinedByFamilies_of_polynomial {F : SubgroupFunctor G}
    (q : Lie.AffinePoints G (Polynomial k)) (hq : q ∈ F.carrier _) :
    F.JoinedByFamilies (Lie.affineMap G (Polynomial.aeval (1 : k)) q)
      (Lie.affineMap G (Polynomial.aeval (0 : k)) q) := by
  apply Relation.ReflTransGen.single
  refine ⟨_, ?_, q, hq, _, _, rfl, rfl⟩
  exact inferInstanceAs (PreconnectedSpace (PrimeSpectrum (Polynomial k)))

variable [IsAffineHom G.X.hom]

/-- A rational point of the centralizer of `X` fixes `X` under the adjoint
action. -/
private theorem fixed_of_mem {X : Additive (lieKernel G k)} {g : Lie.AffinePoints G k}
    (hg : g ∈ (Lie.elementCentralizer G X.toMul).carrier _) :
    adjoint G k g X = X := by
  have h := (Lie.mem_elementCentralizer_adjoint_iff G X.toMul g).mp hg
  have he : lieKernelMapLinear G (Algebra.ofId k k) X = X := by
    apply Additive.toMul.injective
    exact lieKernelMap_id G X.toMul
  change adjoint G k g (lieKernelMapLinear G (Algebra.ofId k k) X) =
    lieKernelMapLinear G (Algebra.ofId k k) X at h
  rwa [he] at h

/-- Every point of the pinned torus, over any test, centralizes a Lie element
of adjoint weight zero for that torus. -/
private theorem mem_of_zeroWeight (p : SplitPinning G) (t : Additive (lieKernel G k))
    (ht : t ∈ weightSpace p.inclusion 0) {U : Over (Spec (CommRingCat.of k))}
    (z : U ⟶ p.torus.toGrp.X) :
    z ≫ p.inclusion.hom.hom ∈ (Lie.elementCentralizer G t.toMul).carrier U := by
  intro A _ _ a
  rw [← Category.assoc, Lie.commute_constant_iff]
  apply Additive.ofMul.injective
  have h := ht A (a ≫ z)
  rw [Lie.characterValue_zero, Units.val_one, one_smul] at h
  exact h

/-- If a character pairs to zero with a cocharacter, then the composite of
the cocharacter with the character is the trivial homomorphism on points. -/
private theorem pairing_zero_comp {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (ν : cocharacterLattice T) (χ : characterLattice T) (h : latticePairing T χ ν = 0) :
    (CommGroupScheme.groupHom ν).hom.hom ≫ (CommGroupScheme.groupHom χ).hom.hom = 1 := by
  have he : ν ≫ χ = 0 := (gmEndEquiv k).injective (h.trans (map_zero _).symm)
  have hm := comp_groupHom_comp (𝟙 (Gm (Spec (CommRingCat.of k))).X) ν χ
  rw [he, comp_groupHom_zero, Category.id_comp] at hm
  exact hm.symm

/-- Let `t` be a toral element of degree zero and `n` the sum of the pinned
simple root vectors indexed by `S`. Every rational point of the positive
parabolic that centralizes both `t` and `n` is joined to a central point by
connected families inside the intersection of the two centralizers. The
three hypotheses are the statements proved by `jointCentralizerContraction`,
`partialPrincipalTorus` and `simpleRootKernelPaths`. -/
theorem partialCentralizerPaths_of [IsAlgClosed k]
    (hc : JointCentralizerContractionStatement.{u}) (hp : PartialPrincipalTorusStatement.{u})
    (hr : SimpleRootKernelPathsStatement.{u}) (p : SplitPinning G) (S : Finset p.base.support)
    (t : Additive (lieKernel G k)) (ht : t ∈ principalGrade p 0)
    (hw : t ∈ weightSpace p.inclusion 0) (g : Lie.AffinePoints G k)
    (hg : g ∈ (Dynamic.parabolic p.positiveGm).carrier _)
    (hgt : g ∈ (Lie.elementCentralizer G t.toMul).carrier _)
    (hgn : g ∈ (Lie.elementCentralizer G (partialPrincipalPlus p S).toMul).carrier _) :
    ∃ z : Lie.AffinePoints G k, z ∈ (center G).carrier _ ∧
      (Lie.elementCentralizer G t.toMul ⊓
        Lie.elementCentralizer G (partialPrincipalPlus p S).toMul).JoinedByFamilies g z := by
  let n := partialPrincipalPlus p S
  let F := Lie.elementCentralizer G t.toMul ⊓ Lie.elementCentralizer G n.toMul
  obtain ⟨hn, hs, hs'⟩ := hp p S
  obtain ⟨q, hqt, hqn, h₁, z, h₀⟩ :=
    hc k G p t n ht hn g hg (fixed_of_mem hgt) (fixed_of_mem hgn)
  have hq : q ∈ F.carrier _ := ⟨hqt, hqn⟩
  have hz : z ≫ p.inclusion.hom.hom ∈ F.carrier _ := by
    rw [← h₀]
    exact F.comp_mem _ hq
  have path := joinedByFamilies_of_polynomial (F := F) q hq
  rw [h₁, h₀] at path
  have hν : ∀ ν : cocharacterLattice p.torus, (∀ a ∈ S, latticePairing p.torus
      (p.rootDatum.root a) ν = 0) →
      (CommGroupScheme.groupHom ν).hom.hom ≫ p.inclusion.hom.hom ∈ F.carrier _ := by
    intro ν h
    exact ⟨mem_of_zeroWeight p t hw _, hs _ fun a ha => pairing_zero_comp ν _ (h a ha)⟩
  obtain ⟨y, hy, hy'⟩ := hr p (↑S) F hν z hz (hs' z hz.2)
  exact ⟨y, hy, path.trans hy'⟩

/-- If `g` fixes `X` under the adjoint action, then `v * g * v⁻¹` fixes
`Ad(v) X`. -/
private theorem adjoint_conj_fixed {A : Type u} [CommRing A] [Algebra k A]
    (v g : Lie.AffinePoints G A) (X : Additive (lieKernel G A))
    (hg : adjoint G A g X = X) :
    adjoint G A (v * g * v⁻¹) (adjoint G A v X) = adjoint G A v X := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
    Module.End.mul_apply, hg]

/-- A rational point of `G`, viewed as a point over the base. -/
private noncomputable def basePoint (v : Lie.AffinePoints G k) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X :=
  Over.homMk v.left (by
    have h := v.w
    change v.left ≫ G.X.hom = Spec.map (𝟙 (CommRingCat.of k)) at h
    rwa [Spec.map_id] at h)

set_option maxHeartbeats 800000 in
omit [IsAffineHom G.X.hom] in
/-- On an affine test `Spec A`, the constant point attached to a rational
point `v` is the scalar extension of `v` to `A`. -/
private theorem constant_eq (v : Lie.AffinePoints G k) (A : Type u) [CommRing A] [Algebra k A] :
    G.constantPoint (basePoint v) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) =
      Lie.affineMap G (Algebra.ofId k A) v := by
  apply Over.OverMorphism.ext
  rfl

/-- Conjugation by the constant point of a rational point `v` carries the
centralizer of `X` into the centralizer of `Ad(v) X`, over every test. -/
private theorem conjugate_mem (v : Lie.AffinePoints G k) (X : Additive (lieKernel G k))
    {T : Over (Spec (CommRingCat.of k))} (q : T ⟶ G.X)
    (hq : q ∈ (Lie.elementCentralizer G X.toMul).carrier _) :
    G.constantPoint (basePoint v) T * q * (G.constantPoint (basePoint v) T)⁻¹ ∈
      (Lie.elementCentralizer G (adjoint G k v X).toMul).carrier _ := by
  intro A _ _ a
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    constantPoint_naturality, constant_eq, Lie.commute_constant_iff]
  apply Additive.ofMul.injective
  let f := Algebra.ofId k A
  let w := Lie.affineMap G f v
  change adjoint G A (w * (a ≫ q) * w⁻¹)
    (lieKernelMapLinear G f (adjoint G k v X)) = lieKernelMapLinear G f (adjoint G k v X)
  rw [adjoint_naturality]
  apply adjoint_conj_fixed
  exact (Lie.mem_elementCentralizer_adjoint_iff G X.toMul (a ≫ q)).mp
    ((Lie.elementCentralizer G X.toMul).comp_mem a hq)

/-- Conjugation by a rational point `v` carries chains of connected families
in the centralizer of `X` to chains in the centralizer of `Ad(v) X`. -/
theorem joinedByFamilies_conjugate (v : Lie.AffinePoints G k) (X : Additive (lieKernel G k))
    {g z : Lie.AffinePoints G k} (h : (Lie.elementCentralizer G X.toMul).JoinedByFamilies g z) :
    (Lie.elementCentralizer G (adjoint G k v X).toMul).JoinedByFamilies
      (v * g * v⁻¹) (v * z * v⁻¹) := by
  refine Relation.ReflTransGen.lift (fun g => v * g * v⁻¹) ?_ g z h
  rintro x y ⟨T, hT, q, hq, a, b, ha, hb⟩
  refine ⟨T, hT, _, conjugate_mem v X q hq, a, b, ?_, ?_⟩
  · rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ha,
      constantPoint_naturality, constant_eq]
    change Lie.affineMap G (AlgHom.id k k) v * x * (Lie.affineMap G (AlgHom.id k k) v)⁻¹ = _
    rw [Lie.affineMap_id]
  · rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, hb,
      constantPoint_naturality, constant_eq]
    change Lie.affineMap G (AlgHom.id k k) v * y * (Lie.affineMap G (AlgHom.id k k) v)⁻¹ = _
    rw [Lie.affineMap_id]

/-- A Lie element of principal degree zero lies in the Lie algebra of the
pinned split torus, hence is semisimple. -/
theorem isSemisimple_of_mem_principalGrade_zero (p : SplitPinning G)
    (t : Additive (lieKernel G k)) (ht : t ∈ principalGrade p 0) :
    Lie.IsSemisimpleElement G t.toMul := by
  let := p.isSplitTorus.isAffineHom
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have hrep : (SubgroupFunctor.range p.inclusion).IsRepresentedBy p.inclusion :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  rw [principalGrade, ite_eq_left rfl, SubgroupFunctor.lie_eq_range _ k _ hrep] at ht
  obtain ⟨s, rfl⟩ := ht
  exact (Lie.isSemisimpleElement_of_isSplitTorus p.isSplitTorus s.toMul).map p.inclusion

/-- A Lie element of the positive unipotent subgroup acts nilpotently in
every matrix representation of `G`. -/
theorem isNilpotent_of_mem_principalUnipotentLie (p : SplitPinning G)
    (n : Additive (lieKernel G k)) (hn : n ∈ principalUnipotentLie p)
    (d : ℕ) (ρ : MatrixRepresentation G (Fin d)) :
    IsNilpotent (ρ.tangentMatrix k n.toMul) := by
  have hrep : (SubgroupFunctor.range p.positiveUnipotentHom).IsRepresentedBy
      p.positiveUnipotentHom := ⟨p.isRepresentedBy_positiveUnipotentHom.1, rfl⟩
  rw [principalUnipotentLie, SubgroupFunctor.lie_eq_range _ k _ hrep] at hn
  obtain ⟨s, rfl⟩ := hn
  change IsNilpotent (ρ.tangentMatrix k (Lie.targetMap p.positiveUnipotentHom k s.toMul))
  rw [← MatrixRepresentation.tangentMatrix_restrict]
  exact MatrixRepresentation.isNilpotent_tangentMatrix_of_isUnipotent
    p.isUnipotent_positiveUnipotent _ k _

/-- A rational point centralizing `Ad(v) X` is the conjugate by `v` of a
rational point centralizing `X`. -/
private theorem conj_mem_of_mem (v g : Lie.AffinePoints G k) (X : Additive (lieKernel G k))
    (hg : g ∈ (Lie.elementCentralizer G (adjoint G k v X).toMul).carrier _) :
    v⁻¹ * g * v ∈ (Lie.elementCentralizer G X.toMul).carrier _ := by
  have h := conjugate_mem v⁻¹ (adjoint G k v X) g hg
  rw [constant_eq, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] at h
  change Lie.affineMap G (AlgHom.id k k) v⁻¹ * g * (Lie.affineMap G (AlgHom.id k k) v⁻¹)⁻¹ ∈
    (Lie.elementCentralizer G X.toMul).carrier _ at h
  rwa [Lie.affineMap_id, inv_inv] at h

/-- The conclusion of `RegularCentralizerPathsStatement` for `X` implies the
same conclusion for every conjugate `Ad(v) X`: central points are fixed by
conjugation. -/
private theorem paths_of_conjugate (v : Lie.AffinePoints G k) (X : Additive (lieKernel G k))
    (h : ∀ g : Lie.AffinePoints G k, g ∈ (Lie.elementCentralizer G X.toMul).carrier _ →
      ∃ z : Lie.AffinePoints G k, z ∈ (center G).carrier _ ∧
        (Lie.elementCentralizer G X.toMul).JoinedByFamilies g z)
    (g : Lie.AffinePoints G k)
    (hg : g ∈ (Lie.elementCentralizer G (adjoint G k v X).toMul).carrier _) :
    ∃ z : Lie.AffinePoints G k, z ∈ (center G).carrier _ ∧
      (Lie.elementCentralizer G (adjoint G k v X).toMul).JoinedByFamilies g z := by
  obtain ⟨z, hz, hp⟩ := h _ (conj_mem_of_mem v g X hg)
  refine ⟨z, hz, ?_⟩
  have hpath := joinedByFamilies_conjugate v X hp
  rw [← mul_assoc v _ v, mul_inv_cancel_left, mul_inv_cancel_right,
    (commute_of_mem_center hz v).symm.eq, mul_inv_cancel_right] at hpath
  exact hpath

/-- Over an algebraically closed field of good characteristic, every rational
point of the centralizer of a regular Lie element is joined to a central point
by finitely many connected families inside the centralizer. -/
theorem regularCentralizerPaths : RegularCentralizerPathsStatement.{u} := by
  intro k _ _ G _ p hchar X H i hrep hdim
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨v, t, S, ht, htn, hv, H', i', hrep', hdim'⟩ :=
    regularCentralizerNormalForm p hchar X i hrep hdim
  let n := partialPrincipalPlus p S
  have he : X = (adjoint G k v (t + n)).toMul := congrArg Additive.toMul hv.symm
  rw [he]
  apply paths_of_conjugate
  obtain ⟨hB, _, _, hBlie, hUlie, _, _⟩ := principalBorelIdentification k G p
  have hn : n ∈ principalGrade p 1 := (partialPrincipalTorus p S).1
  have hnU : n ∈ principalUnipotentLie p := by
    rw [hUlie]
    exact (le_iSup (fun m : ℕ => principalGrade p (m + 1)) 0 : _ ≤ _) hn
  have hsum : t + n ∈ principalBorelLie p := by
    rw [hBlie]
    apply Submodule.add_mem
    · exact (le_iSup (fun m : ℕ => principalGrade p m) 0 : _ ≤ _) ht
    · exact (le_iSup (fun m : ℕ => principalGrade p m) 1 : _ ≤ _) hn
  have hle := regularCentralizerBorel p hchar _ hB.1 _ i' hrep' hdim' hsum
  have hJ := Lie.jordanCentralizer t n (isSemisimple_of_mem_principalGrade_zero p t ht)
    (isNilpotent_of_mem_principalUnipotentLie p n hnU) htn
  have hw : t ∈ weightSpace p.inclusion 0 := by
    rwa [← principalGrade_zero_eq_weightSpace]
  intro g hg
  have hgB : g ∈ (Dynamic.parabolic p.positiveGm).carrier _ := by
    rw [← (Dynamic.Affine.isRepresentedBy_parabolicHom p.positiveGm).2]
    exact hle _ hg
  rw [hJ] at hg ⊢
  exact partialCentralizerPaths_of jointCentralizerContraction partialPrincipalTorus
    simpleRootKernelPaths p S t ht hw g hgB hg.1 hg.2

end Langlands.Ngo

#print axioms Langlands.Ngo.regularCentralizerPaths
