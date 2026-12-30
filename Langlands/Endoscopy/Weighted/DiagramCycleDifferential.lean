import Langlands.Endoscopy.Weighted.DiagramCycleSign
import Langlands.Endoscopy.Weighted.DiagramTwistedSupport
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # The differential of a pinned automorphism and its torus translate -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo.Local GaloisPointComparison
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 160000

variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  (C : DiagramRootCycle (datumOfPinning p)) (σ : p.Iso p)
  (hσ : ∀ x, C.θ.coweightEquiv.symm x = x ≫ σ.torusIso.hom)

include hσ in
theorem index_agree (i : p.rootIndex) : C.perm i = σ.indexEquiv i := by
  apply p.rootDatum.root.injective
  apply p.rootDatum.toPerfPair.injective
  ext y
  obtain ⟨z,rfl⟩ := C.θ.coweightEquiv.symm.surjective y
  change p.rootDatum.root' (C.perm i) (C.θ.coweightEquiv.symm z) =
    p.rootDatum.toLinearMap (p.rootDatum.root (σ.indexEquiv i)) (C.θ.coweightEquiv.symm z)
  refine (C.θ.root'_coweightEquiv i z).trans ?_
  change p.rootDatum.toLinearMap (p.rootDatum.root i) z = _
  rw [hσ,← σ.root_eq,p.isRootDatum.1]
  exact (latticePairing_congr σ.torusIso (p.rootDatum.root i) z).symm

/-- The differential with its pinned action on the indicated root datum. -/
def differential (hσ : ∀ x, C.θ.coweightEquiv.symm x = x ≫ σ.torusIso.hom) : PinnedAction p C where
  act := Lie.targetMapLinear σ.groupIso.hom K
  bracket := Lie.targetMapLinear_lie σ.groupIso.hom
  lines a v hv := by
    rw [C.index_agree σ hσ]
    refine ⟨?_,fun h => hv.2 (Lie.targetMapLinear_injective σ.groupIso.hom K
      (h.trans (map_zero _).symm))⟩
    rw [← σ.root_eq]
    exact lieKernelHomLinear_mem_weightSpace_of_transport _ _ σ.square _ hv.1
  pinned a ha := by
    rw [C.index_agree σ hσ,vector_simple p a ha,vector_simple p _ ((σ.simple_iff a).mp ha)]
    exact σ.rootVector_eq ⟨a,ha⟩

variable (u : rationalPoints p.torus.toGrp)

/-- The linear action of the pinned automorphism followed by inner conjugation. -/
def translated (σ : p.Iso p) (u : rationalPoints p.torus.toGrp) :
    Module.End K (Additive (lieKernel G K)) :=
  Lie.targetMapLinear (σ.groupIso.hom ≫ (G.innerIso (rationalPoints.map p.inclusion u)).hom) K

theorem inner_value {χ : characterLattice p.torus} {v : Additive (lieKernel G K)}
    (hv : v ∈ weightSpace p.inclusion χ) :
    Lie.targetMapLinear (G.innerIso (rationalPoints.map p.inclusion u)).hom K v =
      (Lie.characterValue χ (rationalCoeffEquiv K p.torus.toGrp u) : K) • v := by
  rw [Lie.targetMapLinear_innerIso]
  have hu : G.constantPoint (rationalPoints.map p.inclusion u) _ =
      rationalCoeffEquiv K p.torus.toGrp u ≫ p.inclusion.hom.hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left,rationalCoeffEquiv_left]
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ (u.left ≫ p.inclusion.hom.hom.left) = _
    simp
  have hid : lieKernelMapLinear G (Algebra.ofId K K) v = v := by
    change Additive.ofMul (lieKernelMap G (Algebra.ofId K K) v.toMul) = v
    have h : Algebra.ofId K K = AlgHom.id K K := Subsingleton.elim _ _
    rw [h,lieKernelMap_id]
    rfl
  rw [hu]
  have hh := hv K (rationalCoeffEquiv K p.torus.toGrp u)
  rwa [hid] at hh

include hσ in
theorem translated_apply {i : p.rootIndex} {v : Additive (lieKernel G K)} (hv : v ∈ line p i) :
    translated σ u v = (Lie.characterValue (p.rootDatum.root (C.perm i))
      (rationalCoeffEquiv K p.torus.toGrp u) : K) • (C.differential σ hσ).act v := by
  rw [translated,Lie.targetMapLinear_comp,LinearMap.comp_apply]
  exact inner_value u ((C.differential σ hσ).lines i v hv).1

/-- Character accumulated in `n` steps, with the torus acting after the pinning. -/
def orbitCharacter (i : p.rootIndex) (n : ℕ) : characterLattice p.torus :=
  ∑ k ∈ Finset.range n, p.rootDatum.root ((C.perm ^ (k+1)) i)

theorem orbitCharacter_apply (i : p.rootIndex) (x : cocharacterLattice p.torus) :
    latticePairing _ (C.orbitCharacter i (Function.minimalPeriod C.perm i)) x =
      diagramRootSum (D := datumOfPinning p) C.θ (Function.minimalPeriod C.perm i) i x := by
  let d := Function.minimalPeriod C.perm i
  have pair (k : ℕ) (j : p.rootIndex) :
      p.rootDatum.root' ((C.perm ^ k) j) ((diagramTwist (D := datumOfPinning p) C.θ ^ k) x) =
      p.rootDatum.root' j x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,LinearEquiv.mul_apply]
      exact (C.θ.root'_coweightEquiv _ _).trans ih
  rw [← p.isRootDatum.1,orbitCharacter,map_sum,LinearMap.sum_apply,diagramRootSum]
  rw [← Finset.sum_range_reflect (fun k => p.rootDatum.toLinearMap
    (p.rootDatum.root ((C.perm ^ (k+1)) i)) x)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < d := Finset.mem_range.mp hk
  have hh := pair k ((C.perm ^ (d-1-k+1)) i)
  rw [← Equiv.Perm.mul_apply,← pow_add,show k + (d-1-k+1) = d by omega,
    show (C.perm ^ d) i = i from Function.isPeriodicPt_minimalPeriod C.perm i] at hh
  exact hh.symm

include hσ in
theorem translated_power {i : p.rootIndex} {v : Additive (lieKernel G K)} (hv : v ∈ line p i)
    (n : ℕ) : (translated σ u ^ n) v = (Lie.characterValue (C.orbitCharacter i n)
      (rationalCoeffEquiv K p.torus.toGrp u) : K) • ((C.differential σ hσ).act ^ n) v := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,orbitCharacter,Finset.range_zero,Finset.sum_empty,
      IndependentWeightProduct.characterValue_zero,Units.val_one,one_smul]
  | succ n ih =>
    have hw := ((C.differential σ hσ).power n).lines i v hv
    rw [C.power_perm] at hw
    have hχ : C.orbitCharacter i (n+1) = C.orbitCharacter i n +
        p.rootDatum.root (C.perm ((C.perm ^ n) i)) := by
      rw [orbitCharacter,Finset.sum_range_succ,orbitCharacter,pow_succ' C.perm n,
        Equiv.Perm.mul_apply]
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,map_smul,hχ,
      IndependentWeightProduct.characterValue_add,Units.val_mul, mul_smul]
    exact congrArg (_ • ·) (C.translated_apply σ hσ u hw)

include hσ in
theorem translated_return [CharZero K] {i : p.rootIndex} {v : Additive (lieKernel G K)}
    (hv : v ∈ line p i) :
    (translated σ u ^ Function.minimalPeriod C.perm i) v =
      ((Lie.characterValue (C.orbitCharacter i (Function.minimalPeriod C.perm i))
        (rationalCoeffEquiv K p.torus.toGrp u) : K) * (if C.Double i then -1 else 1)) • v := by
  have := p.isConnectedReductive.smooth
  rw [C.translated_power σ hσ u hv,(C.differential σ hσ).first_return i hv.1,mul_smul]

end Langlands.Endoscopy.Weighted.DiagramRootCycle
