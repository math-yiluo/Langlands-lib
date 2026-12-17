import Langlands.Ngo.ChevalleyTorus
import Langlands.GroupScheme.Lie.GenericNoncentral
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.SelfCentralizing
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Lie.CocharacterTangent
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Dynamic.ConnectedProof

/-! # Dominance of conjugation on the toral Lie algebra -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "T" => p.torus.toGrp
local notation "R" => CommRingCat.of k

/-- The differential of the sum of the positive coroots avoids every root hyperplane. -/
theorem exists_regular (hc : GoodCharacteristic k p.base) :
    ∃ Y : lieKernel T k, ∀ a : p.rootIndex,
      (Lie.characterValue (p.rootDatum.root a) Y.val : DualNumber k).snd ≠ 0 := by
  let := Fintype.ofFinite p.rootIndex
  let := p.isReduced
  let := p.rootDatum.indexNeg
  refine ⟨Lie.cocharacterTangent (BasedBorelExponent.positiveCorootSum p.rootDatum p.base), ?_⟩
  intro a
  rw [Lie.characterValue_cocharacterTangent_snd, ← p.isRootDatum.1,
    BasedBorelExponent.pairing_root_positiveCorootSum, Ne, CharP.intCast_eq_zero_iff k (ringChar k)]
  have hn := p.base.height_ne_zero a
  have le (j : p.rootIndex) : (p.base.height j + 1).toNat ≤ coxeterBound p.base := by
    unfold coxeterBound
    exact Finset.le_sup (f := fun i => (p.base.height i + 1).toNat) (Finset.mem_univ j)
  have ha := le a
  have hb := le (-a)
  rw [p.base.height_reflectionPerm_self] at hb
  intro hd
  rcases hc with h|h
  · rw [h, Nat.cast_zero, zero_dvd_iff] at hd
    omega
  · have hl := Nat.le_of_dvd (show 0 < (2 * p.base.height a).natAbs by omega)
      (Int.natAbs_dvd_natAbs.mpr hd)
    omega

theorem discriminant_ne_zero (hc : GoodCharacteristic k p.base) :
    (rootDiscriminant k p.rootDatum).val ≠ 0 := by
  let := Fintype.ofFinite p.rootIndex
  obtain ⟨Y, hY⟩ := exists_regular p hc
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  intro h
  have hh := congrArg (e k Y) h
  rw [rootDiscriminant_val, map_prod, map_zero] at hh
  exact (Finset.prod_ne_zero_iff.mpr fun a _ => by rw [he k Y]; exact hY a) hh

section Coordinates

variable {d : ℕ} (c : Lie.FiniteCoordinates G d)

private theorem evaluation_eq_aeval {A : Type u} [CommRing A] [Algebra k A]
    (Z : Additive (lieKernel G A)) :
    Lie.evaluation G A Z = (MvPolynomial.aeval (c.equiv (.of R A) Z)).comp
      (Lie.evaluation G (MvPolynomial (Fin d) k)
        ((c.equiv (.of R (MvPolynomial (Fin d) k))).symm MvPolynomial.X)) := by
  let P := MvPolynomial (Fin d) k
  let Y := (c.equiv (.of R P)).symm MvPolynomial.X
  let f : P →ₐ[k] A := MvPolynomial.aeval (c.equiv (.of R A) Z)
  have hf : lieKernelMapLinear G f Y = Z := by
    apply (c.equiv (.of R A)).injective
    refine (c.naturality (CommAlgCat.ofHom f) Y).trans ?_
    change (fun i => f (c.equiv (.of R P) Y i)) = _
    have hY : c.equiv (.of R P) Y = MvPolynomial.X := LinearEquiv.apply_symm_apply _ _
    rw [hY]
    exact funext fun i => MvPolynomial.aeval_X _ _
  exact (congrArg (Lie.evaluation G A) hf.symm).trans (Lie.evaluation_naturality G f Y)

private theorem injective_of_lift {C P L : Type*} [CommRing C] [CommRing P] [CommRing L]
    [Algebra k C] [Algebra k P] [Algebra k L] {a : C →ₐ[k] P} {b : P →ₐ[k] C}
    {e : C →ₐ[k] L} {f : P →ₐ[k] L} (h : AlgHom.id k C = b.comp a)
    (he : e = f.comp a) (hf : Function.Injective f) : Function.Injective e := by
  rw [he]
  intro x y hxy
  have ha : a x = a y := hf hxy
  change AlgHom.id k C x = AlgHom.id k C y
  rw [h, AlgHom.comp_apply, AlgHom.comp_apply, ha]

private theorem evaluation_injective {L : Type u} [CommRing L] [Algebra k L]
    (X : Additive (lieKernel G L))
    (hX : AlgebraicIndependent k (c.equiv (.of R L) X)) :
    Function.Injective (Lie.evaluation G L X) := by
  have h := evaluation_eq_aeval c (Lie.universalVector G)
  have hu : Lie.evaluation G _ (Lie.universalVector G) = AlgHom.id k _ :=
    Equiv.apply_symm_apply _ _
  exact injective_of_lift (hu.symm.trans h) (evaluation_eq_aeval c X) hX

open scoped Matrix

private theorem full_range [LocallyOfFiniteType G.X.hom] [IsAffineHom p.torus.toGrp.X.hom]
    {m : ℕ} (B : Matrix (Fin d) (Fin m) k)
    (hB : ∀ z : Additive (lieKernel T k), c.equiv (.of R k) (Lie.targetMapLinear p.inclusion k z) ∈
      LinearMap.range B.mulVecLin) (Y : lieKernel T k)
    (hY : ∀ a : p.rootIndex, (Lie.characterValue (p.rootDatum.root a) Y.val : DualNumber k).snd ≠ 0) :
    LinearMap.range (Lie.adjointDifferentialFamily c (toralVector p Y)) ⊔
      LinearMap.range B.mulVecLin = ⊤ := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  apply top_unique
  rw [← Lie.iSup_weightCoordinates c p.inclusion p.isSplitTorus]
  refine iSup_le fun χ => ?_
  by_cases hbot : weightSpace p.inclusion χ = ⊥
  · simp only [Lie.weightCoordinates, hbot, Submodule.map_bot, bot_le]
  rintro _ ⟨X, hX, rfl⟩
  by_cases hχ : χ = 0
  · subst χ
    obtain ⟨Z, hZ⟩ := Lie.zeroWeightMap_surjective_of_selfCentralizing p.inclusion
      (maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
      ⟨X, hX⟩
    apply Submodule.mem_sup_right
    have h : Lie.targetMapLinear p.inclusion k Z = X := congrArg Subtype.val hZ
    rw [← h]
    exact hB Z
  · obtain ⟨a, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hχ, hbot⟩)
    apply Submodule.mem_sup_left
    refine ⟨(Lie.characterValue (p.rootDatum.root a) Y.val : DualNumber k).snd⁻¹ •
      c.equiv (.of R k) X, ?_⟩
    rw [map_smul, toralVector,
      Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace c p.inclusion hX Y,
      inv_smul_smul₀ (hY a)]
    rfl

private theorem linear_combination {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (F : V →ₗ[K] (Fin d → K)) (b : Fin m → V) (t : Fin m → K)
    (B : Matrix (Fin d) (Fin m) K) (hB : ∀ j i, F (b j) i = B i j) :
    F (∑ j, t j • b j) = B *ᵥ t := by
  simp only [map_sum, map_smul]
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

set_option backward.isDefEq.respectTransparency true in
private theorem generic_injective [LocallyOfFiniteType G.X.hom] :
    Function.Injective (Lie.evaluation G _ (Lie.genericLieElement c)) := by
  refine evaluation_injective c _ ?_
  rw [Lie.genericLieElement, LinearEquiv.apply_symm_apply]
  exact (algebraicIndependent_rationalFunctionFieldCoordinate k (ULift.{u} (Fin d))).comp
    ULift.up ULift.up_injective

include c in
private theorem dominance_of_basis [Smooth G.X.hom] [IrreducibleSpace G.X.left]
    [IsAffineHom p.torus.toGrp.X.hom] {m : ℕ} (b : Module.Basis (Fin m) k (Additive (lieKernel T k)))
    (hc : GoodCharacteristic k p.base) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (g : Lie.AffinePoints G L)
      (ξ : lieKernel T L), Function.Injective (Lie.evaluation G L (adjoint G L g (toralVector p ξ))) := by
  let B : Matrix (Fin d) (Fin m) k := Matrix.of fun i j =>
    c.equiv (.of R k) (Lie.targetMapLinear p.inclusion k (b j)) i
  have hB (z : Additive (lieKernel T k)) : B *ᵥ b.equivFun z =
      c.equiv (.of R k) (Lie.targetMapLinear p.inclusion k z) := by
    have h := linear_combination
      ((c.equiv (.of R k)).toLinearMap.comp (Lie.targetMapLinear p.inclusion k))
      b (b.equivFun z) B (fun _ _ => rfl)
    rw [b.sum_equivFun] at h
    exact h.symm
  obtain ⟨Y, hY⟩ := exists_regular p hc
  obtain ⟨L, hL, hA, φ, g, Z, -, ⟨t, ht⟩, hZ⟩ :=
    Lie.exists_adjoint_eq_genericLieElement c B (b.equivFun (Additive.ofMul Y)) (by
      rw [hB, LinearEquiv.symm_apply_apply]
      exact full_range p c B (fun z => ⟨b.equivFun z, hB z⟩) Y hY)
  let f := Algebra.ofId k L
  let v := ∑ j : Fin m, t j • lieKernelMapLinear T f (b j)
  have hz : toralVector p v.toMul = Z := by
    apply (c.equiv (.of R L)).injective
    rw [← ht]
    refine linear_combination
      ((c.equiv (.of R L)).toLinearMap.comp (Lie.targetMapLinear p.inclusion L))
      (fun j => lieKernelMapLinear T f (b j)) t (B.map (algebraMap k L)) ?_
    intro j i
    change c.equiv (.of R L) (toralVector p (lieKernelMap T f (b j).toMul)) i = _
    rw [← vector_map]
    exact congrFun (c.naturality (CommAlgCat.ofHom f) (toralVector p (b j).toMul)) i
  refine ⟨L, hL, hA, g, v.toMul, ?_⟩
  rw [hz, hZ]
  rw [show Lie.evaluation G L (lieKernelMapLinear G φ (Lie.genericLieElement c)) = _ from
    Lie.evaluation_naturality G φ (Lie.genericLieElement c)]
  exact φ.injective.comp (generic_injective c)

end Coordinates

/-- Conjugates of toral Lie elements include a point generic in the full Lie algebra. -/
theorem dominance (hc : GoodCharacteristic k p.base) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (g : Lie.AffinePoints G L)
      (ξ : lieKernel T L), Function.Injective (Lie.evaluation G L (adjoint G L g (toralVector p ξ))) := by
  let := p.isConnectedReductive.smooth
  let := p.isConnectedReductive.connectedSpace
  let := DynamicConnected.irreducibleSpace_of_smooth G
  let := p.isSplitTorus.isAffineHom
  let := p.isSplitTorus.smooth
  exact dominance_of_basis p (Lie.finiteCoordinates G) (Module.finBasis k _) hc

end Langlands.Ngo.Chevalley
