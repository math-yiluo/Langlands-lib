import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Lie.VectorMapProof
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.RelativeWeylGroupRestrictProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Mathlib.RingTheory.LocalProperties.Submodule

/-! # Toral restriction and Weyl conjugacy -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "T" => p.torus.toGrp
local notation "R" => CommRingCat.of k
local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "iT" => p.inclusion.hom.hom

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {ξ ζ : lieKernel p.torus.toGrp A} {x y : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}

/-- The test point corresponding to the identity on the toral coordinate ring. -/
theorem exists_universal : ∃ ξ : lieKernel T S, IsToralTangent ξ (AlgHom.id k S) := by
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, hξ⟩ := (e S).surjective (AlgHom.id k S)
  exact ⟨ξ, hξ ▸ he S ξ⟩

theorem tangent_map (hx : IsToralTangent ξ x) (f : A →ₐ[k] B) :
    IsToralTangent (lieKernelMap T f ξ) (f.comp x) := by
  obtain ⟨e, he, hn⟩ := toralTangent k p.torus p.isSplitTorus
  rw [← (he A ξ).unique hx, ← hn A B f ξ]
  exact he B _

theorem vector_map (ξ : lieKernel T A) (f : A →ₐ[k] B) :
    lieKernelMapLinear G f (toralVector p ξ) = toralVector p (lieKernelMap T f ξ) :=
  congrArg Additive.ofMul (lieKernelMap_target p.inclusion f ξ)

/-- The actual inclusion gives a unique algebra homomorphism on all functions. -/
theorem existsUnique_restriction : ∃! r, IsToralRestriction p r := by
  obtain ⟨v, hv⟩ := exists_universal p
  refine ⟨Lie.evaluation G S (toralVector p v), ?_, ?_⟩
  · intro A _ _ ξ x hx
    obtain ⟨e, he, hn⟩ := toralTangent k p.torus p.isSplitTorus
    have h : lieKernelMap T x v = ξ := by
      apply (e A).injective
      rw [hn S A x v, (he S v).unique hv, (he A ξ).unique hx, AlgHom.comp_id]
    rw [← h]
    refine (Lie.evaluation_naturality G x (toralVector p v)).symm.trans ?_
    exact congrArg (Lie.evaluation G A) (vector_map p v x)
  · intro r hr
    exact hr S v (AlgHom.id k S) hv

/-- The inverse representative acts on the toral vector by pullback of the Weyl
operator on functions. -/
theorem normalizer_action (n : normalizerPoints p.inclusion) (w : p.rootDatum.weylGroup)
    (hw : ∀ χ : characterLattice p.torus, w • χ = (normalizingAut p.inclusion n).inv ≫ χ)
    (hx : IsToralTangent ξ x) :
    ∃ ζ : lieKernel T A, IsToralTangent ζ (x.comp (toralAction k p.rootDatum w)) ∧
      adjoint G A (G.constantPoint n.val ((algSpec R).obj (op (CommAlgCat.of k A))))⁻¹
        (toralVector p ξ) = toralVector p ζ := by
  let σ := CommGroupScheme.groupHom (normalizingAut p.inclusion n).inv
  refine ⟨Lie.targetMap σ A ξ, ?_, ?_⟩
  · intro χ
    rw [AlgHom.comp_apply, toralAction_linear, hw, hx, Lie.characterValue_comp]
    rfl
  · apply Additive.toMul.injective
    apply Subtype.ext
    rw [adjoint_val, ← G.constantPoint_inv, Lie.constant, Lie.affineMap_apply,
      G.constantPoint_naturality]
    exact (isNormalizingPoint_normalizingAut p.inclusion n).inv.conj_comp _ ξ.val

/-- Realize the Weyl action on any toral point by an actual conjugation. -/
theorem weyl_action (w : p.rootDatum.weylGroup) (hx : IsToralTangent ξ x) :
    ∃ (g : Lie.AffinePoints G A) (ζ : lieKernel T A),
      IsToralTangent ζ (x.comp (toralAction k p.rootDatum w)) ∧
      adjoint G A g (toralVector p ξ) = toralVector p ζ := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have himage := (weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
  have hmem : RootPairing.Equiv.weightHom p.rootDatum w.val ∈ weylImage p.inclusion := by
    rw [himage]
    exact Subgroup.mem_map.mpr ⟨w.val, w.property, rfl⟩
  obtain ⟨n, hn⟩ := hmem
  exact ⟨_, normalizer_action p n w (fun χ => DFunLike.congr_fun hn.symm χ) hx⟩

/-- Restriction takes values in the Weyl invariants, in any characteristic. -/
theorem restriction_mem {r : Lie.functionAlgebra G →ₐ[k] S}
    (hr : IsToralRestriction p r) (f : adjointInvariants G) :
    r f.val ∈ toralInvariants k p.rootDatum := by
  intro w
  obtain ⟨v, hv⟩ := exists_universal p
  obtain ⟨g, ζ, hζ, ha⟩ := weyl_action p w hv
  change ((AlgHom.id k S).comp (toralAction k p.rootDatum w) |>.comp r) f.val =
    ((AlgHom.id k S).comp r) f.val
  rw [hr S ζ _ hζ, hr S v _ hv]
  change Lie.evaluation G S (toralVector p ζ) f.val = Lie.evaluation G S (toralVector p v) f.val
  rw [← ha]
  exact f.property _ _ _

end Langlands.Ngo.Chevalley
