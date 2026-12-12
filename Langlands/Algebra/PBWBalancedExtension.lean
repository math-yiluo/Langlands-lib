import Langlands.Algebra.PBWCoinductionIntersection
import Langlands.Algebra.InducedAlgebraModule

/-!
# Extending maps out of an enveloping induced module

If `Q + K = 𝔤`, a map intertwining the coefficient actions along
`Q ∩ K` extends uniquely to a `U(Q)`-equivariant map out of
`U(𝔤) ⊗[U(K)] E`.
-/

open scoped TensorProduct

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

open InducedAlgebraModule

universe u v w z

/-- Intertwining along the intersection is sufficient for extending a map
from the generators of the `U(K)`-induced module. -/
def PBWBalancedExtensionStatement : Prop :=
  ∀ (k : Type u) [Field k] (𝔤 : Type v) [LieRing 𝔤] [LieAlgebra k 𝔤]
    [FiniteDimensional k 𝔤] (E : Type w) [AddCommGroup E] [Module k E]
    (F : Type z) [AddCommGroup F] [Module k F] (Q K : LieSubalgebra k 𝔤)
    (ρQ : UniversalEnvelopingAlgebra k Q →ₐ[k] Module.End k F)
    (ρK : UniversalEnvelopingAlgebra k K →ₐ[k] Module.End k E) (t : E →ₗ[k] F),
    Q.toSubmodule ⊔ K.toSubmodule = ⊤ →
    (∀ (l : UniversalEnvelopingAlgebra k ↥(Q ⊓ K)) (e : E),
      t (ρK (LieEnvelopingEquiv.map (LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K)) l) e) =
        ρQ (LieEnvelopingEquiv.map (LieSubalgebra.inclusion (inf_le_left : Q ⊓ K ≤ Q)) l) (t e)) →
    let i := LieEnvelopingEquiv.map K.incl
    let j := LieEnvelopingEquiv.map Q.incl
    ∃! f : Space i ρK →ₗ[k] F,
      (∀ (q : UniversalEnvelopingAlgebra k Q) (x : Space i ρK),
        f (action i ρK (j q) x) = ρQ q (f x)) ∧
      f.comp (generator i ρK) = t

theorem pbwBalancedExtension : PBWBalancedExtensionStatement.{u, v, w, z} := by
  intro k _ 𝔤 _ _ _ E _ _ F _ _ Q K ρQ ρK t hSpan ht i j
  let a := LieEnvelopingEquiv.map (LieSubalgebra.inclusion (inf_le_left : Q ⊓ K ≤ Q))
  let b := LieEnvelopingEquiv.map (LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K))
  let res := LinearEquiv.ofBijective (restrictToIntersection Q K ρQ)
    (pbwCoinductionIntersection k 𝔤 F Q K ρQ hSpan)
  let init : E →ₗ[k] leftEquivariantMaps
      (LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K)) (ρQ.comp a) :=
    { toFun e := ⟨t.comp ((LinearMap.applyₗ (R := k) e).comp ρK.toLinearMap), by
        intro l x
        change t (ρK (b l * x) e) = ρQ (a l) (t (ρK x e))
        rw [map_mul, Module.End.mul_apply]
        exact ht l (ρK x e)⟩
      map_add' x y := by
        apply Subtype.ext
        apply LinearMap.ext
        intro u
        change t (ρK u (x + y)) = t (ρK u x) + t (ρK u y)
        rw [map_add, map_add]
      map_smul' c x := by
        apply Subtype.ext
        apply LinearMap.ext
        intro u
        change t (ρK u (c • x)) = c • t (ρK u x)
        rw [map_smul, map_smul] }
  let extension : E →ₗ[k] leftEquivariantMaps Q.incl ρQ :=
    res.symm.toLinearMap.comp init
  have hExt (e : E) : restrictToIntersection Q K ρQ (extension e) = init e :=
    res.apply_symm_apply (init e)
  have hCompact (e : E) (u : UniversalEnvelopingAlgebra k K) :
      (extension e).val (i u) = t (ρK u e) :=
    LinearMap.congr_fun (congrArg Subtype.val (hExt e)) u
  have hBalance (x : UniversalEnvelopingAlgebra k 𝔤)
      (u : UniversalEnvelopingAlgebra k K) (e : E) :
      (extension e).val (x * i u) = (extension (ρK u e)).val x := by
    let shifted : leftEquivariantMaps Q.incl ρQ :=
      ⟨(extension e).val.comp (LinearMap.mulRight k (i u)), by
        intro q y
        change (extension e).val ((j q * y) * i u) = ρQ q ((extension e).val (y * i u))
        rw [mul_assoc, (extension e).property]⟩
    have h : shifted = extension (ρK u e) := by
      apply res.injective
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      change (extension e).val (i y * i u) = (extension (ρK u e)).val (i y)
      rw [← map_mul, hCompact, hCompact, map_mul, Module.End.mul_apply]
    exact LinearMap.congr_fun (congrArg Subtype.val h) x
  let tensorMap : UniversalEnvelopingAlgebra k 𝔤 ⊗[k] E →ₗ[k] F :=
    TensorProduct.lift (((leftEquivariantMaps Q.incl ρQ).subtype.comp extension).flip)
  have hTensor (x : UniversalEnvelopingAlgebra k 𝔤) (e : E) :
      tensorMap (x ⊗ₜ[k] e) = (extension e).val x := TensorProduct.lift.tmul x e
  have hKer : relations i ρK ≤ LinearMap.ker tensorMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, u, e, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hTensor, hTensor, hBalance, sub_self])
  let f := (relations i ρK).liftQ tensorMap hKer
  have hf (x : UniversalEnvelopingAlgebra k 𝔤) (e : E) :
      f (tensor i ρK x e) = (extension e).val x :=
    hTensor x e
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro q
    have hEq : f.comp (action i ρK (j q)) = (ρQ q).comp f := by
      apply InducedAlgebraModule.hom_ext
      intro x e
      change f (action i ρK (j q) (tensor i ρK x e)) = ρQ q (f (tensor i ρK x e))
      rw [action_tensor, hf, hf, (extension e).property]
    exact LinearMap.congr_fun hEq
  · apply LinearMap.ext
    intro e
    change f (tensor i ρK 1 e) = t e
    rw [hf, ← map_one i, hCompact, map_one, Module.End.one_apply]
  · rintro g ⟨hg, hGen⟩
    apply InducedAlgebraModule.hom_ext
    intro x e
    let G : leftEquivariantMaps Q.incl ρQ :=
      ⟨g.comp ((LinearMap.applyₗ (R := k) (generator i ρK e)).comp (action i ρK).toLinearMap),
        by
          intro q y
          change g (action i ρK (j q * y) (generator i ρK e)) =
            ρQ q (g (action i ρK y (generator i ρK e)))
          rw [map_mul, Module.End.mul_apply, hg]⟩
    have hG (y : UniversalEnvelopingAlgebra k 𝔤) : G.val y = g (tensor i ρK y e) := by
      change g (action i ρK y (generator i ρK e)) = _
      rw [action_generator]
    have h : G = extension e := by
      apply res.injective
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      change G.val (i y) = (extension e).val (i y)
      rw [hG, hCompact, ← one_mul (i y), balance, ← generator_apply]
      exact LinearMap.congr_fun hGen (ρK y e)
    rw [hf, ← h, hG]

#check PBWBalancedExtensionStatement

end Langlands.Algebra.UniversalEnveloping
