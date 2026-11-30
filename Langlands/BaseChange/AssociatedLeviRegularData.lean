import Langlands.BaseChange.InducedCharacterFormulaStatement
import Langlands.BaseChange.TwistedCharacter.BruhatSupport
import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof

/-! # Regular character formula data for associated Levis -/

namespace Langlands.BaseChange

open GeneralLinear Geometric CuspidalSupport

universe u v

section Association

variable {K : Type u} [Field K] {n : ℕ} {B C : BlockShape n}
  {w : Equiv.Perm (Fin n)} (hw : ConjugatesLevi (F := K) B C w)

/-- Conjugating a Levi class system by the Weyl representative gives a class
system for the same ambient element in the associated Levi. -/
theorem IsLeviClassSystem.leviConjugation {γ : GeneralLinear n K} {k : ℕ}
    {m : Fin k → B.Levi K} (hm : IsLeviClassSystem B γ m) :
    IsLeviClassSystem C γ (fun j => leviConjugation B C w hw (m j)) := by
  let p := permutation n K w
  let e := CuspidalSupport.leviConjugation B C w hw
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx⟩ := hm.1 j
    refine ⟨x * p⁻¹, ?_⟩
    rw [leviConjugation_embedding, ← hx]
    change (x * p⁻¹)⁻¹ * γ * (x * p⁻¹) = p * (x⁻¹ * γ * x) * p⁻¹
    group
  · rintro j j' ⟨y, hy⟩
    refine hm.2.1 j j' ⟨e.symm y, e.injective ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using hy
  · rintro t ⟨x, hx⟩
    have ht : ∃ y : GeneralLinear n K, y⁻¹ * γ * y = B.leviEmbedding K (e.symm t) := by
      refine ⟨x * p, ?_⟩
      rw [leviConjugation_symm_embedding, ← hx]
      change (x * p)⁻¹ * γ * (x * p) = p⁻¹ * (x⁻¹ * γ * x) * p
      group
    obtain ⟨j, y, hy⟩ := hm.2.2 (e.symm t) ht
    refine ⟨j, e y, ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e hy

/-- Corresponding relative parabolic discriminants agree under permutation
conjugation. The reindexing equivalence descends to the Lie quotient and
intertwines its two adjoint actions. -/
theorem relativeParabolicDiscriminant_leviConjugation (m : B.Levi K) :
    relativeParabolicDiscriminant C K (leviConjugation B C w hw m) =
      relativeParabolicDiscriminant B K m := by
  let e := leviConjugation B C w hw
  let a := Matrix.reindexAlgEquiv K K w
  have hblocks (i j : Fin n) :
      B.coordinateBlock i = B.coordinateBlock j ↔
        C.coordinateBlock (w i) = C.coordinateBlock (w j) :=
    (TotalConjugatingCount.conjugatesLevi_iff B C w).mp hw i j
  have ha : (blockDiagonalLieSubmodule B K).map a.toLinearEquiv.toLinearMap =
      blockDiagonalLieSubmodule C K := by
    apply Submodule.ext
    intro Y
    constructor
    · intro hY
      obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hY
      rw [mem_blockDiagonalLieSubmodule] at hX ⊢
      intro i j hij
      change X (w.symm i) (w.symm j) = 0
      apply hX
      intro h
      exact hij (by simpa only [Equiv.apply_symm_apply] using (hblocks _ _).mp h)
    · intro hY
      refine Submodule.mem_map.mpr ⟨a.symm Y, ?_, a.apply_symm_apply Y⟩
      rw [mem_blockDiagonalLieSubmodule] at hY ⊢
      intro i j hij
      change Y (w i) (w j) = 0
      exact hY _ _ (fun h => hij ((hblocks i j).mpr h))
  let q := Submodule.Quotient.equiv (blockDiagonalLieSubmodule B K)
    (blockDiagonalLieSubmodule C K) a.toLinearEquiv ha
  have hlevi (t : B.Levi K) : a (B.leviEmbedding K t).val = (C.leviEmbedding K (e t)).val := by
    apply Matrix.ext
    intro i j
    change B.leviEmbedding K t (w.symm i) (w.symm j) = C.leviEmbedding K (e t) i j
    rw [leviConjugation_embedding, permutation_conjugate_entry, Equiv.Perm.coe_inv]
  have hadj (t : B.Levi K) (X : Matrix (Fin n) (Fin n) K) :
      a (linearAdjoint (B.leviEmbedding K t) X) =
        linearAdjoint (C.leviEmbedding K (e t)) (a X) := by
    change a ((B.leviEmbedding K t).val * (X * (B.leviEmbedding K t)⁻¹.val)) =
      (C.leviEmbedding K (e t)).val * (a X * (C.leviEmbedding K (e t))⁻¹.val)
    rw [map_mul, map_mul, hlevi, ← (B.leviEmbedding K).map_inv, hlevi,
      e.map_inv, (C.leviEmbedding K).map_inv]
  have hq (t : B.Levi K) (x : RelativeParabolicLieQuotient B K) :
      q (relativeParabolicAdjoint B K t x) = relativeParabolicAdjoint C K (e t) (q x) := by
    refine Submodule.Quotient.induction_on (blockDiagonalLieSubmodule B K) x ?_
    intro X
    exact congrArg Submodule.Quotient.mk (hadj t X)
  have hcomp :
      q.toLinearMap ∘ₗ (LinearMap.id - relativeParabolicAdjoint B K m⁻¹) ∘ₗ q.symm.toLinearMap =
        LinearMap.id - relativeParabolicAdjoint C K (e m)⁻¹ := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := q.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub, hq, e.map_inv]
  change LinearMap.det (LinearMap.id - relativeParabolicAdjoint C K (e m)⁻¹) =
    LinearMap.det (LinearMap.id - relativeParabolicAdjoint B K m⁻¹)
  rw [← hcomp, LinearMap.det_conj]

end Association

section Norm

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {n l : ℕ} {B C : BlockShape n} {w : Equiv.Perm (Fin n)}

private theorem baseChange_permutation (w : Equiv.Perm (Fin n)) :
    baseChange F E n (permutation n F w) = permutation n E w := by
  ext i j
  rw [baseChange_apply_apply, permutation_entry, permutation_entry]
  split <;> simp

omit [Algebra F E] in
/-- The condition that a Weyl representative conjugates two standard Levis
depends on the block partitions, so it transports between fields. -/
theorem conjugatesLevi_of_field
    (hw : ConjugatesLevi (F := E) B C w) : ConjugatesLevi (F := F) B C w :=
  (TotalConjugatingCount.conjugatesLevi_iff (F := F) B C w).mpr
    ((TotalConjugatingCount.conjugatesLevi_iff (F := E) B C w).mp hw)

/-- The Weyl transport of exact block norm data gives exact block norm data
in the associated Levi, with the same twisted ambient conjugacy class. -/
theorem exactNorm_leviConjugation (σ : E ≃ₐ[F] E) (hσ : σ ^ l = 1)
    (hwE : ConjugatesLevi (F := E) B C w) (hwF : ConjugatesLevi (F := F) B C w)
    {δ : GeneralLinear n E} {d : B.Levi E} {m : B.Levi F}
    (hd : ∃ x : GeneralLinear n E, x⁻¹ * δ * entrywiseAut σ n x = B.leviEmbedding E d)
    (hm : ∀ i, cyclicNorm σ l (d i) = baseChange F E (B.size i) (m i)) :
    (∃ x : GeneralLinear n E, x⁻¹ * δ * entrywiseAut σ n x =
      C.leviEmbedding E (leviConjugation B C w hwE d)) ∧
    ∀ i, cyclicNorm σ l (leviConjugation B C w hwE d i) =
      baseChange F E (C.size i) (leviConjugation B C w hwF m i) := by
  let p := permutation n E w
  have hp : entrywiseAut σ n p⁻¹ = p⁻¹ := by
    rw [map_inv, entrywiseAut_permutation]
  constructor
  · obtain ⟨x, hx⟩ := hd
    refine ⟨x * p⁻¹, ?_⟩
    rw [leviConjugation_embedding, ← hx, map_mul, hp]
    change (x * p⁻¹)⁻¹ * δ * (entrywiseAut σ n x * p⁻¹) =
      p * (x⁻¹ * δ * entrywiseAut σ n x) * p⁻¹
    group
  · have hn : cyclicNorm σ l (B.leviEmbedding E d) = baseChange F E n (B.leviEmbedding F m) := by
      rw [cyclicNorm_leviEmbedding, baseChange_leviEmbedding]
      exact congrArg (B.leviEmbedding E) (funext hm)
    have h : cyclicNorm σ l (C.leviEmbedding E (leviConjugation B C w hwE d)) =
        baseChange F E n (C.leviEmbedding F (leviConjugation B C w hwF m)) := by
      rw [leviConjugation_embedding, leviConjugation_embedding]
      change cyclicNorm σ l (p * B.leviEmbedding E d * p⁻¹) = _
      calc
        _ = cyclicNorm σ l (p⁻¹⁻¹ * B.leviEmbedding E d * entrywiseAut σ n p⁻¹) := by
          rw [inv_inv, hp]
        _ = _ := by
          rw [cyclicNorm_twistedConj, hσ, entrywiseAut_one_apply, inv_inv, hn,
            map_mul, map_mul, map_inv, baseChange_permutation]
    rw [cyclicNorm_leviEmbedding, baseChange_leviEmbedding] at h
    exact congrFun (C.leviEmbedding_injective E h)

end Norm

end Langlands.BaseChange
