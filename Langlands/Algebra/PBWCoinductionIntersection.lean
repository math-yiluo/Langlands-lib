import Langlands.Algebra.PBWCoinductionRestriction
import Langlands.Algebra.EnvelopingMapInjective

/-!
# Coinduction along intersecting Lie subalgebras

If two Lie subalgebras span the ambient vector space, a vector-space
complement to their intersection in the second subalgebra gives a common
PBW complement for the two spaces of coinduced maps.
-/

namespace Langlands.Algebra.UniversalEnveloping

universe u v w

variable {k : Type u} [Field k] {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]
  {E : Type w} [AddCommGroup E] [Module k E]

variable (Q K : LieSubalgebra k 𝔤)

private theorem intersectionSquare :
    Q.incl.comp (LieSubalgebra.inclusion (inf_le_left : Q ⊓ K ≤ Q)) =
      K.incl.comp (LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K)) :=
  LieHom.ext fun _ => rfl

private theorem range_intersection_inclusion :
    LinearMap.range (LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K)).toLinearMap =
      Q.toSubmodule.comap K.incl.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2.1
  · intro hx
    exact ⟨⟨x.1, hx, x.2⟩, rfl⟩

private theorem isCompl_map_of_span
    (hSpan : Q.toSubmodule ⊔ K.toSubmodule = ⊤)
    {W : Submodule k K} (hW : IsCompl (Q.toSubmodule.comap K.incl.toLinearMap) W) :
    IsCompl Q.toSubmodule (W.map K.incl.toLinearMap) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, hy, rfl⟩
    have hzero := Submodule.disjoint_def.mp hW.disjoint y hx hy
    change (y : 𝔤) = 0
    exact congrArg Subtype.val hzero
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx : x ∈ Q.toSubmodule ⊔ K.toSubmodule := hSpan.symm ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hz' : (⟨z, hz⟩ : K) ∈ Q.toSubmodule.comap K.incl.toLinearMap ⊔ W :=
      hW.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, t, ht, he⟩ := Submodule.mem_sup.mp hz'
    have hzt : (w : 𝔤) + (t : 𝔤) = z := congrArg Subtype.val he
    rw [← hzt, ← add_assoc]
    exact Submodule.add_mem_sup (Q.toSubmodule.add_mem hy hw) ⟨t, ht, rfl⟩

/-- Restriction to a Lie subalgebra, with covariance along the intersection. -/
def restrictToIntersection (ρ : UniversalEnvelopingAlgebra k Q →ₐ[k] Module.End k E) :
    leftEquivariantMaps Q.incl ρ →ₗ[k]
      leftEquivariantMaps (LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K))
        (ρ.comp (LieEnvelopingEquiv.map (LieSubalgebra.inclusion (inf_le_left : Q ⊓ K ≤ Q)))) :=
  restrictLeftEquivariant (intersectionSquare Q K) ρ

@[simp]
theorem restrictToIntersection_apply (ρ : UniversalEnvelopingAlgebra k Q →ₐ[k] Module.End k E)
    (f : leftEquivariantMaps Q.incl ρ) (x : UniversalEnvelopingAlgebra k K) :
    (restrictToIntersection Q K ρ f).val x = f.val (LieEnvelopingEquiv.map K.incl x) :=
  rfl

/-- Restriction is a bijection for Lie subalgebras whose vector-space sum
is the full finite-dimensional Lie algebra. -/
def PBWCoinductionIntersectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (𝔤 : Type v) [LieRing 𝔤] [LieAlgebra k 𝔤]
    [FiniteDimensional k 𝔤] (E : Type w) [AddCommGroup E] [Module k E]
    (Q K : LieSubalgebra k 𝔤) (ρ : UniversalEnvelopingAlgebra k Q →ₐ[k] Module.End k E),
    Q.toSubmodule ⊔ K.toSubmodule = ⊤ → Function.Bijective (restrictToIntersection Q K ρ)

theorem pbwCoinductionIntersection : PBWCoinductionIntersectionStatement.{u, v, w} := by
  classical
  intro k _ 𝔤 _ _ _ E _ _ Q K ρ hSpan
  let a := LieSubalgebra.inclusion (inf_le_left : Q ⊓ K ≤ Q)
  let b := LieSubalgebra.inclusion (inf_le_right : Q ⊓ K ≤ K)
  have hb : Function.Injective b := fun _ _ h =>
    Subtype.ext (congrArg (fun x : K => (x : 𝔤)) h)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range b.toLinearMap)
  let c (p : Fin (Module.finrank k W)) : K := (Module.finBasis k W p).val
  let b𝔩 := Module.finBasis k ↥(Q ⊓ K)
  let b𝔨 := extendedBasis b𝔩 b hb W hW
  let hG := isCompl_map_of_span Q K hSpan (range_intersection_inclusion Q K ▸ hW)
  let bW := (Module.finBasis k W).map
    (Submodule.equivMapOfInjective K.incl.toLinearMap Subtype.val_injective W)
  let b𝔤 := (((Module.finBasis k Q).prod bW).map
    (Submodule.prodEquivOfIsCompl Q.toSubmodule _ hG)).reindex finSumFinEquiv
  refine pbwCoinductionRestriction k ↥(Q ⊓ K) Q K 𝔤 E a b Q.incl K.incl
    (intersectionSquare Q K) _ _ _ b𝔩 (Module.finBasis k Q)
    c b𝔨 b𝔤 (extendedBasis_castAdd _ b hb W hW) ?_ ?_ ?_ ρ
  · intro p
    simp only [b𝔨, extendedBasis, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
    exact zero_add (c p)
  · intro p
    simp only [b𝔤, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
    exact add_zero (Q.incl (Module.finBasis k Q p))
  · intro p
    simp only [b𝔤, bW, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
    exact zero_add (K.incl (c p))

#check PBWCoinductionIntersectionStatement

end Langlands.Algebra.UniversalEnveloping
