import Langlands.Geometry.Perverse.SupportDimensionProof
import Langlands.Geometry.Perverse.IntegralSupportProof
import Langlands.Geometry.Perverse.ImmersionSupportProof

/-! # Finitely many points of equality in the perverse support bound -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {X Y : Scheme.{u}} {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Points at which the stalks do not satisfy the upper bound in degree `-1`. -/
def criticalSupport (A : Db ℓ Y) : Set Y :=
  {y | ∃ i : ℤ, ¬ IsZero ((stalk ℓ Y y i).obj A) ∧
    ¬ (i ≤ -1 ∧ topologicalKrullDim (closure ({y} : Set Y)) ≤ ((-1 - i).toNat : ℕ∞))}

private lemma finite_maximal [TopologicalSpace.NoetherianSpace Y]
    (S : Set Y) (hS : IsConstructible S) :
    {y ∈ S | ∀ z ∈ S, z ⤳ y → y = z}.Finite := by
  let C := closure S
  have : QuasiSober C := isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober
  have hf : (genericPoints C).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  apply (hf.image (Subtype.val : C → Y)).subset
  rintro y ⟨hy, hmax⟩
  let x : C := ⟨y, subset_closure hy⟩
  let D : irreducibleComponents C :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let g := genericPoints.ofComponent D
  have hxy : g.val.val ⤳ y :=
    ((genericPoints.isGenericPoint_ofComponent D).specializes
      (show x ∈ D.val from mem_irreducibleComponent)).map continuous_subtype_val
  obtain ⟨z, hz, hg⟩ := Set.mem_iUnion₂.mp
    (closure_subset_specializations hS (show g.val.val ∈ closure S from g.val.property))
  have hzg : z ⤳ g.val.val := specializes_iff_mem_closure.mpr hg
  have he := hmax z hz (hzg.trans hxy)
  exact ⟨g.val, g.property, (hxy.antisymm (he.symm ▸ hzg)).eq⟩

private lemma lower_on_specialization {y z : Y} (hy : z ⤳ y) (hne : y ≠ z) (i : ℤ)
    (hi : i ≤ 0)
    (hd : topologicalKrullDim (closure ({z} : Set Y)) ≤ ((0 - i).toNat : ℕ∞)) :
    i ≤ -1 ∧ topologicalKrullDim (closure ({y} : Set Y)) ≤ ((-1 - i).toNat : ℕ∞) := by
  rw [topologicalKrullDim_closure_singleton] at hd ⊢
  have hlt : y < z := by
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact ⟨hy, fun h ↦ hne (h.antisymm hy).eq⟩
  have ha := (Order.height_add_one_le hlt).trans (WithBot.coe_le_coe.mp hd)
  have hn : Order.height y ≠ ⊤ := by
    intro he
    rw [he, top_add] at ha
    exact ENat.natCast_ne_top _ (top_le_iff.mp ha)
  lift Order.height y to ℕ using hn with d hd'
  have hl : d + 1 ≤ (0 - i).toNat := by exact_mod_cast ha
  exact ⟨by omega, WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))⟩

private lemma constructible_nonzero (a : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (A : Db ℓ Y) (i : ℤ) :
    IsConstructible {y : Y | ¬ IsZero ((stalk ℓ Y y i).obj A)} := by
  have he : {y : Y | ¬ IsZero ((stalk ℓ Y y i).obj A)} =
      (stalkZeroLocus ℓ ((ordinary ℓ Y i).obj A))ᶜ := by
    ext y
    exact not_congr (isZero_fiber_iff ℓ Y y _ (ordinary_constructible ℓ A i))
  rw [he]
  have : LocallyOfFiniteType (Over.mk a).hom := ‹LocallyOfFiniteType a›
  have : QuasiCompact (Over.mk a).hom := ‹QuasiCompact a›
  exact (isConstructible_stalkZeroLocus (Over.mk a) (ordinary_constructible ℓ A i)).compl

/-- Only finitely many points can saturate the perverse bound, regardless
of whether the complex is simple or semisimple. -/
lemma finite_criticalSupport (a : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    {A : Db ℓ Y} (h : le ℓ Y 0 A) : (criticalSupport A).Finite := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨⟨m, n, hmn⟩, _⟩ := (ProEtale.mem_boundedConstructible_iff _ _).mp A.property
  refine ((Set.finite_Icc m n).biUnion fun i _ ↦
    finite_maximal _ (constructible_nonzero a A i)).subset ?_
  rintro y ⟨i, hi, hs⟩
  have hmn' : i ∈ Set.Icc m n := by
    by_contra hn
    exact hi ((fiber ℓ Y y).map_isZero (hmn i (by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
      exact hn)))
  refine Set.mem_iUnion₂.mpr ⟨i, hmn', hi, ?_⟩
  intro z hz hy
  by_contra hne
  exact hs (lower_on_specialization hy hne i (h z i hz).1 (h z i hz).2)

lemma le_of_avoids_criticalSupport (j : X ⟶ Y) [IsImmersion j] (A : Db ℓ Y)
    (h : ∀ x, j x ∉ criticalSupport A) : le ℓ X (-1) ((pull ℓ j).obj A) := by
  intro x i hi
  have hn := fun hz ↦ hi ((isZero_stalk_pull_iff ℓ j A x i).mp hz)
  obtain ⟨hb, hd⟩ := not_not.mp (fun hs ↦ h x ⟨i, hn, hs⟩)
  have hm : Set.MapsTo j.base {x} {j x} := by
    rintro _ rfl
    exact Set.mem_singleton _
  exact ⟨hb, (j.isEmbedding.isInducing.restrict (hm.closure j.continuous)).topologicalKrullDim_le.trans hd⟩

end Langlands.Geometry.Perverse.WeightAmplification
