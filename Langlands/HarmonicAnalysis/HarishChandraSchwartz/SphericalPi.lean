import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Homeomorph.Lemmas

/-! # The spherical function `Ξ` of a finite product of groups

For finitely many groups `H i` with Iwasawa-type factorizations `H i = P i K i`, compact
`K i` and positive characters `δ i` of `P i` trivial on `P i ∩ K i`, the product group has the
factorization by the product subgroups and the product character, and its spherical function
`Ξ` (`xi`) is the product of the spherical functions of the factors.
-/

noncomputable section

open MeasureTheory Measure TopologicalSpace
open scoped NNReal

namespace Langlands.HarishChandraSchwartz

universe u v

section Algebra

variable {ι : Type v} [Fintype ι] {H : ι → Type u} [∀ i, Group (H i)]
  {P K : ∀ i, Subgroup (H i)}

omit [Fintype ι] in
/-- Factorwise factorizations `H i = P i K i` give the factorization of the product group by
the product subgroups. -/
theorem isIwasawaPair_pi (hPK : ∀ i, IsIwasawaPair (P i) (K i)) :
    IsIwasawaPair (Subgroup.pi Set.univ P) (Subgroup.pi Set.univ K) := by
  intro g
  choose p hp k hk hg using fun i => hPK i (g i)
  exact ⟨p, fun i _ => hp i, k, fun i _ => hk i, funext hg⟩

/-- The `i`-th coordinate of an element of a product subgroup. -/
def piSubgroupEval (P : ∀ i, Subgroup (H i)) (i : ι) : Subgroup.pi Set.univ P →* P i where
  toFun p := ⟨(p : ∀ i, H i) i, p.2 i (Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype ι] in
@[simp] theorem piSubgroupEval_apply (P : ∀ i, Subgroup (H i)) (i : ι)
    (p : Subgroup.pi Set.univ P) :
    ((piSubgroupEval P i p : P i) : H i) = (p : ∀ i, H i) i := rfl

/-- The product of characters of the factors, as a character of the product subgroup. -/
def piCharacter (δ : ∀ i, P i →* ℝ≥0ˣ) : Subgroup.pi Set.univ P →* ℝ≥0ˣ :=
  ∏ i, (δ i).comp (piSubgroupEval P i)

theorem piCharacter_apply (δ : ∀ i, P i →* ℝ≥0ˣ) (p : Subgroup.pi Set.univ P) :
    piCharacter δ p = ∏ i, δ i (piSubgroupEval P i p) := by
  simp only [piCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]

variable {δ : ∀ i, P i →* ℝ≥0ˣ}

/-- The product character is trivial on the intersection with the product compact subgroup
when every factor character is trivial on the corresponding intersection. -/
theorem piCharacter_eq_one (hδ : ∀ i (p : P i), (p : H i) ∈ K i → δ i p = 1)
    (p : Subgroup.pi Set.univ P) (hp : (p : ∀ i, H i) ∈ Subgroup.pi Set.univ K) :
    piCharacter δ p = 1 := by
  rw [piCharacter_apply]
  exact Finset.prod_eq_one fun i _ => hδ i _ (hp i (Set.mem_univ i))

variable {hPK : ∀ i, IsIwasawaPair (P i) (K i)}

/-- The Iwasawa weight of the product is the product of the Iwasawa weights of the factors. -/
theorem iwasawaWeight_pi (hδ : ∀ i (p : P i), (p : H i) ∈ K i → δ i p = 1) (g : ∀ i, H i) :
    iwasawaWeight (isIwasawaPair_pi hPK) (piCharacter δ) g =
      ∏ i, iwasawaWeight (hPK i) (δ i) (g i) := by
  choose p hp k hk hg using fun i => hPK i (g i)
  have hpP : p ∈ Subgroup.pi Set.univ P := fun i _ => hp i
  have hkK : k ∈ Subgroup.pi Set.univ K := fun i _ => hk i
  have hgpk : g = p * k := funext hg
  calc iwasawaWeight (isIwasawaPair_pi hPK) (piCharacter δ) g
      = iwasawaWeight (isIwasawaPair_pi hPK) (piCharacter δ) (p * k) := by rw [← hgpk]
    _ = NNReal.sqrt (piCharacter δ ⟨p, hpP⟩ : ℝ≥0) :=
        iwasawaWeight_mul (piCharacter_eq_one hδ) hpP hkK
    _ = ∏ i, (NNReal.sqrt (δ i ⟨p i, hp i⟩ : ℝ≥0) : ℝ) := by
        rw [piCharacter_apply, Units.coe_prod, ← NNReal.coe_prod]
        exact congrArg NNReal.toReal (map_prod NNReal.sqrtHom _ Finset.univ)
    _ = ∏ i, iwasawaWeight (hPK i) (δ i) (g i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hg i, iwasawaWeight_mul (hδ i) (hp i) (hk i)]

end Algebra

section Topology

variable {ι : Type v} [Fintype ι] {H : ι → Type u} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]

/-- A product subgroup is, as a topological group, the product of its factors. -/
def piSubgroupContinuousMulEquiv (K : ∀ i, Subgroup (H i)) :
    Subgroup.pi Set.univ K ≃ₜ* ∀ i, K i where
  toFun k i := piSubgroupEval K i k
  invFun k := ⟨fun i => (k i : H i), fun i _ => (k i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

omit [Fintype ι] [∀ i, IsTopologicalGroup (H i)] in
@[simp] theorem piSubgroupContinuousMulEquiv_symm_apply (K : ∀ i, Subgroup (H i))
    (k : ∀ i, K i) :
    (((piSubgroupContinuousMulEquiv K).symm k : Subgroup.pi Set.univ K) : ∀ i, H i) =
      fun i => (k i : H i) := rfl

omit [Fintype ι] [∀ i, IsTopologicalGroup (H i)] in
/-- Factorwise isomorphisms of topological groups give an isomorphism of the products. -/
def piContinuousMulEquiv {H' : ι → Type*} [∀ i, Group (H' i)] [∀ i, TopologicalSpace (H' i)]
    (e : ∀ i, H i ≃ₜ* H' i) : (∀ i, H i) ≃ₜ* ∀ i, H' i where
  toMulEquiv := MulEquiv.piCongrRight fun i => (e i).toMulEquiv
  continuous_toFun := continuous_pi fun i => (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (e i).symm.continuous.comp (continuous_apply i)

omit [Fintype ι] [∀ i, IsTopologicalGroup (H i)] in
@[simp] theorem piContinuousMulEquiv_apply {H' : ι → Type*} [∀ i, Group (H' i)]
    [∀ i, TopologicalSpace (H' i)] (e : ∀ i, H i ≃ₜ* H' i) (g : ∀ i, H i) (i : ι) :
    piContinuousMulEquiv e g i = e i (g i) := rfl

/-- A product of compact subgroups is compact. -/
instance compactSpace_piSubgroup (K : ∀ i, Subgroup (H i)) [∀ i, CompactSpace (K i)] :
    CompactSpace (Subgroup.pi Set.univ K) :=
  (piSubgroupContinuousMulEquiv K).toHomeomorph.symm.compactSpace

variable [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  [∀ i, SecondCountableTopology (H i)]
  {P K : ∀ i, Subgroup (H i)} [∀ i, CompactSpace (K i)]
  {hPK : ∀ i, IsIwasawaPair (P i) (K i)} {δ : ∀ i, P i →* ℝ≥0ˣ}

/-- **`Ξ` of a finite product**: the spherical function of the product group, for the product
subgroups and the product character, is the product of the spherical functions of the
factors. -/
theorem xi_pi (hδ : ∀ i (p : P i), (p : H i) ∈ K i → δ i p = 1) (g : ∀ i, H i) :
    xi (isIwasawaPair_pi hPK) (piCharacter δ) g = ∏ i, xi (hPK i) (δ i) (g i) := by
  have : ∀ i, SecondCountableTopology (K i) := fun i =>
    TopologicalSpace.Subtype.secondCountableTopology (K i : Set (H i))
  have : BorelSpace (∀ i, K i) := Pi.borelSpace
  let φ := piSubgroupContinuousMulEquiv K
  let ψ := φ.symm.toHomeomorph.toMeasurableEquiv
  have hψ : ∀ k, ((ψ k : Subgroup.pi Set.univ K) : ∀ i, H i) = fun i => (k i : H i) :=
    fun _ => rfl
  let ν : Measure (∀ i, K i) := Measure.pi fun i => normalizedHaar (K i)
  have hmap : ν.map ψ = normalizedHaar (Subgroup.pi Set.univ K) := by
    have : (ν.map φ.symm).IsHaarMeasure := φ.symm.isHaarMeasure_map ν
    have : (ν.map ψ).IsHaarMeasure := this
    have : IsProbabilityMeasure (ν.map ψ) :=
      (Measure.isProbabilityMeasure_map_iff ψ.measurable.aemeasurable).mpr inferInstance
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _
  unfold xi
  rw [← hmap, integral_map_equiv ψ]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)).trans
    (integral_fintype_prod_eq_prod
      (fun i (k : K i) => iwasawaWeight (hPK i) (δ i) ((k : H i) * g i)))
  rw [hψ]
  exact iwasawaWeight_pi hδ _

end Topology

end Langlands.HarishChandraSchwartz
