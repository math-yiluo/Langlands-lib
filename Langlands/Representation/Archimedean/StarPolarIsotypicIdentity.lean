import Langlands.Group.StarPolarCompactCyclic
import Langlands.Representation.Archimedean.IsotypicIdentityTransfer
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Isotypic polynomial identities for groups embedded as star-polar matrix groups

Let `G` be a topological group and `ρ : G →* Matrix ι ι ℂ` a topological embedding whose range
is a star-closed polar group of matrices (`Langlands.Group.StarPolarCyclic.IsStarPolar`). Let
`K = ρ⁻¹(U(ι))` be the preimage of the unitary group. Then `K` is compact and
`Langlands.Analysis.HasIsotypicPolynomialIdentities μ K` holds for every measure `μ` on `G`
(`hasIsotypicPolynomialIdentities_of_isStarPolar`).

The test representations are the Kronecker powers `σ_d(g) = (ρ(g) ⊕ conj ρ(g))^{⊗ d}`
(`Langlands.Group.StarPolarCyclic.testOp`). Their images are stable under adjoints because the range
of `ρ` is stable under conjugate transpose, every invariant subspace contains a `K`-cyclic vector
spanning an invariant subspace (`Langlands.Group.StarPolarCyclic.cyclicClaim`), and their matrix
entries span a unital star algebra of functions separating points, hence dense on compact sets
by the Stone–Weierstrass theorem. These are the inputs of
`Langlands.Archimedean.hasIsotypicPolynomialIdentities_of_tests`.
-/

noncomputable section

open MeasureTheory Matrix
open Langlands.Group.StarPolarCyclic

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE

section Coefficients

variable {G : Type*} [TopologicalSpace G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : G → Matrix ι ι ℂ) (hρ : Continuous ρ)

omit [Fintype ι] [DecidableEq ι] in
include hρ in
theorem continuous_doubled_apply (a b : ι ⊕ ι) : Continuous fun g => doubled (ρ g) a b := by
  cases a <;> cases b
  · exact hρ.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_conj.comp (hρ.matrix_elem _ _)

omit [Fintype ι] [DecidableEq ι] in
include hρ in
theorem continuous_testMatrix_apply (d : ℕ) (I J : Fin d → ι ⊕ ι) :
    Continuous fun g => testMatrix d (ρ g) I J := by
  simp only [testMatrix_apply]
  exact continuous_finsetProd _ fun t _ => continuous_doubled_apply ρ hρ (I t) (J t)

variable (S : Set G)

/-- An entry of a Kronecker test matrix of `ρ`, restricted to a set `S`. -/
def testCoefficient (d : ℕ) (I J : Fin d → ι ⊕ ι) : C(S, ℂ) where
  toFun g := testMatrix d (ρ g.val) I J
  continuous_toFun := (continuous_testMatrix_apply ρ hρ d I J).comp continuous_subtype_val

private def testCoefficientSet : Set C(S, ℂ) :=
  Set.range fun z : Σ d : ℕ, (Fin d → ι ⊕ ι) × (Fin d → ι ⊕ ι) =>
    testCoefficient ρ hρ S z.1 z.2.1 z.2.2

omit [Fintype ι] [DecidableEq ι] in
private theorem testCoefficient_mul (d e : ℕ) (I J : Fin d → ι ⊕ ι) (I' J' : Fin e → ι ⊕ ι) :
    testCoefficient ρ hρ S d I J * testCoefficient ρ hρ S e I' J' =
      testCoefficient ρ hρ S (d + e) (Fin.append I I') (Fin.append J J') := by
  ext x
  change (∏ a : Fin d, doubled (ρ x.val) (I a) (J a)) *
    (∏ a : Fin e, doubled (ρ x.val) (I' a) (J' a)) =
    ∏ a : Fin (d + e), doubled (ρ x.val) (Fin.append I I' a) (Fin.append J J' a)
  rw [Fin.prod_univ_add]
  simp

private def swapSummands : ι ⊕ ι → ι ⊕ ι := Sum.elim Sum.inr Sum.inl

omit [Fintype ι] [DecidableEq ι] in
private theorem doubled_swapSummands (X : Matrix ι ι ℂ) (a b : ι ⊕ ι) :
    doubled X (swapSummands a) (swapSummands b) = star (doubled X a b) := by
  cases a <;> cases b
  · rfl
  · exact (star_zero ℂ).symm
  · exact (star_zero ℂ).symm
  · exact (star_star _).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem testCoefficient_star (d : ℕ) (I J : Fin d → ι ⊕ ι) :
    star (testCoefficient ρ hρ S d I J) =
      testCoefficient ρ hρ S d (swapSummands ∘ I) (swapSummands ∘ J) := by
  ext x
  change star (∏ a : Fin d, doubled (ρ x.val) (I a) (J a)) =
    ∏ a : Fin d, doubled (ρ x.val) (swapSummands (I a)) (swapSummands (J a))
  rw [star_prod]
  simp only [doubled_swapSummands]

omit [Fintype ι] [DecidableEq ι] in
private theorem one_mem_testCoefficientSet : (1 : C(S, ℂ)) ∈ testCoefficientSet ρ hρ S := by
  let e : Fin 0 → ι ⊕ ι := Fin.elim0
  refine ⟨⟨0, e, e⟩, ?_⟩
  ext x
  change (∏ a : Fin 0, doubled (ρ x.val) (e a) (e a)) = 1
  simp

/-- The span of the Kronecker test matrix entries is a unital star algebra. -/
def testCoefficientAlgebra : StarSubalgebra ℂ C(S, ℂ) where
  carrier := Submodule.span ℂ (testCoefficientSet ρ hρ S)
  add_mem' := (Submodule.span ℂ (testCoefficientSet ρ hρ S)).add_mem
  zero_mem' := (Submodule.span ℂ (testCoefficientSet ρ hρ S)).zero_mem
  one_mem' := Submodule.subset_span (one_mem_testCoefficientSet ρ hρ S)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℂ (testCoefficientSet ρ hρ S)).smul_mem c
      (Submodule.subset_span (one_mem_testCoefficientSet ρ hρ S))
  mul_mem' := by
    intro f h hf hh
    let M := Submodule.span ℂ (testCoefficientSet ρ hρ S)
    apply Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ M) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hh
    · rintro _ _ ⟨⟨d, I, J⟩, rfl⟩ ⟨⟨e, I', J'⟩, rfl⟩
      rw [testCoefficient_mul]
      exact Submodule.subset_span ⟨⟨d + e, Fin.append I I', Fin.append J J'⟩, rfl⟩
    · intro y _
      rw [zero_mul]
      exact M.zero_mem
    · intro x _
      rw [mul_zero]
      exact M.zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact M.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [mul_add]
      exact M.add_mem hy hz
    · intro c x y _ _ h
      rw [smul_mul_assoc]
      exact M.smul_mem c h
    · intro c x y _ _ h
      rw [mul_smul_comm]
      exact M.smul_mem c h
  star_mem' := by
    intro f hf
    let M := Submodule.span ℂ (testCoefficientSet ρ hρ S)
    apply Submodule.span_induction (p := fun h _ => star h ∈ M) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨d, I, J⟩, rfl⟩
      rw [testCoefficient_star]
      exact Submodule.subset_span ⟨⟨d, swapSummands ∘ I, swapSummands ∘ J⟩, rfl⟩
    · rw [star_zero]
      exact M.zero_mem
    · intro x y _ _ hx hy
      rw [star_add]
      exact M.add_mem hx hy
    · intro c x _ hx
      rw [star_smul]
      exact M.smul_mem (star c) hx

omit [Fintype ι] [DecidableEq ι] in
theorem testCoefficientAlgebra_separatesPoints (hinj : Function.Injective ρ) :
    (testCoefficientAlgebra ρ hρ S).SeparatesPoints := by
  intro x y hxy
  have hne : ρ x.val ≠ ρ y.val := fun h => hxy (Subtype.ext (hinj h))
  obtain ⟨i, j, hij⟩ : ∃ i j, ρ x.val i j ≠ ρ y.val i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  let a : Fin 1 → ι ⊕ ι := fun _ => Sum.inl i
  let b : Fin 1 → ι ⊕ ι := fun _ => Sum.inl j
  refine ⟨testCoefficient ρ hρ S 1 a b,
    ⟨_, Submodule.subset_span (s := testCoefficientSet ρ hρ S) ⟨⟨1, a, b⟩, rfl⟩, rfl⟩, ?_⟩
  change (∏ k : Fin 1, doubled (ρ x.val) (a k) (b k)) ≠
    (∏ k : Fin 1, doubled (ρ y.val) (a k) (b k))
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  exact hij

omit [Fintype ι] [DecidableEq ι] in
/-- For injective `ρ`, a continuous linear functional on continuous functions on a compact set
vanishes if it kills every entry of every Kronecker test matrix. -/
theorem testCoefficient_detects_zero (hinj : Function.Injective ρ) (hS : IsCompact S)
    (L : C(S, ℂ) →ₗ[ℂ] ℂ) (hL : Continuous L)
    (h : ∀ (d : ℕ) (I J : Fin d → ι ⊕ ι), L (testCoefficient ρ hρ S d I J) = 0) :
    L = 0 := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let A := testCoefficientAlgebra ρ hρ S
  have hspan : Submodule.span ℂ (testCoefficientSet ρ hρ S) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨d, I, J⟩, rfl⟩; exact LinearMap.mem_ker.mpr (h d I J))
  have hclosed : IsClosed {x | L x = 0} := isClosed_eq hL continuous_const
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
    (testCoefficientAlgebra_separatesPoints ρ hρ S hinj)
  have hmem : closure (A : Set C(S, ℂ)) ⊆ {x | L x = 0} :=
    closure_minimal (fun _ hx => hspan hx) hclosed
  ext x
  apply hmem
  change x ∈ A.topologicalClosure
  rw [htop]
  trivial

end Coefficients

section Tests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Kronecker test operator as a monoid homomorphism. -/
def testOpHom (d : ℕ) :
    Matrix ι ι ℂ →* (EuclideanSpace ℂ (Fin d → ι ⊕ ι) →L[ℂ] EuclideanSpace ℂ (Fin d → ι ⊕ ι)) where
  toFun := testOp d
  map_one' := testOp_one d
  map_mul' := testOp_mul d

variable {G : Type*} [Group G] (ρ : G →* Matrix ι ι ℂ)

/-- The preimage of the unitary group under a matrix representation. -/
def unitaryPreimage : Subgroup G where
  carrier := {g | ρ g ∈ unitaryGroup ι ℂ}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one]
    exact one_mem _
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul]
    exact mul_mem ha hb
  inv_mem' {g} hg := by
    have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have he : ρ g⁻¹ = star (ρ g) :=
      calc ρ g⁻¹ = ρ g⁻¹ * (ρ g * star (ρ g)) := by rw [mem_unitaryGroup_iff.mp hg, mul_one]
        _ = star (ρ g) := by rw [← mul_assoc, h1, one_mul]
    simp only [Set.mem_ofPred_eq, he]
    exact Unitary.star_mem hg

theorem mem_unitaryPreimage {g : G} : g ∈ unitaryPreimage ρ ↔ ρ g ∈ unitaryGroup ι ℂ :=
  Iff.rfl

variable [TopologicalSpace G]

theorem continuous_testOpHom_comp (hρ : Continuous ρ) (d : ℕ) :
    Continuous fun z : G × EuclideanSpace ℂ (Fin d → ι ⊕ ι) =>
      (testOpHom d).comp ρ z.1 z.2 := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro I
  change Continuous (fun z : G × EuclideanSpace ℂ (Fin d → ι ⊕ ι) =>
    ∑ J, testMatrix d (ρ z.1) I J * z.2 J)
  exact continuous_finsetSum _ fun J _ =>
    ((continuous_testMatrix_apply ρ hρ d I J).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d → ι ⊕ ι => ℂ) J).comp continuous_snd)

/-- **Isotypic polynomial identities for star-polar matrix groups.** If `ρ : G →* Matrix ι ι ℂ`
is a topological embedding of a topological group with Borel σ-algebra whose range is a
star-closed polar group of matrices, then the preimage `K` of the unitary group is compact and
`HasIsotypicPolynomialIdentities μ K` holds for every measure `μ` on `G`. -/
theorem hasIsotypicPolynomialIdentities_of_isStarPolar
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (hρ : Topology.IsEmbedding ρ) (hS : IsStarPolar (Set.range ρ)) :
    IsCompact (unitaryPreimage ρ : Set G) ∧
      ∀ μ : Measure G, Langlands.Analysis.HasIsotypicPolynomialIdentities.{uE} μ
        (unitaryPreimage ρ) := by
  have : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  have : SecondCountableTopology G := hρ.secondCountableTopology
  have hK : IsCompact (unitaryPreimage ρ : Set G) := by
    rw [hρ.isCompact_iff]
    change IsCompact (ρ '' (ρ ⁻¹' (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))))
    rw [Set.image_preimage_eq_range_inter]
    exact hS.isCompact_inter_unitary
  refine ⟨hK, fun μ => ?_⟩
  let σ (d : ℕ) := (testOpHom (ι := ι) d).comp ρ
  have hσ (d : ℕ) : Continuous fun z : G × EuclideanSpace ℂ (Fin d → ι ⊕ ι) => σ d z.1 z.2 :=
    continuous_testOpHom_comp ρ hρ.continuous d
  refine hasIsotypicPolynomialIdentities_of_tests μ (unitaryPreimage ρ) hK σ hσ ?_ ?_ ?_
  · -- adjoints
    intro d g
    obtain ⟨g', hg'⟩ := hS.star_mem (Set.mem_range_self g)
    refine ⟨g', ?_⟩
    change testOp d (ρ g') = (testOp d (ρ g)).adjoint
    rw [hg', star_eq_conjTranspose, testOp_conjTranspose]
  · -- cyclic vectors
    intro d W hW0 hWinv
    obtain ⟨v, hvW, hv0, hv⟩ := cyclicClaim (Set.range ρ) hS d W hW0 (by
      rintro _ ⟨g, rfl⟩ w hw
      exact hWinv g w hw)
    refine ⟨v, hv0, ?_⟩
    intro U
    have hset : (fun k => testOp d k v) ''
        (Set.range ρ ∩ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) =
        Set.range fun k : unitaryPreimage ρ => σ d k.val v := by
      ext u
      constructor
      · rintro ⟨_, ⟨⟨g, rfl⟩, hg⟩, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨ρ k.val, ⟨Set.mem_range_self _, k.property⟩, rfl⟩
    have hU : ∀ g : G, σ d g v ∈ U := by
      intro g
      have := hv (ρ g) (Set.mem_range_self g)
      rwa [hset] at this
    refine ⟨?_, ?_, ?_⟩
    · have := hU 1
      rwa [map_one, one_apply_eq_self] at this
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hWinv k.val v hvW
    · intro g x hx
      have hle : U ≤ U.comap (σ d g : _ →ₗ[ℂ] _) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change σ d g (σ d k.val v) ∈ U
        rw [← mul_apply_eq_comp, ← map_mul]
        exact hU _
      exact hle hx
  · -- detection
    intro S hS' L hL h
    refine testCoefficient_detects_zero ρ hρ.continuous S hρ.injective hS' L hL fun d I J => ?_
    have he : testCoefficient ρ hρ.continuous S d I J =
        CompactAverageKernel.coefficient (σ d) (hσ d) S (EuclideanSpace.single J 1)
          (EuclideanSpace.proj I) := by
      ext g
      change testMatrix d (ρ g.val) I J =
        ∑ J', testMatrix d (ρ g.val) I J' * (EuclideanSpace.single J (1 : ℂ) : _) J'
      simp [PiLp.single_apply]
    rw [he]
    exact h d _ _

end Tests

end Langlands.Archimedean
