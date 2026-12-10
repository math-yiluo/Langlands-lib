import Langlands.Cohomology.Weights.PowerTraces
import Langlands.Galois.CyclicRestrictionMultiplicity
import Langlands.Galois.FrobeniusDensity
import Langlands.LinearAlgebra.IsolatedTrace
import Langlands.Weil.Representation.Semisimplification
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # The continuous cohomology representation extracted by an isolating operator -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GaloisRepresentation

open Polynomial Langlands.Cohomology.Weights Langlands.Global

section Constructions

variable {F M : Type} [Field F] [Field M] [TopologicalSpace M] [IsTopologicalRing M]

/-- A continuous finite-dimensional Galois representation restricted to an invariant subspace. -/
def restrictStable (A : Objects F M) (S : Submodule M A.val)
    (hS : ∀ g, S ≤ S.comap (A.val.representation g)) : Objects F M := by
  let r : Representation M (Field.absoluteGaloisGroup F) S := {
    toFun g := (A.val.representation g).restrict (hS g)
    map_one' := by ext x; simp [LinearMap.restrict_apply]
    map_mul' g h := by ext x; simp [LinearMap.restrict_apply] }
  refine ⟨FiniteRepresentation.of r, ?_⟩
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let J : Module.End M A.val →ₗ[M] Module.End M S :=
    (LinearMap.llcomp M S A.val S p).comp (S.subtype.lcomp M A.val)
  have he (g : Field.absoluteGaloisGroup F) : r g = J (A.val.representation g) := by
    apply LinearMap.ext
    intro x
    change (A.val.representation g).restrict (hS g) x = p (A.val.representation g x)
    exact (LinearMap.congr_fun hp ((A.val.representation g).restrict (hS g) x)).symm
  let : TopologicalSpace (Module.End M A.val) := moduleTopology M _
  let : TopologicalSpace (Module.End M S) := moduleTopology M _
  let : ContinuousAdd (Module.End M S) := IsModuleTopology.toContinuousAdd M _
  change Continuous r
  exact ((IsModuleTopology.continuous_of_linearMap J).comp A.property).congr (fun g => (he g).symm)

omit [IsTopologicalRing M] in
@[simp] theorem restrictStable_action (A : Objects F M) (S : Submodule M A.val)
    (hS : ∀ g, S ≤ S.comap (A.val.representation g)) (g : Field.absoluteGaloisGroup F) :
    (restrictStable A S hS).val.representation g = (A.val.representation g).restrict (hS g) :=
  rfl

/-- A finite family of continuous Galois representations acting componentwise. -/
def finiteProduct {I : Type} [Fintype I] (A : I → Objects F M) : Objects F M := by
  let V (i : I) : Type := (A i).val
  let J : (∀ i, Module.End M (V i)) →ₗ[M] Module.End M (∀ i, V i) := {
    toFun := LinearMap.piMap
    map_add' f g := by apply LinearMap.ext; intro x; rfl
    map_smul' c f := by apply LinearMap.ext; intro x; rfl }
  let r : Representation M (Field.absoluteGaloisGroup F) (∀ i, V i) := {
    toFun g := J (fun i => (A i).val.representation g)
    map_one' := by apply LinearMap.ext; intro x; funext i; simp [J, LinearMap.piMap]
    map_mul' g h := by apply LinearMap.ext; intro x; funext i; simp [J, LinearMap.piMap] }
  refine ⟨FiniteRepresentation.of r, ?_⟩
  let : ∀ i, TopologicalSpace (Module.End M (V i)) := fun _ => moduleTopology M _
  let : ∀ i, IsModuleTopology M (Module.End M (V i)) := fun _ => ⟨rfl⟩
  let : TopologicalSpace (Module.End M (∀ i, V i)) := moduleTopology M _
  let : ContinuousAdd (Module.End M (∀ i, V i)) := IsModuleTopology.toContinuousAdd M _
  change Continuous r
  exact (IsModuleTopology.continuous_of_linearMap J).comp
    (continuous_pi fun i => (A i).property)

omit [TopologicalSpace M] [IsTopologicalRing M] in
private theorem charpoly_piMap_fin : ∀ {d : ℕ} (V : Fin d → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module M (V i)] [∀ i, FiniteDimensional M (V i)]
    (f : ∀ i, Module.End M (V i)), (LinearMap.piMap f).charpoly = ∏ i, (f i).charpoly
  | 0, V, _, _, _, f => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton]
  | d + 1, V, _, _, _, f => by
    let e := Fin.consLinearEquiv M V
    have h : LinearMap.piMap f =
        e.conj ((f 0).prodMap (LinearMap.piMap fun i => f i.succ)) := by
      apply LinearMap.ext
      intro x
      rw [LinearEquiv.conj_apply_apply]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e, LinearMap.piMap]
      · simp [e, LinearMap.piMap, Fin.tail]
    rw [h, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, charpoly_piMap_fin,
      Fin.prod_univ_succ]

omit [IsTopologicalRing M] in
/-- The product of the characteristic polynomials on a finite graded family. -/
theorem characteristicPolynomial_finiteProduct {d : ℕ} (A : Fin d → Objects F M)
    (g : Field.absoluteGaloisGroup F) :
    characteristicPolynomial (finiteProduct A) g = ∏ i, characteristicPolynomial (A i) g := by
  exact charpoly_piMap_fin (fun i => (A i).val) (fun i => (A i).val.representation g)

/-- The subrepresentation of the generalized `1`-eigenspace of a commuting endomorphism. -/
def generalizedOneObjects (A : Objects F M) (T : Module.End M A.val)
    (hT : ∀ g, Commute T (A.val.representation g)) : Objects F M :=
  restrictStable A (T.maxGenEigenspace 1)
    (fun g => Module.End.mapsTo_maxGenEigenspace_of_comm (hT g) 1)

end Constructions

section PureTraces

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field M] [IsAlgClosed M] [TopologicalSpace M] [IsTopologicalRing M]
  {d N a : ℕ} (A : Fin (2 * d + 1) → Objects F M)
  (T : ∀ i, Module.End M (A i).val)
  (hT : ∀ i g, Commute (T i) ((A i).val.representation g))

/-- Copies of the generalized `1`-eigenspaces over all degrees of a finite cohomology family. -/
def isolatedCohomology (N : ℕ) : Objects F M :=
  finiteProduct (fun i => CyclicRestriction.diagonalObject (generalizedOneObjects (A i) (T i) (hT i)) N)

/-- Bounded isolation followed by weight separation gives the Euler polynomial at any place
where the ambient representations are unramified and the specified pure trace comparison holds. -/
theorem isolatedCohomology_hasEulerPolynomialAt
    (hb : Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0})
    (e : M ≃+* ℂ) (j : K →+* ℂ) (v : FinitePlace F) (P : K[X]) (w : ℤ)
    (hN : 0 < N) (ha : 0 < a) (hP : P.Monic) (hP0 : P.eval 0 ≠ 0) (hdeg : 0 < P.natDegree)
    (hu : ∀ i, IsUnramifiedAt (A i) v)
    (hpure : ∀ i, ∀ z ∈ ((characteristicPolynomial (A i) (globalGeometricFrobenius v)).map
      e.toRingHom).roots, IsWeilNumber (residueCardinality v) ((i.val : ℤ) + w) z)
    (htrace : ∀ k : ℕ, 0 < k → ∀ m : ℕ,
      (∑ i, (A i).val.rank) < m → m ≤ 2 * (∑ i, (A i).val.rank) + 1 →
      (N : ℂ) * e (∑ i, (-1 : M) ^ i.val * LinearMap.trace M (A i).val
        ((T i) ^ m * ((A i).val.representation (globalGeometricFrobenius v)) ^ k)) =
      (-1 : ℂ) ^ d * (a : ℂ) * rootPowerSum (P.map j) k) :
    HasEulerPolynomialAt (isolatedCohomology A T hT N) v
      (((P ^ a).map (e.symm.toRingHom.comp j)).reverse) := by
  classical
  let g := globalGeometricFrobenius v
  let B i := generalizedOneObjects (A i) (T i) (hT i)
  let H i := (characteristicPolynomial (B i) g).map e.toRingHom ^ N
  have hHm i : (H i).Monic := ((characteristicPolynomial_monic (B i) g).map _).pow _
  have hH0 i : (H i).eval 0 ≠ 0 := by
    rw [show H i = _ from rfl, eval_pow, eval_zero_map]
    exact pow_ne_zero _ ((map_ne_zero e.toRingHom).2 (by
      simpa only [← coeff_zero_eq_eval_zero] using characteristicPolynomial_coeff_zero_ne (B i) g))
  have hHp i z (hz : z ∈ (H i).roots) :
      IsWeilNumber (residueCardinality v) ((i.val : ℤ) + w) z := by
    apply hpure i z
    let h := Module.End.mapsTo_maxGenEigenspace_of_comm (hT i g) (1 : M)
    have hfactor := Langlands.FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ
      ((T i).maxGenEigenspace 1) ((A i).val.representation g) h
    have hz' := (Polynomial.mem_roots (hHm i).ne_zero).1 hz
    change ((characteristicPolynomial (B i) g).map e.toRingHom ^ N).eval z = 0 at hz'
    rw [eval_pow] at hz'
    apply (Polynomial.mem_roots ((characteristicPolynomial_monic (A i) g).map _).ne_zero).2
    change ((characteristicPolynomial (A i) g).map e.toRingHom).eval z = 0
    rw [characteristicPolynomial, hfactor, Polynomial.map_mul, eval_mul]
    have hzero : ((characteristicPolynomial (B i) g).map e.toRingHom).eval z = 0 := by
      by_contra hn
      exact pow_ne_zero N hn hz'
    exact mul_eq_zero_of_left hzero _
  let b : ℤ := (-1 : ℤ) ^ d * (a : ℤ)
  have hbabs : b.natAbs = a := by simp [b, Int.natAbs_mul]
  have hbne : b ≠ 0 := fun h => ha.ne' (hbabs ▸ by simp [h])
  have hpow (k : ℕ) (hk : 1 ≤ k) :
      ∑ i, (-1 : ℂ) ^ i.val * rootPowerSum (H i) k =
        (b : ℂ) * rootPowerSum (P.map j) k := by
    let Ψ i := ((A i).val.representation g) ^ k
    let hc i := (hT i g).pow_right k
    let c := e.symm ((-1 : ℂ) ^ d * (a : ℂ) * rootPowerSum (P.map j) k)
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hiso := hb M (2 * d + 1) (fun i => (A i).val) T Ψ hc
      {1} (fun _ => c / (N : M)) (by simp) (by
        intro m hm hm'
        apply e.injective
        simp only [Finset.sum_singleton, one_pow, mul_one, map_div₀, map_natCast]
        apply (eq_div_iff hNc).2
        rw [mul_comm, show e c = _ from e.apply_symm_apply _]
        apply htrace k hk m hm
        change m ≤ 2 * (∑ i, Module.finrank M (A i).val) + 1
        simpa using hm')
      1 one_ne_zero
    have hsum := congrArg e (hiso.1 (Finset.mem_singleton_self _))
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_div₀, map_natCast,
      c, e.apply_symm_apply] at hsum
    have hpowRestrict (i : Fin (2 * d + 1)) :
        (Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) 1) =
          ((B i).val.representation g) ^ k := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      calc
        (Ψ i) x.val = (A i).val.representation (g ^ k) x.val :=
          LinearMap.congr_fun (map_pow (A i).val.representation g k).symm x.val
        _ = ((B i).val.representation (g ^ k) x).val := rfl
        _ = (((B i).val.representation g ^ k) x).val :=
          congrArg Subtype.val (LinearMap.congr_fun (map_pow (B i).val.representation g k) x)
    simp_rw [hpowRestrict] at hsum
    have hroot (i : Fin (2 * d + 1)) :
        e (LinearMap.trace M (B i).val ((B i).val.representation g ^ k)) =
          rootPowerSum ((characteristicPolynomial (B i) g).map e.toRingHom) k :=
      complexPowerTrace_eq_rootPowerSum e.toRingHom ((B i).val.representation g)
        ((Group.isUnit g).map (B i).val.representation) k
    have hroots : ∑ i, (-1 : ℂ) ^ i.val *
          rootPowerSum ((characteristicPolynomial (B i) g).map e.toRingHom) k =
        ((-1 : ℂ) ^ d * (a : ℂ) * rootPowerSum (P.map j) k) / (N : ℂ) := by
      calc
        _ = ∑ i, (-1 : ℂ) ^ i.val *
            e (LinearMap.trace M (B i).val ((B i).val.representation g ^ k)) :=
          Finset.sum_congr rfl fun i _ => congrArg (fun x => (-1 : ℂ) ^ i.val * x) (hroot i).symm
        _ = _ := hsum
    calc
      _ = (∑ i, (-1 : ℂ) ^ i.val *
          rootPowerSum ((characteristicPolynomial (B i) g).map e.toRingHom) k) * (N : ℂ) := by
        simp only [H, rootPowerSum_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hroots, div_mul_cancel₀ _ hNc]; simp [b]
  have halternating := alternatingPolynomial_eq_zpow_of_eventual_powerSums hHm hH0
    (hP.map j) (by rwa [eval_zero_map, map_ne_zero_iff j j.injective]) hpow
  obtain ⟨Q, hQ, -⟩ := (weightSeparationStatement K j d (residueCardinality v) w b P H
    (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    hP hdeg (fun i => ⟨hHm i, hHp i⟩) halternating).2 hbne
  have hchar : (characteristicPolynomial (isolatedCohomology A T hT N) g).map e.toRingHom =
      (P.map j) ^ a := by
    simp only [isolatedCohomology, characteristicPolynomial_finiteProduct,
      CyclicRestriction.characteristicPolynomial_diagonalObject, Polynomial.map_prod, Polynomial.map_pow]
    change (∏ i, H i) = _
    calc
      (∏ i, H i) = ∏ i, (Q i).map j ^ a :=
        Finset.prod_congr rfl fun i _ => by rw [← hbabs, (hQ.2 i).2.1]
      _ = (P.map j) ^ a := by rw [Finset.prod_pow, ← Polynomial.map_prod, hQ.1]
  have hchar' : characteristicPolynomial (isolatedCohomology A T hT N) g =
      (P ^ a).map (e.symm.toRingHom.comp j) := by
    apply Polynomial.map_injective e.toRingHom e.injective
    have he : e.toRingHom.comp (e.symm.toRingHom.comp j) = j :=
      RingHom.ext fun x => e.apply_symm_apply (j x)
    exact hchar.trans (by rw [Polynomial.map_map, he, Polynomial.map_pow])
  apply hasEulerPolynomialAt_iff.mpr
  refine ⟨?_, congrArg Polynomial.reverse hchar'⟩
  intro t
  apply LinearMap.ext
  intro x
  funext i k
  apply Subtype.ext
  exact LinearMap.congr_fun (hu i t) (x i k).val

end PureTraces

end Langlands.GaloisRepresentation
