import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsStatement
import Langlands.LocalFactor.CommonClosureIntermediateWeil
import Langlands.LocalFactor.Euler.CyclicBlockProof
import Langlands.LocalFactor.Inductive.LocalInductionAux
import Langlands.LocalFactor.UnramifiedDegree
import Langlands.LocalFactor.WeilDeligneCorrectionSubquotientProof
import Langlands.LocalFactor.WeilDeligneTransport
import Langlands.Weil.Representation.CoinductionDegreeCyclic
import Langlands.Weil.Representation.InductionDual

/-! # Spectral determinants of induced Weil–Deligne pairs -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open WeilDeligneRepresentation FiniteRepresentation.InductionDegree

universe u v

namespace PairInduction

section Algebra

variable {G : Type u} [Group G] {ν : G →* ℂˣ} (S : Subgroup G) [S.FiniteIndex]
  (A : WeilDeligneRepresentation.{0,u,v} ℂ S (ν.comp S.subtype))

set_option backward.isDefEq.respectTransparency false in
/-- Membership in the induced kernel is pointwise because every norm is a unit. -/
def kernelInduction : FiniteRepresentation.Equiv (induce S A).kernelRepresentation
    (FiniteRepresentation.induce S A.kernelRepresentation) where
  toLinearEquiv := {
    toFun := fun f => ⟨fun g => ⟨f.val.val g, by
      have he : (induce S A).monodromy f.val = 0 := f.property
      have hg := congrArg (fun x : induce S A => x.val g) he
      change (ν g : ℂ) • A.monodromy (f.val.val g) = 0 at hg
      exact (smul_eq_zero.mp hg).resolve_left (Units.ne_zero _)⟩,
      fun s g => Subtype.ext (f.val.property s g)⟩
    invFun := fun f => ⟨⟨fun g => (f.val g).val, fun s g =>
      congrArg Subtype.val (f.property s g)⟩, by
      apply Subtype.ext
      funext g
      change (ν g : ℂ) • A.monodromy (f.val g).val = 0
      rw [show A.monodromy (f.val g).val = 0 from (f.val g).property, smul_zero]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  isIntertwining' _ := rfl

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

set_option backward.isDefEq.respectTransparency false in
/-- The coset evaluation pairing takes the weighted negative transpose to
    the negative transpose of weighted monodromy. -/
def dualInduction : WeilDeligneRepresentation.Equiv (induce S (dual A)) (dual (induce S A)) where
  representationEquiv := FiniteRepresentation.induceDualEquiv S A.toFiniteRepresentation
  comm_monodromy := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change (∑ q : FiniteRepresentation.Induction.Cosets S,
      (ν q.out : ℂ) • (-(DFunLike.coe (F := Module.Dual ℂ A) (f.val q.out)) (A.monodromy (x.val q.out)))) =
      -(∑ q : FiniteRepresentation.Induction.Cosets S,
        (DFunLike.coe (F := Module.Dual ℂ A) (f.val q.out)) ((ν q.out : ℂ) • A.monodromy (x.val q.out)))
    simp only [map_smul, smul_neg, Finset.sum_neg_distrib]

end Algebra

section Degree

open FiniteRepresentation

variable {G : Type u} [Group G] (S : Subgroup G) [S.FiniteIndex]
  (d : G →* Multiplicative ℤ) (d' : S →* Multiplicative ℤ)
  (f : ℕ) (hf : 0 < f) (hd : ∀ x : S, intDegree d (S.subtype x) = (f : ℤ) * intDegree d' x)
  (Φ : G) (hΦ : intDegree d Φ = 1) (Ψ : S) (hΨ : intDegree d' Ψ = 1)

include hf hd hΦ hΨ in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The induced invariant Euler polynomial is expanded by the degree multiplier. -/
theorem ordinaryExpansion (V : FiniteRepresentation.{0,u,v} ℂ S) :
    eulerPolynomial ((invariants d.ker (FiniteRepresentation.induce S V)).representation Φ) =
      Polynomial.expand ℂ f (eulerPolynomial ((invariants d'.ker V).representation Ψ)) := by
  obtain _ | n := f
  · exact (lt_irrefl 0 hf).elim
  let e : (invariants d.ker (FiniteRepresentation.induce S V)) ≃ₗ[ℂ]
      (Fin (n+1) → Source d' V.representation) :=
    coordinates d d' S.subtype V.representation (n+1) (Nat.succ_pos n) hd Φ hΦ Ψ hΨ
  let T := cyclicOperator d d' S.subtype V.representation n hd Φ hΦ Ψ hΨ
  let F := (invariants d.ker (FiniteRepresentation.induce S V)).representation Φ
  let F' : Module.End ℂ (Source d' V.representation) := (invariants d'.ker V).representation Ψ
  let _ : FiniteDimensional ℂ (Source d' V.representation) := by
    change FiniteDimensional ℂ (invariants d'.ker V)
    infer_instance
  have hcyc := eulerPolynomial_cyclicBlock F' n T
    (cyclicOperator_zero d d' S.subtype V.representation n hd Φ hΦ Ψ hΨ)
    (cyclicOperator_succ d d' S.subtype V.representation n hd Φ hΦ Ψ hΨ)
  calc
    _ = eulerPolynomial (e.conj F) := (eulerPolynomial_conj e F).symm
    _ = _ := by
      rw [Polynomial.expand_eq_comp_X_pow]
      exact hcyc

variable {ν : G →* ℂˣ} (A : WeilDeligneRepresentation.{0,u,v} ℂ S (ν.comp S.subtype))

include hf hd hΦ hΨ in
set_option backward.isDefEq.respectTransparency false in
/-- Apply degree coordinates on the monodromy kernel. -/
theorem kernelExpansion :
    WeilDeligne.eulerPolynomial (WeilDeligneRepresentation.induce S A) d.ker Φ =
      Polynomial.expand ℂ f (WeilDeligne.eulerPolynomial A d'.ker Ψ) := by
  let e := invariantsEquiv d.ker (kernelInduction S A)
  have he := eulerPolynomial_conj e.toLinearEquiv
    ((invariants d.ker (WeilDeligneRepresentation.induce S A).kernelRepresentation).representation Φ)
  rw [Representation.Equiv.conj_apply_self Φ e] at he
  exact he.symm.trans (ordinaryExpansion S d d' f hf hd Φ hΦ Ψ hΨ A.kernelRepresentation)

include hf hd hΦ hΨ in
set_option backward.isDefEq.respectTransparency false in
/-- Cancel the kernel polynomial in the fixed-space factorization before evaluation. -/
theorem quotientExpansion :
    eulerPolynomial (WeilDeligne.quotientOperator (WeilDeligneRepresentation.induce S A) d.ker Φ) =
      Polynomial.expand ℂ f (eulerPolynomial (WeilDeligne.quotientOperator A d'.ker Ψ)) := by
  let B := WeilDeligneRepresentation.induce S A
  have hk := kernelExpansion S d d' f hf hd Φ hΦ Ψ hΨ A
  apply mul_left_cancel₀ (eulerPolynomial_ne_zero (WeilDeligne.kernelOperator B d.ker Φ))
  rw [← (wdCorrectionSubquotient ℂ G ν d.ker Φ B).1]
  change eulerPolynomial ((invariants d.ker (FiniteRepresentation.induce S
      A.toFiniteRepresentation)).representation Φ) = WeilDeligne.eulerPolynomial B d.ker Φ * _
  rw [ordinaryExpansion S d d' f hf hd Φ hΦ Ψ hΨ A.toFiniteRepresentation, hk, ← map_mul]
  exact congrArg (Polynomial.expand ℂ f) (wdCorrectionSubquotient ℂ S _ d'.ker Ψ A).1

end Degree

section Evaluation

variable {G : Type u} [Group G] {ν : G →* ℂˣ}

private theorem eulerLeading (V : FiniteRepresentation.{0,u,v} ℂ G) (g : G) :
    (eulerPolynomial (V.representation g)).leadingCoeff = LinearMap.det (-V.representation g) := by
  rw [Polynomial.leadingCoeff, eulerPolynomial_natDegree_representation, eulerPolynomial,
    Polynomial.coeff_reverse, LinearMap.charpoly_natDegree, FiniteRepresentation.rank,
    Polynomial.revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
    LinearMap.eval_charpoly, map_zero, zero_sub]

/-- The quotient correction is the highest term of the quotient Euler polynomial. -/
theorem correctionFormula (A : WeilDeligneRepresentation.{0,u,v} ℂ G ν)
    (I : Subgroup G) [I.Normal] (g : G) (z : ℂˣ) :
    let P := eulerPolynomial (WeilDeligne.quotientOperator A I g)
    (WeilDeligne.quotientCorrectionValue A I g z : ℂ) = P.leadingCoeff * (z : ℂ) ^ P.natDegree := by
  dsimp only [WeilDeligne.quotientOperator]
  rw [eulerLeading, eulerPolynomial_natDegree_representation,
    WeilDeligne.quotientCorrectionValue, Units.val_mul, Units.val_pow_eq_pow_val]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compare both denominators and the correction for compatible integer degrees. -/
theorem compare (S : Subgroup G) [S.FiniteIndex]
    (A : WeilDeligneRepresentation.{0,u,v} ℂ S (ν.comp S.subtype))
    (d : G →* Multiplicative ℤ) (d' : S →* Multiplicative ℤ)
    (f : ℕ) (hf : 0 < f) (hd : ∀ x : S, intDegree d (S.subtype x) = (f : ℤ) * intDegree d' x)
    (I : Subgroup G) [I.Normal] (hI : I = d.ker) (J : Subgroup S) [J.Normal] (hJ : J = d'.ker)
    (Φ : G) (hΦ : intDegree d Φ = 1) (Ψ : S) (hΨ : intDegree d' Ψ = 1)
    (z w : ℂˣ) (hz : (z : ℂ) ^ f = (w : ℂ)) :
    let B := induce S A
    (WeilDeligne.eulerPolynomial B I Φ).eval (z : ℂ) =
      (WeilDeligne.eulerPolynomial A J Ψ).eval (w : ℂ) ∧
    (WeilDeligne.eulerPolynomial (dual B) I Φ).eval (z : ℂ) =
      (WeilDeligne.eulerPolynomial (dual A) J Ψ).eval (w : ℂ) ∧
    WeilDeligne.quotientCorrectionValue B I Φ z = WeilDeligne.quotientCorrectionValue A J Ψ w := by
  subst I J
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [kernelExpansion S d d' f hf hd Φ hΦ Ψ hΨ A, Polynomial.expand_eval, hz]
  · rw [← WeilDeligne.eulerPolynomial_eq_of_equiv d.ker (dualInduction S A),
      kernelExpansion S d d' f hf hd Φ hΦ Ψ hΨ (dual A), Polynomial.expand_eval, hz]
  · apply Units.ext
    rw [correctionFormula, correctionFormula, quotientExpansion S d d' f hf hd Φ hΦ Ψ hΨ A,
      Polynomial.leadingCoeff_expand hf, Polynomial.natDegree_expand, Nat.mul_comm _ f, pow_mul, hz]

end Evaluation

section Fields

open Weil.Local CommonClosureSpectral

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E L : Extension F)

local notation "EP" => E.asPadicField (p := p)
local notation "LP" => L.asPadicField (p := p)

local instance : Algebra (Padic p) E.field := (EP).algebra

/-- The degree normalized at the intermediate field's own Frobenius. -/
def fieldDegree : weilSubgroup F E →* Multiplicative ℤ :=
  (localDegree EP).toMonoidHom.comp (standaloneWeilEquiv F E).symm.toMonoidHom

theorem inertia_eq_ker : inertia F E = (fieldDegree F E).ker := by
  ext x
  exact (standaloneWeilEquiv_symm_mem_inertia F E x).symm

theorem frobenius_degree (Φ : GeometricFrobenius F E) :
    intDegree (fieldDegree F E) Φ.val = 1 := by
  let w := localGeometricFrobenius EP
  let Ξ : GeometricFrobenius F E := ⟨standaloneWeilEquiv F E w, by
    rw [standaloneWeilEquiv_normCharacter]
    apply Units.ext
    exact residueNormCharacter_degree_one (EP).canonicalTopologicalData (localDegree EP)
      (localGeometricFrobenius_degree EP)⟩
  have hΞ : intDegree (fieldDegree F E) Ξ.val = 1 := by
    change (localDegree EP ((standaloneWeilEquiv F E).symm (standaloneWeilEquiv F E w))).toAdd = 1
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (localGeometricFrobenius_degree EP)
  have hi := frobenius_coset F E Ξ Φ
  rw [inertia_eq_ker, mem_ker_iff, intDegree_mul, intDegree_inv, hΞ] at hi
  omega

theorem baseDegree_eq (x : weilSubgroup F E) :
    (baseDegree F E x).toAdd = (extensionResidueDegree F EP (intermediateEmbedding F E) : ℤ) *
      intDegree (fieldDegree F E) x := by
  have he := standaloneWeilEquiv_degree F E ((standaloneWeilEquiv F E).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at he
  exact he

/-- The inclusion of the two intermediate fields over the common p-adic base. -/
def fieldEmbedding (h : E.field ≤ L.field) : (EP).Carrier →ₐ[Padic p] (LP).Carrier where
  toRingHom := (IntermediateField.inclusion h).toRingHom
  commutes' _ := rfl

/-- Base degree is identical on the two copies of a nested element. Cancelling
    the residue degree of the lower field gives the relative degree multiplier. -/
theorem nested_degree (h : E.field ≤ L.field)
    (x : (weilSubgroup F L).subgroupOf (weilSubgroup F E)) :
    intDegree (fieldDegree F E) x.val =
      (extensionResidueDegree EP LP (fieldEmbedding F E L h) : ℤ) *
        intDegree (fieldDegree F L) (nestedWeilEquiv F E L h x) := by
  have hf : (extensionResidueDegree F EP (intermediateEmbedding F E) : ℤ) ≠ 0 := by
    exact_mod_cast (extensionResidueDegree_pos F EP (intermediateEmbedding F E)).ne'
  apply mul_left_cancel₀ hf
  rw [← baseDegree_eq, ← mul_assoc, ← Nat.cast_mul, ← extensionResidueDegree_comp]
  exact baseDegree_eq F L (nestedWeilEquiv F E L h x)

end Fields

end PairInduction
open Weil.Local PairInduction

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Induction preserves the two spectral Euler denominators and the signed
    determinant on the inertia-fixed quotient for any geometric lifts. -/
theorem inducedPairFactors : InducedPairFactors.{u,v} := by
  intro p hp F E L h A _hA Φ Ψ s
  let K := E.asPadicField (p := p)
  let M := L.asPadicField (p := p)
  let g := fieldEmbedding F E L h
  let S := (weilSubgroup F L).subgroupOf (weilSubgroup F E)
  let e : S ≃* weilSubgroup F L := (nestedWeilEquiv F E L h).toMulEquiv
  let d' := (fieldDegree F L).comp e.toMonoidHom
  let J := (inertia F L).comap e.toMonoidHom
  let A' : WeilDeligneRepresentation.{0,u,max u v} ℂ S
      ((normCharacter F E).toMonoidHom.comp S.subtype) := restrict e.toMonoidHom A
  let z := spectralParameter (residueCardinality F E) (residueCardinality_pos F E) s
  let w := spectralParameter (residueCardinality F L) (residueCardinality_pos F L) s
  have hJ : J = d'.ker := by
    unfold J
    rw [inertia_eq_ker]
    rfl
  have hΨ : intDegree d' (e.symm Ψ.val) = 1 := by
    change intDegree (fieldDegree F L) (e (e.symm Ψ.val)) = 1
    rw [e.apply_symm_apply]
    exact frobenius_degree F L Ψ
  obtain ⟨h₁, h₂, h₃⟩ := PairInduction.compare S A' (fieldDegree F E) d'
    (extensionResidueDegree K M g) (extensionResidueDegree_pos K M g) (nested_degree F E L h)
    (inertia F E) (inertia_eq_ker F E) J hJ Φ.val (frobenius_degree F E Φ)
    (e.symm Ψ.val) hΨ z w (extensionSpectralParameter_pow K M g s)
  have hres (R : Pair.{u,v} F L) :
      (WeilDeligne.eulerPolynomial (restrict e.toMonoidHom R) J (e.symm Ψ.val)).eval (w : ℂ) =
        pairDenominator F L R Ψ s := by
    rw [WeilDeligne.Transport.eulerPolynomial_restrict e R (inertia F L), e.apply_symm_apply]
    rfl
  refine ⟨h₁.trans (hres A), h₂.trans (hres (dual A)), h₃.trans ?_⟩
  exact WeilDeligne.Transport.quotientCorrectionValue_restrict e A (inertia F L) (e.symm Ψ.val) w

end Langlands.Endoscopy.GenericIntertwining
