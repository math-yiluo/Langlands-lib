import Langlands.Analysis.Meromorphic.ExponentSupport
import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicLeadingExponentDirectness

/-! # Affine exponent labels of continued constant terms -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.HarishChandraSchwartz Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (R : StandardIndex F G fam.i fam.ν)

local notation "Points" => AdelicGroupPoints F G
local notation "Param" => ComplexCharacterParameter F (fam.P R)
local notation "A" => fam.positiveSplitComponent R

private theorem sum_polynomialOrbits_with_labels
    {k : ℕ} (a : Fin k → Param) (s : Finset Param) (c : Param → Points → ℂ)
    (hc : ∀ mu ∈ s, fam.HasUnnormalizedExponent R mu (c mu))
    (hs : ∀ mu ∈ s, c mu ≠ 0 → ∃ j, mu = a j) :
    ∃ (v : Fin k → Points → ℂ) (d : ℕ),
      (∀ j, fam.HasPolynomialOrbit R (a j) d (v j)) ∧ ∑ mu ∈ s, c mu = ∑ j, v j := by
  classical
  let t := s.filter (fun mu => c mu ≠ 0)
  have hlabel (mu : t) : ∃ j, mu.1 = a j :=
    hs mu.1 (Finset.mem_filter.mp mu.2).1 (Finset.mem_filter.mp mu.2).2
  choose index hindex using hlabel
  let piece (j : Fin k) (mu : t) := if index mu = j then c mu.1 else 0
  let v (j : Fin k) := ∑ mu : t, piece j mu
  have hv (j : Fin k) : fam.HasUnnormalizedExponent R (a j) (v j) := by
    apply fam.hasUnnormalizedExponent_sum
    intro mu _
    by_cases h : index mu = j
    · simp only [piece, ← h, ← hindex mu]
      exact hc mu.1 (Finset.mem_filter.mp mu.2).1
    · simpa [piece, h] using fam.hasUnnormalizedExponent_zero R (a j)
  choose degree hdegree using hv
  refine ⟨v, Finset.univ.sup degree, fun j => fam.hasPolynomialOrbit_of_degree_le R
    (Finset.le_sup (f := degree) (Finset.mem_univ j)) (hdegree j), ?_⟩
  calc
    ∑ mu ∈ s, c mu = ∑ mu ∈ t, c mu := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ mu : t, c mu.1 := (Finset.sum_coe_sort t c).symm
    _ = ∑ j, v j := by
      symm
      dsimp only [v, piece]
      rw [Finset.sum_comm]
      simp

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

set_option maxHeartbeats 1000000 in
/-- Finite affine labels for the constant term on an open parameter patch give a
polynomial-orbit expansion with the same labels at every point of the common
meromorphy domain where the family is automorphic on the larger parabolic. -/
theorem exists_constantTerm_polynomialOrbit_of_regularAffineLabels
    {Q : StandardIndex F G fam.i fam.ν} (hRQ : R ≤ Q)
    {K : Subgroup Points} (hKmax : IsMaximalCompactSubgroup F G K)
    (hKiw : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (E : X → Points → ℂ) {D : Set X}
    (hmer : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm R (E lam) g) D)
    {k n : ℕ} (L : Fin k → X →ₗ[ℂ] Param) (c : Fin k → Param)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] X) {W : Set (Fin n → ℂ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hreg : ∀ z ∈ W, e z ∈ D → ∃ v : Fin k → Points → ℂ,
      (∀ j, fam.HasUnnormalizedExponent R (L j (e z) + c j) (v j)) ∧
      fam.constantTerm R (E (e z)) = ∑ j, v j)
    {lam : X} (hlam : lam ∈ D)
    (haut : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q (E lam)) :
    ∃ (v : Fin k → Points → ℂ) (m : ℕ),
      (∀ j, fam.HasPolynomialOrbit R (L j lam + c j) m (v j)) ∧
      fam.constantTerm R (E lam) = ∑ j, v j := by
  classical
  let : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (fam.positiveSplitComponent_mul_comm R a.2 b.2) }
  let char (mu : Param) (b : A) := parameterPower F (fam.P R) mu b.val
  have hinj : Function.Injective char :=
    (eisensteinPositiveParameters F G (fam.P R) (fam.M R) (fam.A R) (fam.p R)
      (fam.l R) (fam.a R) ⟨⟨fam.T, fam.i, fam.ν, R.1, fam.f R⟩, fam.isCompatible R⟩).2
  let label (j : Fin k) (x : X) := L j x + c j
  let χ (j : Fin k) (z : Fin n → ℂ) := char (label j (e z))
  let Φ (z : Fin n → ℂ) := fam.constantTerm R (E (e z))
  let D' := e ⁻¹' D
  have hD := (hmer 1).isOpenDenseInCoordinates
  let : FiniteDimensional ℂ X := (hmer 1).1
  have hχ (j : Fin k) (b : A) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun z => χ j z b) D' := by
    have h : IsEntireInCoordinates (fun x : X => char (label j x) b) :=
      fun m e' => differentiable_parameterPower_affine ((L j).comp e'.toLinearMap) (c j) b.val
    exact (h.isMeromorphicInCoordinatesOn hD).2 n e
  have hΦ (g : Points) := (hmer g).2 n e
  have hpatch : ∀ z ∈ W ∩ D', ∃ v : Fin k → Points → ℂ,
      (∀ j, v j ∈ jointGenEigenspace (fam.splitComponentRepresentation R) (χ j z)) ∧
        Φ z = ∑ j, v j := by
    intro z hz
    obtain ⟨v, hv, hsum⟩ := hreg z hz.1 hz.2
    exact ⟨v, fun j => fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent R (hv j), hsum⟩
  have hz : e.symm lam ∈ D' := by simpa only [D', mem_preimage, e.apply_symm_apply] using hlam
  have hsupport := meromorphicExponentSupport n A Points D' (W ∩ D')
    (fam.splitComponentRepresentation R) (fun b g => map F (fam.P R) G (fam.p R) b.val * g)
    (fun _ _ _ => rfl) k χ Φ (hD n e).1 (hD n e).2 (hW.inter (hD n e).1)
    ((hD n e).2.inter_open_nonempty W hW hne) hΦ hχ hpatch (e.symm lam) hz
  have hautR := constantTermAutomorphy F G fam _ rho hsmooth hrho Q R hRQ (E lam) haut
  obtain ⟨s, w, hsum, hw⟩ := fam.exists_exponentDecomposition_of_parabolicHarishChandraFiniteness
    parabolicHarishChandraFiniteness hKmax hKiw rho hsmooth hrho R hautR
  let recover := Function.invFun char
  have hrec (mu : Param) : recover (char mu) = mu := Function.leftInverse_invFun hinj mu
  let terms (δ : A → ℂ) := w (recover δ)
  have hterms : ∀ δ ∈ s.image char, terms δ ∈ jointGenEigenspace
      (fam.splitComponentRepresentation R) δ := by
    rintro _ hδ
    obtain ⟨mu, hmu, rfl⟩ := Finset.mem_image.mp hδ
    simpa only [terms, hrec] using
      fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent R (hw mu hmu).2.1
  have hsum' : ∑ δ ∈ s.image char, terms δ = Φ (e.symm lam) := by
    rw [Finset.sum_image hinj.injOn]
    simpa only [terms, hrec, Φ, e.apply_symm_apply] using hsum.symm
  have hex (mu : Param) (hmu : mu ∈ s) (hwmu : w mu ≠ 0) : ∃ j, mu = label j lam := by
    by_contra! h
    have hneχ (j : Fin k) : char mu ≠ χ j (e.symm lam) := by
      simpa only [χ, e.apply_symm_apply] using (fun hc => h j (hinj hc))
    have hz' := hsupport _ terms hterms hsum' _ (Finset.mem_image_of_mem char hmu) hneχ
    exact hwmu (by simpa only [terms, hrec] using hz')
  obtain ⟨v, m, hv, heq⟩ := sum_polynomialOrbits_with_labels fam R (fun j => label j lam)
    s w (fun mu hmu => (hw mu hmu).2.1) hex
  exact ⟨v, m, hv, hsum.trans heq⟩

/-- **Continuation of affine exponent labels of a constant term.** Let `R ≤ Q` be standard,
`K` maximal compact with the Iwasawa decomposition for the minimal standard parabolic, `rho` a
closed immersion and `hsmooth` smoothness data. Let `E` be a family over a complex vector space
`X` whose constant terms along `R` are meromorphic in coordinates with holomorphy domain `D`,
and let `L j λ + c j` be finitely many affine labels such that, on a nonempty open patch of a
chart, the constant term is a sum of terms with these unnormalized exponents. Then at every
`λ ∈ D` where `E λ` is automorphic along `Q`, the constant term along `R` is a sum of
polynomial-orbit terms with the labels `L j λ + c j`. -/
def ConstantTermAffineExponentContinuationStatement : Prop :=
  ∀ {Q : StandardIndex F G fam.i fam.ν}, R ≤ Q →
  ∀ {K : Subgroup Points}, IsMaximalCompactSubgroup F G K →
    IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
  ∀ {X : Type v} [AddCommGroup X] [Module ℂ X] (E : X → Points → ℂ) {D : Set X},
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm R (E lam) g) D) →
  ∀ {k n : ℕ} (L : Fin k → X →ₗ[ℂ] Param) (c : Fin k → Param)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] X) {W : Set (Fin n → ℂ)}, IsOpen W → W.Nonempty →
    (∀ z ∈ W, e z ∈ D → ∃ v : Fin k → Points → ℂ,
      (∀ j, fam.HasUnnormalizedExponent R (L j (e z) + c j) (v j)) ∧
      fam.constantTerm R (E (e z)) = ∑ j, v j) →
  ∀ {lam : X}, lam ∈ D →
    fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q (E lam) →
    ∃ (v : Fin k → Points → ℂ) (m : ℕ),
      (∀ j, fam.HasPolynomialOrbit R (L j lam + c j) m (v j)) ∧
      fam.constantTerm R (E lam) = ∑ j, v j

/-- `ConstantTermAffineExponentContinuationStatement`, proved by
`exists_constantTerm_polynomialOrbit_of_regularAffineLabels`. -/
theorem constantTermAffineExponentContinuation :
    fam.ConstantTermAffineExponentContinuationStatement.{u, v} R := by
  intro Q hRQ K hKmax hKiw N d rho hsmooth hrho X _ _ E D hmer k n L c e W hW hne hreg lam hlam
    haut
  exact fam.exists_constantTerm_polynomialOrbit_of_regularAffineLabels R hRQ hKmax hKiw rho
    hsmooth hrho E hmer L c e hW hne hreg hlam haut

end Langlands.Global.StandardParabolicFamily
