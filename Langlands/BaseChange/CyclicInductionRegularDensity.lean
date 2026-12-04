import Langlands.BaseChange.CyclicInductionGaloisConjugacy
import Langlands.BaseChange.CyclicInductionSpectrum
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.LocalField.NonzeroParameter
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Density of the elliptic elements of `GL_m(E)` that are regular in `GL_{md}(F)`

Let `E/F` be a cyclic extension of nonarchimedean local fields of characteristic zero with
generator `σ`. An element `h` of `GL_m(E)` whose characteristic polynomial is irreducible and
separable over `E` and whose trace is fixed by no nontrivial automorphism of `E/F` is regular
semisimple in `GL_{md}(F)` (`isRegularSemisimple_restrictionEmbedding_of_trace`). Every
neighbourhood of every element of `GL_m(E)` contains elements whose trace is fixed by no
nontrivial automorphism (`exists_mem_trace_fixed_eq_one`), so the regular elliptic elements of
`GL_m(E)` that are regular in `GL_{md}(F)` form an open set
(`isOpen_regularElliptic_restrictionRegular`) that meets every neighbourhood of every regular
elliptic element (`exists_mem_regularElliptic_restrictionRegular`).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open _root_.Polynomial Filter _root_.Topology Langlands.JacquetLanglands

universe u v

section Regular

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

/-- The coefficient of `X^{m-1}` in the characteristic polynomial of a Galois conjugate. -/
private theorem charpoly_entrywiseAut_coeff (τ : E ≃ₐ[F] E) (h : GeneralLinear m E) (k : ℕ) :
    (entrywiseAut τ m h : Matrix (Fin m) (Fin m) E).charpoly.coeff k =
      τ ((h : Matrix (Fin m) (Fin m) E).charpoly.coeff k) := by
  rw [charpoly_entrywiseAut, coeff_map]
  rfl

/-- Henniart–Herb, §8.12: an element `h` of `GL_m(E)` with irreducible separable characteristic
polynomial whose trace is fixed by no nontrivial automorphism of `E/F` is regular semisimple in
`GL_{md}(F)`: the characteristic polynomials of its Galois conjugates are irreducible, and
pairwise distinct since their coefficients of `X^{m-1}` (minus the conjugate traces) are. -/
theorem isRegularSemisimple_restrictionEmbedding_of_trace (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {h : GeneralLinear m E} (hsep : IsRegularSemisimple h)
    (hirr : Irreducible (h : Matrix (Fin m) (Fin m) E).charpoly)
    (htr : ∀ τ : E ≃ₐ[F] E, τ (Matrix.trace (h : Matrix (Fin m) (Fin m) E)) =
      Matrix.trace (h : Matrix (Fin m) (Fin m) E) → τ = 1) :
    IsRegularSemisimple (restrictionEmbedding b m h) := by
  classical
  set P : Fin d → E[X] := fun i =>
    (entrywiseAut (σ ^ (i : ℕ)) m h : Matrix (Fin m) (Fin m) E).charpoly with hP
  have hPirr (i : Fin d) : Irreducible (P i) := by
    rw [hP]
    dsimp only
    rw [irreducible_charpoly_entrywiseAut_iff]
    exact hirr
  have hPmonic (i : Fin d) : (P i).Monic := Matrix.charpoly_monic _
  have hPdeg (i : Fin d) : (P i).natDegree = m := by
    rw [hP]
    dsimp only
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm : 0 < m := by
    have h0 := Irreducible.natDegree_pos hirr
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h0
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  change (restrictionEmbedding b m h : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly.Separable
  rw [← Polynomial.separable_map (algebraMap F E), charpoly_restrictionEmbedding_map hσ b h]
  apply Polynomial.separable_prod
  · intro i j hij
    change IsCoprime (P i) (P j)
    rw [(hPirr i).coprime_iff_not_dvd]
    intro hdvd
    have heq : P i = P j := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (hPmonic i)
      (hPmonic j) hdvd (by rw [hPdeg, hPdeg])).symm
    have hcoeff := congrArg (fun p : E[X] => p.coeff (m - 1)) heq
    simp only [hP, charpoly_entrywiseAut_coeff] at hcoeff
    have htrace : (h : Matrix (Fin m) (Fin m) E).charpoly.coeff (m - 1) =
        - Matrix.trace (h : Matrix (Fin m) (Fin m) E) := by
      rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, neg_neg]
    rw [htrace, map_neg, map_neg, neg_inj] at hcoeff
    apply hij
    apply cyclicPowers_injective hσ
    have h1 := htr ((σ ^ (j : ℕ))⁻¹ * σ ^ (i : ℕ)) (by
      rw [AlgEquiv.mul_apply, hcoeff, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    exact (inv_mul_eq_one.1 h1).symm
  · intro i
    rw [charpoly_entrywiseAut]
    exact hsep.map

end Regular

section Density

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra F E]
  [FiniteDimensional F E] [IsModuleTopology F E] in
/-- The topology of `GL_n(E)` is induced by the inclusion into the matrices: inversion of
invertible matrices is continuous. -/
theorem isEmbedding_generalLinear_val (n : ℕ) :
    Topology.IsEmbedding (Units.val : GeneralLinear n E → Matrix (Fin n) (Fin n) E) := by
  refine Units.isEmbedding_val_mk' (f := Inv.inv) ?_ ?_
  · intro A hA
    have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
    refine (continuousAt_matrix_inv A ?_).continuousWithinAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  · intro u
    exact (Matrix.coe_units_inv u).symm

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [IsModuleTopology F E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An automorphism of `E/F` fixing a primitive element is the identity. -/
private theorem eq_one_of_apply_primitive [CharZero F] {θ : E}
    (hθ : IntermediateField.adjoin F {θ} = ⊤) (τ : E ≃ₐ[F] E) (hτ : τ θ = θ) : τ = 1 := by
  have htop : Algebra.adjoin F {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, hθ, IntermediateField.top_toSubalgebra]
  have hφ : (τ : E →ₐ[F] E) = AlgHom.id F E :=
    AlgHom.ext_of_adjoin_eq_top htop fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hτ
  ext x
  exact DFunLike.congr_fun hφ x

/-- Every neighbourhood of an element of `GL_n(E)` contains an element whose trace is fixed by
no nontrivial automorphism of `E/F`: move along `s ↦ g + s θ · 1` (`s ∈ F` small) for a
primitive element `θ`; each nontrivial automorphism fixes the trace at most once. -/
theorem exists_mem_trace_fixed_eq_one [CharZero F] {n : ℕ} (hn : 0 < n) (g : GeneralLinear n E)
    {N : Set (GeneralLinear n E)} (hN : N ∈ 𝓝 g) :
    ∃ h ∈ N, ∀ τ : E ≃ₐ[F] E, τ (Matrix.trace (h : Matrix (Fin n) (Fin n) E)) =
      Matrix.trace (h : Matrix (Fin n) (Fin n) E) → τ = 1 := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have := LocalFieldTopology.t2Space F
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F E
  have hθfix := eq_one_of_apply_primitive hθ
  obtain ⟨A, hA, hAN⟩ : ∃ A ∈ 𝓝 (g : Matrix (Fin n) (Fin n) E), Units.val ⁻¹' A ⊆ N := by
    rw [(isEmbedding_generalLinear_val n).isInducing.nhds_eq_comap] at hN
    exact Filter.mem_comap.1 hN
  let p : F → Matrix (Fin n) (Fin n) E := fun s =>
    (g : Matrix (Fin n) (Fin n) E) + Matrix.diagonal (fun _ => s • θ)
  have hp : Continuous p :=
    continuous_const.add (continuous_id.smul continuous_const).matrix_diagonal
  have hp0 : p 0 = g := by simp [p]
  have htrace (s : F) : Matrix.trace (p s) =
      Matrix.trace (g : Matrix (Fin n) (Fin n) E) + (n : E) * (s • θ) := by
    simp [p, Matrix.trace_add, Matrix.trace_diagonal]
  -- The parameters at which some nontrivial automorphism fixes the trace.
  let B : Set F := ⋃ τ : E ≃ₐ[F] E, {s | τ ≠ 1 ∧ τ (Matrix.trace (p s)) = Matrix.trace (p s)}
  have hBfin : B.Finite := by
    refine Set.finite_iUnion fun τ => Set.Subsingleton.finite ?_
    rintro s ⟨hτ, hs⟩ s' ⟨-, hs'⟩
    simp only [htrace, map_add, map_mul, map_natCast, Algebra.smul_def, AlgEquiv.commutes]
      at hs hs'
    have hn0 : (n : E) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hθτ : τ θ - θ ≠ 0 := sub_ne_zero.2 fun h => hτ (hθfix τ h)
    have key : (n : E) * (algebraMap F E (s - s') * (τ θ - θ)) = 0 := by
      rw [map_sub]
      linear_combination hs - hs'
    have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hn0)).resolve_right hθτ
    exact sub_eq_zero.1 ((map_eq_zero_iff _ (algebraMap F E).injective).1 h1)
  have hBopen : IsOpen ((B \ {0})ᶜ) := (hBfin.sdiff).isClosed.isOpen_compl
  have hev : ∀ᶠ s in 𝓝[≠] (0 : F), p s ∈ A ∧ (p s).det ≠ 0 ∧ s ∉ B := by
    have hpA : ∀ᶠ s in 𝓝 (0 : F), p s ∈ A := hp.continuousAt.preimage_mem_nhds (hp0 ▸ hA)
    have hdet : ∀ᶠ s in 𝓝 (0 : F), (p s).det ≠ 0 := by
      have hc : ContinuousAt (fun s => (p s).det) 0 := (hp.matrix_det).continuousAt
      have h0 : (p 0).det ≠ 0 := by
        rw [hp0]
        exact ((Matrix.isUnit_iff_isUnit_det _).1 (g.isUnit)).ne_zero
      exact hc.eventually_ne h0
    have hB : ∀ᶠ s in 𝓝 (0 : F), s ∈ (B \ {0})ᶜ :=
      hBopen.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hpA, nhdsWithin_le_nhds hdet, nhdsWithin_le_nhds hB,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    exact ⟨h1, h2, fun hsB => h3 ⟨hsB, h4⟩⟩
  have := Langlands.LocalField.nhdsNE_zero_neBot F
  obtain ⟨s, hsA, hsdet, hsB⟩ := hev.exists
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (p s) hsdet, hAN hsA, fun τ hτ => ?_⟩
  by_contra hne
  exact hsB (Set.mem_iUnion.2 ⟨τ, hne, hτ⟩)

omit [FiniteDimensional F E] in
/-- The regular elliptic elements of `GL_m(E)` whose image in `GL_{md}(F)` is regular
semisimple form an open set. -/
theorem isOpen_regularElliptic_restrictionRegular [CharZero F] (b : Module.Basis (Fin d) F E)
    (m : ℕ) :
    IsOpen {h : GeneralLinear m E |
      IsRegularElliptic h ∧ IsRegularSemisimple (restrictionEmbedding b m h)} := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.t2Space E
  exact (isOpen_regularElliptic E m).inter
    (((regularSemisimpleOpenConull F (m * d)).1).preimage
      (isClosedEmbedding_restrictionEmbedding b).continuous)

/-- Henniart–Herb, §8.12: every neighbourhood of a regular elliptic element of `GL_m(E)`
contains a regular elliptic element whose image in `GL_{md}(F)` is regular semisimple. -/
theorem exists_mem_regularElliptic_restrictionRegular [CharZero F] {σ : E ≃ₐ[F] E} {d m : ℕ}
    (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E) (hm : 0 < m)
    {g : GeneralLinear m E} (hg : IsRegularElliptic g) {N : Set (GeneralLinear m E)}
    (hN : N ∈ 𝓝 g) :
    ∃ h ∈ N, IsRegularElliptic h ∧ IsRegularSemisimple (restrictionEmbedding b m h) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hN' : N ∩ {h | IsRegularElliptic h} ∈ 𝓝 g :=
    Filter.inter_mem hN ((isOpen_regularElliptic E m).mem_nhds hg)
  obtain ⟨h, ⟨hN, hell⟩, htr⟩ := exists_mem_trace_fixed_eq_one (F := F) hm g hN'
  exact ⟨h, hN, hell,
    isRegularSemisimple_restrictionEmbedding_of_trace hσ b hell.1 hell.2 htr⟩

end Density

end Langlands.BaseChange
