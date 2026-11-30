import Langlands.BushnellKutzko.BlockCoordinateFactorization
import Langlands.BushnellKutzko.RelativeBlockCoordinates
import Langlands.BushnellKutzko.SimpleTypeDataIntertwining
import Langlands.BushnellKutzko.CentralizerIntertwiningNormalFormProof
import Langlands.BushnellKutzko.CentralizerMonomialIntertwining
import Langlands.BushnellKutzko.RelativeUnitDoubleCosetProof

/-! # Factorization of the intertwining double cosets of a simple type of kind (a) in `B_β^×`

For a pair `(J, ρ)` exhibited as a simple type of kind (a) in `Aut_F(V)`, every element `y` of
`B_β^×` intertwining `ρ` lies in a double coset `J p s₁ ⋯ s_k J`, where `p ∈ B_β^×` normalizes
`J`, the `sᵢ ∈ B_β^×` are involutions, `p` and all the `sᵢ` intertwine `ρ`,
`J sᵢ J sᵢ J ∩ I_G(ρ)` lies in `J ∪ J sᵢ J`, and, for `j < k`,
`J (p s₁ ⋯ s_j) J s_{j+1} J ∩ I_G(ρ)` lies in `J (p s₁ ⋯ s_{j+1}) J`.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace Langlands.BushnellKutzko

open AffinePerm

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ

set_option maxHeartbeats 1600000 in
/-- **Double coset counterpart of BK93 (5.5.11) and (5.6.11)–(5.6.13), in `Aut_F(V)`.** Let
`(J, ρ)` be a pair exhibited as a simple type by data `(S, q, e)` of kind (a), and let
`y ∈ B_β^×` intertwine `ρ`. Then there are `p ∈ B_β^×` normalizing `J` and intertwining `ρ`
and a list of involutions `s₁, …, s_k ∈ B_β^×`, each intertwining `ρ`, such that
`y ∈ J p s₁ ⋯ s_k J`, every element of `J sᵢ J sᵢ J` intertwining `ρ` lies in `J ∪ J sᵢ J`,
and, for `j < k`, every element of `J (p s₁ ⋯ s_j) J s_{j+1} J` intertwining `ρ` lies in
`J (p s₁ ⋯ s_{j+1}) J`. -/
theorem simpleTypeData_exists_factorization {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ψF : AddChar F ℂ} {S : Stratum 𝒪[F] F V} {q : S.DefiningSequenceChoice} {e : ℕ}
    {J : Subgroup G} {ρ : Representation ℂ J W} (h : IsSimpleTypeData ψF S q e ρ)
    (y : G) (hyD : y ∈ centralizerUnitGroup S.b) (hyI : y ∈ representationSelfIntertwining ρ) :
    ∃ (p : G) (l : List G), p ∈ centralizerUnitGroup S.b ∧
      J.map (MulAut.conj p).toMonoidHom = J ∧ p ∈ representationSelfIntertwining ρ ∧
      (∀ s ∈ l, s ∈ centralizerUnitGroup S.b ∧ s * s = 1 ∧
        s ∈ representationSelfIntertwining ρ ∧
        ∀ g ∈ (J : Set G) * {s} * J * {s} * J, g ∈ representationSelfIntertwining ρ →
          g ∈ J ∨ g ∈ (J : Set G) * {s} * J) ∧
      y ∈ (J : Set G) * {p * l.prod} * J ∧
      ∀ (j : ℕ) (hj : j < l.length),
        ∀ g ∈ (J : Set G) * {p * (l.take j).prod} * J * {l[j]} * J,
          g ∈ representationSelfIntertwining ρ →
            g ∈ (J : Set G) * {p * (l.take (j + 1)).prod} * J := by
  obtain ⟨hS, _, hp, f, d, σ₀, hirr, hc, b, φ, hφ, _, hA2, hA3, hA4, hA5, hA6⟩ :=
    simpleTypeData_intertwining h
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  have : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have : IsDiscreteValuationRing (subfieldIntegers F E) :=
    subfieldIntegers_isDiscreteValuationRing F E
  have : NeZero e := ⟨by rw [hp]; exact (S.chain.subfieldChain E hS.1.1.snd).period_pos.ne'⟩
  -- Block coordinates from lifts of the layer bases.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  choose v hv hvb using fun (i : Fin e) (k : Fin f) =>
    (S.chain.subfieldChain E hS.1.1.snd).intervalMk_surjective ((i : ℕ) : ℤ)
      (((i : ℕ) : ℤ) + 1) (b i k)
  obtain ⟨X, hXb, hXϖ⟩ :=
    RelativeSplitting.exists_blockCoordinates S.chain hS.1.1.snd hp b v hv hvb hϖ
  -- The representation space of `σ₀` is nonzero.
  have : Nontrivial (Fin d → ℂ) := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule σ₀).1 hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear f (ResidueField
      (subfieldIntegers F E)))) σ₀.asModule
  -- The monomial elements lie in `B_β^×`.
  have hmD : ∀ u : affinePerm e, X.monF u ∈ centralizerUnitGroup S.b := fun u => by
    rw [← centralizerUnitsRestrictScalars_range]
    exact ⟨X.mon u, rfl⟩
  -- The block idempotents commute with `β`, hence so do block-diagonal parts.
  have hεc : ∀ t : ℤ, Commute S.b (X.grading.ε t) := fun t => by
    rw [X.grading_ε]
    show S.b * _ = _ * S.b
    ext x
    let bE : E := ⟨S.b, Algebra.self_mem_adjoin_singleton F S.b⟩
    change bE • X.eps t x = X.eps t (bE • x)
    rw [map_smul]
  have hdiag : ∀ u μ : G, u ∈ centralizerUnitGroup S.b →
      (μ : Module.End F V) = ∑ t ∈ Finset.range e, X.grading.ε t * u * X.grading.ε t →
        μ ∈ centralizerUnitGroup S.b := by
    intro u μ hu hμ
    have hu' : Commute S.b (u : Module.End F V) := hu
    change S.b * (μ : Module.End F V) = (μ : Module.End F V) * S.b
    rw [hμ]
    exact (Commute.sum_right (Finset.range e)
      (fun t : ℕ => X.grading.ε (t : ℤ) * (u : Module.End F V) * X.grading.ε (t : ℤ)) S.b
      fun t _ => ((hεc (t : ℤ)).mul_right hu').mul_right (hεc (t : ℤ))).eq
  -- (1.6.1): double cosets of `U¹(𝔄)` meet `B_β^×` in double cosets of `U¹(𝔅_β)`.
  have hcoset : ∀ w ∈ centralizerUnitGroup S.b, ∀ c ∈ centralizerUnitGroup S.b,
      c ∈ (S.chain.unitFiltration 1 : Set G) * {w} * S.chain.unitFiltration 1 →
        c ∈ (relativeUnitFiltration S.chain S.b 0 : Set G) * {w} *
          relativeUnitFiltration S.chain S.b 0 := by
    intro w hw c hc hcU
    have h1 : (S.chain.unitFiltration 1 : Set G) * {w} * S.chain.unitFiltration 1 ∩
        centralizerUnitGroup S.b = (relativeUnitFiltration S.chain S.b 1 : Set G) * {w} *
          relativeUnitFiltration S.chain S.b 1 :=
      relativeUnitDoubleCoset F V S.chain S.b hS.1.1.fst hS.1.1.snd 1 le_rfl w hw
    have h2 : c ∈ (relativeUnitFiltration S.chain S.b 1 : Set G) * {w} *
        relativeUnitFiltration S.chain S.b 1 := by
      rw [← h1]
      exact ⟨hcU, hc⟩
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_mul_singleton_mul_iff.1 h2
    have hle : ∀ x ∈ relativeUnitFiltration S.chain S.b 1,
        x ∈ relativeUnitFiltration S.chain S.b 0 := fun x hx =>
      ⟨hx.1, S.chain.unitFiltration_antitone (by norm_num) hx.2⟩
    exact mem_mul_singleton_mul_iff.2 ⟨a, hle a ha, a', hle a' ha', rfl⟩
  -- The monomial elements intertwine `ρ`.
  have hmI : ∀ u : affinePerm e, X.monF u ∈ representationSelfIntertwining ρ := fun u =>
    (hA2 _ (hmD u)).2 (centralizerMonomial_mem_selfIntertwining S hS e f hp σ₀ b φ hφ v hv hvb
      ϖ hϖ (resPerm u) (fun j => (u : Equiv.Perm ℤ) ((j : ℕ) : ℤ) / (e : ℤ)) (X.monF u)
      (hmD u) (by
        intro i k
        rw [X.monF_apply, ← hXb i k, X.monLin_basis, hXb, hXϖ]
        rfl))
  -- Normal form: every element of `B_β^×` intertwining `ρ` lies in some `U m(u) U`.
  have hNF : ∀ c ∈ centralizerUnitGroup S.b, c ∈ representationSelfIntertwining ρ →
      ∃ u : affinePerm e, c ∈ (relativeUnitFiltration S.chain S.b 0 : Set G) * {X.monF u} *
        relativeUnitFiltration S.chain S.b 0 := by
    intro c hcD hcI
    obtain ⟨τ, a, w, hw, hwv, hcw⟩ := centralizerIntertwiningNormalForm F V S hS e f d hp σ₀ hc
      b φ hφ v hv hvb ϖ hϖ c hcD ((hA2 c hcD).1 hcI)
    refine ⟨ofPerm τ a, ?_⟩
    have hw' : w ∈ (centralizerUnitsRestrictScalars (V := V) S.b).range := by
      rw [centralizerUnitsRestrictScalars_range]
      exact hw
    obtain ⟨w', rfl⟩ := hw'
    have hw'' : (w' : Module.End E V) = X.monLin (ofPerm τ a : Equiv.Perm ℤ) := by
      apply X.eq_monLin_ofPerm
      intro i k
      rw [hXb, hXb, hXϖ]
      exact hwv i k
    have hwm : centralizerUnitsRestrictScalars S.b w' = X.monF (ofPerm τ a) := by
      apply Units.ext
      rw [X.coe_monF, ← hw'']
      rfl
    rwa [← hwm]
  -- The monomial elements of the translations normalize the chain, hence `J`.
  have hnorm : ∀ a : ℤ, X.monF (shift e a) ∈ Subgroup.normalizer (J : Set G) := fun a =>
    hA6 ⟨hmD _, X.monF_shift_mem_stabilizer a⟩
  exact BlockCoordinates.exists_factorization X (centralizerUnitGroup S.b)
    (relativeUnitFiltration S.chain S.b 0) J (representationSelfIntertwining ρ) rfl hmD hdiag
    hcoset hmI hNF hA3 hA4 hA5 hnorm y hyD hyI

end Langlands.BushnellKutzko
