import Langlands.Representation.RealReductive.UnitaryCentralizerLie

/-!
# Trace density in the blocks of a diagonal unitary centralizer

The group and Lie algebra identifications give the same exponential boxes and
trace Gram determinants in the centralizer and in block coordinates.
-/

open Filter Matrix MeasureTheory Set Topology Langlands.Shimura
open scoped Classical

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "A" => ProductMatrices ι n
local notation "B" => UnitaryProductBlockMatrices a
local notation "G" => productUnitaryGroup ι n p
local notation "U" => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)
local notation "L" => unitaryProductBlockLie a p

instance : MeasurableSpace U := borel _
instance : BorelSpace U := ⟨rfl⟩

/-- Trace density in exponential boxes for the product of the eigenvalue blocks. -/
def HasUnitaryProductBlockTraceDensity (μ : Measure U) (c : ℝ) : Prop :=
  ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ L),
    Tendsto (fun ε : ℝ =>
      (μ ((fun u : U => (u.val.val : B)) ⁻¹'
        ((fun X : L => NormedSpace.exp (X.val : B)) ''
          {X | ∀ i, |b.repr X i| < ε}))).toReal / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(Matrix.of fun i j =>
        ∑ τ : ι, ∑ k, (Matrix.trace ((b i).val τ k * (b j).val τ k)).re).det|))

private theorem hasTraceDensity_tendsto_basis {H : Type*} [MeasurableSpace H] {μ : Measure H}
    {matrices : H → A} {V : Submodule ℝ A} {c : ℝ}
    (h : HasTraceDensity ι n μ matrices V c) {d : ℕ} (b : Module.Basis (Fin d) ℝ V) :
    Tendsto (fun ε : ℝ =>
      (μ (matrices ⁻¹' ((fun X : V => NormedSpace.exp (X.val : A)) ''
        {X | ∀ i, |b.repr X i| < ε}))).toReal / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(Matrix.of fun i j =>
        ∑ τ : ι, (Matrix.trace ((b i).val τ * (b j).val τ)).re).det|)) := by
  have hd : Module.finrank ℝ V = d := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e := finCongr hd.symm
  let b' := b.reindex e
  have hbox (ε : ℝ) : {X : V | ∀ i, |b'.repr X i| < ε} = {X | ∀ i, |b.repr X i| < ε} := by
    ext X
    simp only [Set.mem_ofPred_eq, b', Module.Basis.repr_reindex_apply]
    exact (e.symm.surjective.forall (p := fun i => |b.repr X i| < ε)).symm
  have hgram :
      (Matrix.of fun i j => ∑ τ : ι, (Matrix.trace ((b' i).val τ * (b' j).val τ)).re) =
        Matrix.reindex e e
          (Matrix.of fun i j => ∑ τ : ι, (Matrix.trace ((b i).val τ * (b j).val τ)).re) := by
    ext i j
    simp only [b', Matrix.of_apply, Module.Basis.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
  simpa only [hbox, hgram, Matrix.det_reindex_self, hd] using h b'

variable {a p}

private theorem unitaryProductBlock_exponentialBox_measure {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i))
    (μ : Measure (pointCentralizer ι n p z)) {d : ℕ} (b : Module.Basis (Fin d) ℝ L)
    (ε : ℝ) :
    μ ((fun g : pointCentralizer ι n p z => unitaryMatrices ι n p g.val) ⁻¹'
      ((fun X : centralizerLie ι n p (unitaryMatrices ι n p z) => NormedSpace.exp (X.val : A)) ''
        {X | ∀ i, |(b.map (unitaryProductBlockLieEquiv ha)).repr X i| < ε})) =
    (μ.map (unitaryProductBlockCentralizerEquiv ha).symm)
      ((fun u : U => (u.val.val : B)) ⁻¹'
        ((fun X : L => NormedSpace.exp (X.val : B)) '' {X | ∀ i, |b.repr X i| < ε})) := by
  let eG := unitaryProductBlockCentralizerEquiv ha
  let eL := unitaryProductBlockLieEquiv (p := p) ha
  let e := unitaryProductBlockEmbedding a
  let em := eG.symm.toHomeomorph.toMeasurableEquiv
  change _ = (μ.map em) _
  rw [em.map_apply]
  have hmat (g : pointCentralizer ι n p z) :
      e (eG.symm g).val.val = unitaryMatrices ι n p g.val := by
    rw [← unitaryMatrices_productBlockCentralizerEquiv ha (eG.symm g), eG.apply_symm_apply]
  have hexp (X : L) : e (NormedSpace.exp X.val) = NormedSpace.exp (eL X).val :=
    unitaryProductBlockEmbedding_exp X.val
  congr 1
  ext g
  constructor
  · intro hg
    obtain ⟨X, hX, hXg⟩ := hg
    refine ⟨eL.symm X, hX, (unitaryProductBlockEmbedding_isEmbedding a).injective ?_⟩
    change e (NormedSpace.exp (eL.symm X).val) = e (eG.symm g).val.val
    rw [hexp, eL.apply_symm_apply, hmat]
    exact hXg
  · intro hg
    obtain ⟨X, hX, hXg⟩ := hg
    refine ⟨eL X, ?_, ?_⟩
    · change ∀ i, |b.repr (eL.symm (eL X)) i| < ε
      rw [eL.symm_apply_apply]
      exact hX
    · change NormedSpace.exp (eL X).val = unitaryMatrices ι n p g.val
      rw [← hexp, ← hmat]
      exact congrArg e hXg

/-- Pulling a centralizer measure back to the product group preserves its trace density. -/
theorem hasTraceDensity_iff_unitaryProductBlockTraceDensity {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i))
    (μ : Measure (pointCentralizer ι n p z)) (c : ℝ) :
    HasTraceDensity ι n μ (fun g => unitaryMatrices ι n p g.val)
      (centralizerLie ι n p (unitaryMatrices ι n p z)) c ↔
    HasUnitaryProductBlockTraceDensity a p (μ.map (unitaryProductBlockCentralizerEquiv ha).symm)
      c := by
  let eL := unitaryProductBlockLieEquiv (p := p) ha
  let V := centralizerLie ι n p (unitaryMatrices ι n p z)
  have hgram {d : ℕ} (b : Module.Basis (Fin d) ℝ L) :
      (Matrix.of fun i j => ∑ τ : ι,
        (Matrix.trace (((b.map eL) i).val τ * ((b.map eL) j).val τ)).re) =
        (Matrix.of fun i j => ∑ τ : ι, ∑ k,
          (Matrix.trace ((b i).val τ k * (b j).val τ k)).re) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.map_apply, eL, unitaryProductBlockLieEquiv_coe]
    exact re_trace_mul_unitaryProductBlockEmbedding a (b i).val (b j).val
  constructor
  · intro h d b
    have hb := hasTraceDensity_tendsto_basis h (b.map eL)
    convert hb using 1
    · funext ε
      rw [← unitaryProductBlock_exponentialBox_measure ha μ b]
    · rw [hgram b]
  · intro h b
    let b' := b.map eL.symm
    have hb : b'.map eL = b := by
      ext i
      simp only [b', Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    convert h (Module.finrank ℝ V) b' using 1
    · funext ε
      rw [← unitaryProductBlock_exponentialBox_measure ha μ b', ← hb]
    · rw [← hgram b', hb]

end

end Langlands.RealReductive
