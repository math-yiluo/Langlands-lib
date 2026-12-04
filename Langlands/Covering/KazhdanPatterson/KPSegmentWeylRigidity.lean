import Langlands.Covering.KazhdanPatterson.KPSegmentScalarEigenvalues
import Langlands.Covering.KazhdanPatterson.KPLeviBlockScalarConjugation

/-! # Weyl rigidity of the two inducing tuples of a segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open Aubert.General (conjugationFunctor)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] [Countable A]
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) A} {H : Fˣ →* Fˣ →* A} {c : ℤ}
  {D : ∀ r : ℕ, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{uF, uA, uV} (fun r => (K r).pointwiseMul (determinantTwist H c)) D ε)

omit [Countable A] in
/-- In the descending tuple, each index is the reversal of its index in the
ascending tuple. -/
theorem KPSegment.factorsDown_eq_rev (i : Fin Δ.shape.length) :
    Δ.factorsDown i = Δ.factors i.rev := by
  rw [Δ.factorsDown_apply, Δ.factors_apply]
  congr 1
  change Δ.shape.length - 1 - i.val = i.rev.val
  have he := Fin.val_rev i
  omega

local notation "σ" => CentralTwoCocycle.pointwiseMul (K (KPSegment.degree Δ)) (determinantTwist H c)

/-- A word of distinct positions of a positive-step segment gives a metaplectic
tensor with no self-association outside the covered Levi. This applies to
either order of the segment. -/
theorem KPSegment.weylRigidity_of_injective_word
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      σ (MonoidHom.id A) (Δ.shape.leviEmbedding F))
    (word : Fin Δ.shape.length → ℕ) (hword : Function.Injective word)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion Δ.shape σ) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape e σ he (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hexp (fun i => D (Δ.shape.size i)) Δ.length_pos
      (fun i => Δ.member (word i)) ω τ) :
    letI := (D Δ.degree).topology
    letI := (D Δ.degree).isTopologicalGroup
    ∀ (g : (σ).Extension) (w : Equiv.Perm (Fin Δ.degree)),
      projection σ g = permutation Δ.degree F w →
      ∀ hg : (∀ x : (σ).Extension, x ∈ leviPreimage Δ.shape σ ↔ g⁻¹ * x * g ∈ leviPreimage Δ.shape σ),
        Nonempty (τ.obj ≅ (conjugationFunctor g hg).obj τ.obj) → g ∈ leviPreimage Δ.shape σ := by
  let : TopologicalSpace (σ).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup (σ).Extension := (D Δ.degree).isTopologicalGroup
  let a := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F (LocalField.uniformizer F) < 1
    rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  obtain ⟨z, hz, hzτ⟩ := Δ.exists_injective_blockScalarPower_eigenvalues e he hexp a ha hstep hbase m
  intro g w hw hg hi
  exact mem_leviPreimage_of_blockScalarPower_eigenvalues Δ.shape σ
    (fun i => K (Δ.shape.size i)) H c m e hexp a τ.obj hτ.1 (z ∘ word) (hz.comp hword)
    (hzτ word ω τ hτ) g hw hg hi

end Langlands.KazhdanPatterson
