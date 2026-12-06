import Langlands.Analysis.Local.QuotientLocalProductVolume
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitJacobian

/-! Splitting an ordered exponential box into stabilizer and transverse coordinates. -/

noncomputable section

open Function Langlands.LinearLieGroup Langlands.QuotientIntegration Metric Set
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => Fin 2 → ℝ
local notation "U" r:max => signatureUnitary 2 r

/-- The stabilizer in the unitary subgroup identified with its image in matrix units. -/
def rankOneCentralizerMatrixEquiv (r : ℕ) (p : V) :
    rankOneCentralizer r p ≃ₜ* rankOneMatrixCentralizer r p := by
  let e := (rankOneCentralizer r p).equivMapOfInjective (U r).subtype Subtype.val_injective
  have hcoe : Topology.IsEmbedding ((↑) : rankOneMatrixCentralizer r p → Matˣ) :=
    Topology.IsEmbedding.subtypeVal
  have hcomp : Topology.IsEmbedding (((↑) : rankOneMatrixCentralizer r p → Matˣ) ∘ e) := by
    change Topology.IsEmbedding (((↑) : U r → Matˣ) ∘ ((↑) : rankOneCentralizer r p → U r))
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have he : Topology.IsEmbedding (e : rankOneCentralizer r p → rankOneMatrixCentralizer r p) :=
    hcoe.of_comp_iff.mp hcomp
  have hinv : (e : rankOneCentralizer r p → rankOneMatrixCentralizer r p) ∘ e.symm = id :=
    funext e.apply_symm_apply
  exact
    { toMulEquiv := e
      continuous_toFun := he.continuous
      continuous_invFun := he.continuous_iff.mpr (hinv.symm ▸ continuous_id) }

@[simp] theorem rankOneCentralizerMatrixEquiv_val (r : ℕ) (p : V) (g : rankOneCentralizer r p) :
    (rankOneCentralizerMatrixEquiv r p g).val = g.val.val := rfl

@[simp] theorem rankOneCentralizerMatrixEquiv_symm_val (r : ℕ) (p : V)
    (g : rankOneMatrixCentralizer r p) : ((rankOneCentralizerMatrixEquiv r p).symm g).val.val = g.val := by
  simpa only [rankOneCentralizerMatrixEquiv_val] using
    congrArg Subtype.val ((rankOneCentralizerMatrixEquiv r p).apply_symm_apply g)

/-- The first two ordered exponential coordinates, viewed in the unitary stabilizer. -/
def rankOneStabilizerExp (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) :
    T → rankOneCentralizer r (x, (ρ : ℂ)) :=
  (rankOneCentralizerMatrixEquiv r (x, (ρ : ℂ))).symm ∘
    (rankOneCentralizerExp r x ρ).prodExp (⇑(rankOneCentralizerLieBasis r x ρ hρ))

private theorem prodExp_rankOne_append (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (t u : T) :
    (rankOneUnitaryExp r).prodExp (⇑(rankOneUnitaryLieBasis r x ρ hρ)) (Fin.append t u) =
      (rankOneStabilizerExp r x ρ hρ t).val * rankOneTransverseExp r x ρ hρ u := by
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, rankOneStabilizerExp, Function.comp_apply,
    rankOneCentralizerMatrixEquiv_symm_val, rankOneTransverseExp, IsExpLieAlgebra.val_prodExp]
  let X : Fin 4 → Mat := fun i => rankOneLieDirections r x ρ i
  let f : Fin 4 → Mat := fun i => NormedSpace.exp ((Fin.append t u) i • X i)
  simp_rw [(harrisShelstadRankOneLieBases r x ρ hρ).1, (harrisShelstadRankOneLieBases r x ρ hρ).2]
  change (List.ofFn f).prod = _
  rw [← Fin.append_castAdd_natAdd (m := 2) (n := 2) (f := f), List.ofFn_fin_append, List.prod_append]
  simp only [f, X, Fin.append_left, Fin.append_right, prodExpVal, rankOneCentralizerDirections]
  rfl

private theorem mem_rankOne_append_ball {a : ℝ} (ha : 0 < a) (t u : T) :
    Fin.append t u ∈ ball (0 : Fin 4 → ℝ) a ↔ t ∈ ball 0 a ∧ u ∈ ball 0 a := by
  simp only [mem_ball, dist_zero_right, pi_norm_lt_iff ha]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd 2 i),
      fun i => by simpa only [Fin.append_right] using h (Fin.natAdd 2 i)⟩
  · rintro ⟨ht, hu⟩
    exact Fin.addCases (fun i => by simpa only [Fin.append_left] using ht i)
      (fun i => by simpa only [Fin.append_right] using hu i)

/-- The image of the four-dimensional ordered exponential box is the product of the
stabilizer image and the transverse exponential image. -/
def HarrisShelstadRankOneProductBoxStatement : Prop :=
  ∀ (r : ℕ) (x ρ : ℝ) (hρ : ρ ≠ 0) (a : ℝ), 0 < a →
    (rankOneUnitaryExp r).prodExp (⇑(rankOneUnitaryLieBasis r x ρ hρ)) '' ball 0 a =
      quotientLocalProduct (rankOneCentralizer r (x, (ρ : ℂ)))
        (rankOneStabilizerExp r x ρ hρ '' ball 0 a) (rankOneTransverseExp r x ρ hρ '' ball 0 a)

theorem harrisShelstadRankOneProductBox : HarrisShelstadRankOneProductBoxStatement := by
  intro r x ρ hρ a ha
  ext g
  constructor
  · rintro ⟨v, hv, rfl⟩
    let t : T := fun i => v (Fin.castAdd 2 i)
    let u : T := fun i => v (Fin.natAdd 2 i)
    have he : Fin.append t u = v := Fin.append_castAdd_natAdd
    have hb := (mem_rankOne_append_ball ha t u).mp (he.symm ▸ hv)
    refine ⟨⟨rankOneStabilizerExp r x ρ hρ t, rankOneTransverseExp r x ρ hρ u⟩,
      ⟨mem_image_of_mem _ hb.1, mem_image_of_mem _ hb.2⟩, ?_⟩
    rw [← he, prodExp_rankOne_append]
  · rintro ⟨⟨_, _⟩, ⟨⟨t, ht, rfl⟩, ⟨u, hu, rfl⟩⟩, rfl⟩
    exact ⟨Fin.append t u, (mem_rankOne_append_ball ha t u).mpr ⟨ht, hu⟩,
      prodExp_rankOne_append r x ρ hρ t u⟩

end Langlands.Shimura.KottwitzReal
