import Langlands.Endoscopy.TransferFactor.ArchCentralFamily
import Langlands.Endoscopy.GeometricTransfer.ArchRawMatching
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Central translates tested by multilinear forms on stable quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w
set_option maxHeartbeats 1000000
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)

/-- A transfer map between the orbital quotients, with the choices and
hypotheses needed to compare it to the raw matching equality. -/
structure Model where
  M : Neutral L.C.D
  h : SourceConverges L.C.D L.C.V
  k : StableConverges L.C.S L.C.W
  R : ∀ δ : L.C.N.rows L.C.E, L.C.N.Representatives L.C.E δ.val
  T : ∀ p : Regular L.C.φ, StableRepresentatives L.C.φ p
  roots : SameRoots (E := L.C.E) L.C.N T
  transfer : I L.C.D M L.C.V h →ₗ[ℂ] SI L.C.S L.C.W k T
  law : (matching L.C.N L.C.D M L.C.S L.C.V L.C.W h k R T L.C.b).IsTransfer transfer
  determines : (matching L.C.N L.C.D M L.C.S L.C.V L.C.W h k R T L.C.b).Determines

namespace Model
variable {L} (B : L.Model)

abbrev Space := SI L.C.S L.C.W B.k B.T

/-- Transfer the translated source class. -/
def fromSource (x : Z) : B.Space :=
  B.transfer ((invariant L.C.D B.M L.C.V B.h).proj (Central.pull L.C.V (L.z x) L.C.f))

/-- Translate the fixed matching test and convert the discriminant convention. -/
def fromTarget (x : Z) : B.Space :=
  let g : (aux L.C.S L.C.W).tests :=
    ⟨L.C.g.val, (SetLike.ext_iff.mp (aux_eq L.C.S L.C.W) _).mpr L.C.g.property⟩
  (stableSpace L.C.S L.C.W B.k B.T).proj
    (twistDet L.C.N • Central.pullAux L.C.S L.C.W (L.w x) g)

def eval (δ : L.C.N.rows L.C.E) : B.Space →ₗ[ℂ] ℂ :=
  (stableSpace L.C.S L.C.W B.k B.T).tests.eval δ.val

/-- Use arbitrary source representatives. Matching against one common
stable sum makes the choice immaterial for this family of translates. -/
theorem eval_fromSource (r : L.Row) (x : Z) :
    B.eval r.δ (B.fromSource x) =
      twistDet L.C.N * ((targetRoot r.δ.val : ℂ) * L.source r x) := by
  let s : L.Row := ⟨r.δ, B.R r.δ, r.T⟩
  have e : L.source s x = L.source r x := by
    apply mul_left_cancel₀ (Units.ne_zero (L.a x))
    rw [← L.target_eq, ← L.target_eq]
    rfl
  rw [← e]
  exact (B.law (Central.pull L.C.V (L.z x) L.C.f) r.δ).trans
    (row_transferSum L.C.N L.C.D B.M L.C.S L.C.V L.C.W B.h B.k B.R B.T L.C.b r.δ _)

theorem fromTarget_eq (x : Z) : B.fromTarget x = (L.a x : ℂ) • B.fromSource x := by
  apply B.determines.eq_of_eval_eq
  intro δ
  let r : L.Row := ⟨δ, B.R δ, B.T δ.val⟩
  let g : (aux L.C.S L.C.W).tests :=
    ⟨L.C.g.val, (SetLike.ext_iff.mp (aux_eq L.C.S L.C.W) _).mpr L.C.g.property⟩
  change stable L.C.S L.C.W B.k B.T δ.val
      (twistDet L.C.N • Central.pullAux L.C.S L.C.W (L.w x) g) =
    B.eval r.δ ((L.a x : ℂ) • B.fromSource x)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, B.eval_fromSource r,
    stable_apply L.C.S L.C.W B.k B.T δ.val _ (B.roots δ)]
  change twistDet L.C.N * ((targetRoot r.δ.val : ℂ) * L.target r x) = _
  rw [L.target_eq]
  ring

/-- Undo the two normalization factors on evaluation. -/
def raw (r : L.Row) : B.Space →ₗ[ℂ] ℂ :=
  (twistDet L.C.N * (targetRoot r.δ.val : ℂ))⁻¹ • B.eval r.δ

theorem raw_fromSource (r : L.Row) (x : Z) : B.raw r (B.fromSource x) = L.source r x := by
  have hn := mul_ne_zero (twistDet_ne_zero L.C.N)
    (Complex.ofReal_ne_zero.mpr (target_pos L.C.E r.δ.val).ne')
  rw [raw, LinearMap.smul_apply, smul_eq_mul, eval_fromSource, ← mul_assoc (twistDet _),
    inv_mul_cancel_left₀ hn]

theorem raw_fromTarget (r : L.Row) (x : Z) : B.raw r (B.fromTarget x) = L.target r x := by
  rw [fromTarget_eq, map_smul, raw_fromSource, smul_eq_mul, L.target_eq]

theorem exists_row {x : Z} (h : B.fromSource x ≠ 0) : ∃ r : L.Row, L.source r x ≠ 0 := by
  by_contra! hzero
  apply h
  apply B.determines.eq_of_eval_eq
  intro δ
  let r : L.Row := ⟨δ, B.R δ, B.T δ.val⟩
  change B.eval r.δ (B.fromSource x) = B.eval r.δ 0
  rw [map_zero, B.eval_fromSource r, hzero r, mul_zero, mul_zero]

end Model
end Local

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  {P : ∀ i, Local (positiveTwistedCentre θ) (K i)} (B : ∀ i, (P i).Model)

theorem translated_form (D : MultilinearMap ℂ (fun i => (B i).Space) ℂ)
    (x : positiveTwistedCentre θ) :
    D (fun i => (B i).fromTarget x) =
      (multiplier (fun i => (P i).a) x : ℂ) * D (fun i => (B i).fromSource x) := by
  simp only [Local.Model.fromTarget_eq, MultilinearMap.map_smul_univ, multiplier_val, smul_eq_mul]

/-- Strong rows suffice even for a functional coupling different places. -/
theorem matchesProducts_iff_forms : MatchesProducts P ↔
    ∀ (D : MultilinearMap ℂ (fun i => (B i).Space) ℂ) (x : positiveTwistedCentre θ),
      D (fun i => (B i).fromTarget x) = D (fun i => (B i).fromSource x) := by
  classical
  constructor
  · intro h D x
    rw [translated_form]
    by_cases hz : ∃ i, (B i).fromSource x = 0
    · obtain ⟨i, hi⟩ := hz
      rw [D.map_coord_zero i hi, mul_zero]
    push Not at hz
    choose r hr using fun i => (B i).exists_row (hz i)
    have hn : ∏ i, (P i).source (r i) x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)
    have e := h r x
    rw [translated_product] at e
    rw [mul_right_cancel₀ hn (e.trans (one_mul _).symm), one_mul]
  · intro h r x
    let D := (MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap (fun i => (B i).raw (r i))
    simpa only [D, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Local.Model.raw_fromTarget, Local.Model.raw_fromSource] using h D x

end Langlands.Endoscopy.TransferFactor.ArchCentral
