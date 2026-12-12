import Langlands.BaseChange.Unitary.SimilitudeRegularParameter
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Stable parameters for ordered norms -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

section Stable

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

theorem SimilitudeStablyConjugate.refl (x : G.affinePoints (CommAlgCat.of k F)) :
    SimilitudeStablyConjugate x x :=
  ⟨1, Subgroup.mem_top _, by simp⟩

theorem SimilitudeStablyConjugate.symm {x y : G.affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate x y) : SimilitudeStablyConjugate y x :=
  IsTwistedConjugate.symm h

theorem SimilitudeStablyConjugate.trans {x y z : G.affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate x y) (h' : SimilitudeStablyConjugate y z) :
    SimilitudeStablyConjugate x z :=
  IsTwistedConjugate.trans h h'

private theorem affinePointsTarget_geometric (j : G ⟶ H)
    (g : G.affinePoints (CommAlgCat.of k F)) :
    geometricPointMap H (G.affinePointsTarget j (CommAlgCat.of k F) g) =
      G.affinePointsTarget j (CommAlgCat.of k (AlgebraicClosure F)) (geometricPointMap G g) :=
  DFunLike.congr_fun (G.affinePointsTarget_naturality j _) g

theorem SimilitudeStablyConjugate.map {x y : G.affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate x y) (j : G ⟶ H) :
    SimilitudeStablyConjugate (G.affinePointsTarget j (CommAlgCat.of k F) x)
      (G.affinePointsTarget j (CommAlgCat.of k F) y) := by
  obtain ⟨c, _, hc⟩ := h
  let e := G.affinePointsTarget j (CommAlgCat.of k (AlgebraicClosure F))
  refine ⟨e c, Subgroup.mem_top _, ?_⟩
  rw [affinePointsTarget_geometric, affinePointsTarget_geometric]
  simpa only [MonoidHom.id_apply, map_mul, map_inv, e] using congrArg e hc

end Stable

section Weil

variable {k L F : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]
  [FiniteDimensional k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
local notation "j" => AffineWeil.unit k L G

/-- Evaluating the Weil restriction by a coefficient embedding retracts the
diagonal point map. -/
theorem stablyConjugate_weilUnit_iff (x y : G.affinePoints (CommAlgCat.of k F)) :
    SimilitudeStablyConjugate (G.affinePointsTarget j (CommAlgCat.of k F) x)
      (G.affinePointsTarget j (CommAlgCat.of k F) y) ↔ SimilitudeStablyConjugate x y := by
  refine ⟨?_, fun h => h.map j⟩
  rintro ⟨c, _, hc⟩
  let Ω := AlgebraicClosure F
  let A := CommAlgCat.of k Ω
  let e : L →ₐ[k] Ω := IsAlgClosed.lift
  let p : L ⊗[k] Ω →ₐ[k] Ω :=
    Algebra.TensorProduct.lift e (AlgHom.id k Ω) fun _ _ => Commute.all _ _
  let r : (H).affinePoints A →* G.affinePoints A :=
    (G.affinePointMap (CommAlgCat.ofHom p)).comp (AffineWeil.unitGroundPointsEquiv k L G A)
  have hr (z : G.affinePoints A) : r (G.affinePointsTarget j A z) = z := by
    change G.affinePointMap (CommAlgCat.ofHom p)
      (AffineWeil.unitGroundPointsEquiv k L G A (G.affinePointsTarget j A z)) = z
    rw [AffineWeil.unitGroundPointsEquiv_unit]
    change G.affinePointMap (CommAlgCat.ofHom p) (G.affinePointMap
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Ω →ₐ[k] L ⊗[k] Ω)) z) = z
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp, show
      CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Ω →ₐ[k] L ⊗[k] Ω) ≫
        CommAlgCat.ofHom p = 𝟙 A by
          ext z
          simp [p]
          rfl, affinePointMap_id, MonoidHom.id_apply]
  refine ⟨r c, Subgroup.mem_top _, ?_⟩
  rw [MonoidHom.id_apply, affinePointsTarget_geometric, affinePointsTarget_geometric] at hc
  dsimp only [A, Ω] at hr
  simpa only [MonoidHom.id_apply, map_mul, map_inv, hr] using congrArg r hc

/-- The generator acts with the same period on every test algebra of the
restricted group. -/
theorem iterate_weilGenerator (σ : L ≃ₐ[k] L) {l : ℕ} (hσ : σ ^ l = 1)
    (A : CommAlgCat (CommRingCat.of k)) (x : (H).affinePoints A) :
    ((⇑((H).affinePointsTarget (unitGaloisAut k L G σ).asIso.hom A))^[l]) x = x := by
  let e := AffineWeil.unitGroundPointsEquiv k L G A
  let θ := (H).affinePointsTarget (unitGaloisAut k L G σ).asIso.hom A
  change ((⇑θ)^[l]) x = x
  have h (r : ℕ) : e (((⇑θ)^[r]) x) = TensorGaloisPoint.conjugate k L A G (σ ^ r) (e x) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', show e (θ (((⇑θ)^[r]) x)) =
        TensorGaloisPoint.conjugate k L A G σ (e (((⇑θ)^[r]) x)) from
          AffineWeil.unitGaloisAction_groundPoints k L G σ A _,
        ih, pow_succ', TensorGaloisPoint.conjugate_mul]
  apply e.injective
  rw [h, hσ, TensorGaloisPoint.conjugate_one]

end Weil

section OrderedNorm

private theorem similitudeOrderedNorm_succ {X : Type} [Group X] (θ : X →* X)
    (r : ℕ) (x : X) :
    similitudeOrderedNorm θ (r + 1) x = similitudeOrderedNorm θ r x * ((⇑θ)^[r]) x := by
  simp [similitudeOrderedNorm, List.range_succ]

/-- An ordered norm changes by ordinary conjugation when the twist has
completed its period. -/
theorem similitudeOrderedNorm_twistedConj {X : Type} [Group X] (θ : X →* X)
    (l : ℕ) (x u : X) (h : ((⇑θ)^[l]) x = x) :
    similitudeOrderedNorm θ l (twistedConj θ x u) =
      x⁻¹ * similitudeOrderedNorm θ l u * x := by
  have norm (r : ℕ) : similitudeOrderedNorm θ r (twistedConj θ x u) =
      x⁻¹ * similitudeOrderedNorm θ r u * ((⇑θ)^[r]) x := by
    induction r with
    | zero => simp [similitudeOrderedNorm]
    | succ r ih =>
      let t : Monoid.End X := θ
      let a := t ^ r
      have ha (z : X) : ((⇑θ)^[r]) z = a z := rfl
      rw [similitudeOrderedNorm_succ, similitudeOrderedNorm_succ, ih,
        Function.iterate_succ_apply, twistedConj_apply]
      simp only [ha, map_mul, map_inv]
      group
  rw [norm, h]

end OrderedNorm

end Langlands.BaseChange.Unitary
