import Langlands.BaseChange.Unitary.SimilitudeGeometricGramInvariant
import Langlands.BaseChange.Unitary.SimilitudeTwistedStableConjugator

/-! # Transport of stabilizer equations to the algebra model -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section Transport

variable {G H G' H' Γ : Type} [Group G] [Group H] [Group G'] [Group H']

private theorem transport_stabilizer (e : G ≃* G') (f : H ≃* H')
    (i : G →* H) (i' : G' →* H') (θ : H →* H) (θ' : H' →* H')
    (A : Γ → H →* H) (A' : Γ → H' →* H') (l : ℕ)
    (hi : ∀ t, f (i t) = i' (e t)) (ht : ∀ x, f (θ x) = θ' (f x))
    (ha : ∀ ρ x, f (A ρ x) = A' ρ (f x))
    (P : Γ → G' → Prop) (Q : G' → Prop) (g : G) (y z : H) :
    (∃ c h : H, c⁻¹ * i g * c = similitudeOrderedNorm θ l y ∧ h⁻¹ * y * θ h = z ∧
      ∀ ρ : Γ, ∃ t : twistedCentralizer (MonoidHom.id _) g,
        P ρ (e t.val) ∧ Q (e t.val) ∧ h * (A ρ h)⁻¹ = c⁻¹ * i t.val * c) ↔
    (∃ c h : H', c⁻¹ * i' (e g) * c = similitudeOrderedNorm θ' l (f y) ∧
      h⁻¹ * f y * θ' h = f z ∧ ∀ ρ : Γ, ∃ t : G', t⁻¹ * e g * t = e g ∧
        P ρ t ∧ Q t ∧ h * (A' ρ h)⁻¹ = c⁻¹ * i' t * c) := by
  refine f.toEquiv.exists_congr fun c => f.toEquiv.exists_congr fun h => ?_
  refine and_congr ?_ (and_congr ?_ (forall_congr' fun ρ => ?_))
  · rw [← f.injective.eq_iff, map_mul, map_mul, map_inv, hi]
    have he : f (similitudeOrderedNorm θ l y) = similitudeOrderedNorm θ' l (f y) :=
      similitudeOrderedNorm_map f.toMonoidHom ht l y
    rw [he]
    exact Iff.rfl
  · rw [← f.injective.eq_iff, map_mul, map_mul, map_inv, ht]
    exact Iff.rfl
  · rw [Subtype.exists]
    refine e.toEquiv.exists_congr fun t => ?_
    change (∃ _ : t⁻¹ * g * t = g, P ρ (e t) ∧ Q (e t) ∧
      h * (A ρ h)⁻¹ = c⁻¹ * i t * c) ↔ _
    rw [exists_prop]
    refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    · rw [← e.injective.eq_iff, map_mul, map_mul, map_inv]
      exact Iff.rfl
    · rw [← f.injective.eq_iff, map_mul, map_inv, ha, map_mul, map_mul, map_inv, hi]
      exact Iff.rfl

end Transport

variable {k B F E K P : Type} [Field k] [Ring B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)
  (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  [Field K] [Field P] [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]

local notation "G" => globalSimilitudeGroup b s
local notation "H" => restrictedSimilitudeGroup b s L
local notation "T[" R "]" => CommAlgCat.of k R
local notation "U[" R "]" => upperGramPoints b s L R
local notation "V[" R "]" => affinePointsEquiv b s (T[R])
local notation "j" => (G).affinePointsTarget (AffineWeil.unit k L G) (T[E])
local notation "g₀[" g "]" => s.basePointsEquiv.symm (V[k] g)
local notation "gE[" g "]" => (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k E)) g
local notation "ι" => IsScalarTower.toAlgHom k F E
local notation "act[" ρ "]" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom ρ)
local notation "φ" => tensorMap k L ι
local notation "FE" => L ⊗[k] E

private theorem principal_equiv (g : RationalGroupPoints k G) :
    V[E] gE[g] = s.diagonalPoints E g₀[g] := by
  let f := CommAlgCat.ofHom (Algebra.ofId k E)
  refine (affinePointsEquiv_naturality b s f g).trans ?_
  have hg := s.basePointsEquiv.apply_symm_apply (V[k] g)
  exact (congrArg (s.pointsMap f.hom) hg.symm).trans (s.pointsMap_diagonalPoints f.hom g₀[g])

theorem stabilizer_equations_iff (σ : L ≃ₐ[k] L) (l : ℕ) (g : RationalGroupPoints k G)
    (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g₀[g]) (y z : (H).affinePoints (T[F]))
    (p : (CentralizerAlgebra k K P E)ˣ) :
    let θ := (H).affinePointsTarget (AffineWeil.unitGaloisAction k L G σ) (T[E])
    let Y := (H).affinePointMap (CommAlgCat.ofHom ι) y
    let Z := (H).affinePointMap (CommAlgCat.ofHom ι) z
    (∃ c h : (H).affinePoints (T[E]), c⁻¹ * (j) (gE[g]) * c = similitudeOrderedNorm θ l Y ∧
      h⁻¹ * Y * θ h = Z ∧ ∀ ρ : E ≃ₐ[F] E,
      ∃ t : twistedCentralizer (MonoidHom.id _) gE[g],
        (s.baseChange E).underlyingUnit (V[E] t.val) = gramCentralizerMap e
          (p / Units.map (centralizerMap K P act[ρ]).toMonoidHom p) ∧
        (s.baseChange E).multiplier (V[E] t.val) = 1 ∧
        h * ((H).affinePointMap (CommAlgCat.ofHom act[ρ]) h)⁻¹ = c⁻¹ * (j) t.val * c) ↔
    HasGeometricGramInvariant F e σ l (s.pointsMap φ (U[F] y)) (s.pointsMap φ (U[F] z)) p := by
  let θ := (H).affinePointsTarget (AffineWeil.unitGaloisAction k L G σ) (T[E])
  let A := fun ρ : E ≃ₐ[F] E => (H).affinePointMap (CommAlgCat.ofHom act[ρ])
  let i' : (s.baseChange E).similitudes →* (s.baseChange (FE)).similitudes :=
    s.pointsMap (cyclicInclusion k L E)
  let θ' : (s.baseChange (FE)).similitudes →* (s.baseChange (FE)).similitudes :=
    s.pointsMap (coefficientConjugate k L E σ)
  let A' : (E ≃ₐ[F] E) → (s.baseChange (FE)).similitudes →* (s.baseChange (FE)).similitudes :=
    fun ρ => s.pointsMap (tensorMap k L act[ρ])
  refine (transport_stabilizer (V[E]) (U[E]) (j) i' θ θ' A A' l
    (upperGramPoints_unit b s L) (upperGramPoints_twist b s L σ)
    (fun ρ => upperGramPoints_map b s L act[ρ])
    (fun ρ t => (s.baseChange E).underlyingUnit t = gramCentralizerMap e
      (p / Units.map (centralizerMap K P act[ρ]).toMonoidHom p))
    (fun t => (s.baseChange E).multiplier t = 1) gE[g]
    ((H).affinePointMap (CommAlgCat.ofHom ι) y) ((H).affinePointMap (CommAlgCat.ofHom ι) z)).trans ?_
  rw [upperGramPoints_map, upperGramPoints_map, principal_equiv]
  have hi : i' (s.diagonalPoints E g₀[g]) = s.diagonalPoints (FE) g₀[g] :=
    s.pointsMap_diagonalPoints _ _
  rw [hi]
  exact Iff.rfl

end Langlands.BaseChange.Unitary
