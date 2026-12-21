import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.GroupScheme.AlgebraicFundamentalGroup

/-! # The invariant `inv(γ_H, γ_G)` and the factor `Δ_III₁` of Langlands–Shelstad (3.4)

For a quasi-split `G`, a maximal torus `T` and a simply connected cover `G_sc` of the derived
group (an `AlgebraicFundamentalGroup.Choice`), the class in `H¹(F, T_sc)` of the cocycle
`σ ↦ h σ(h)⁻¹`, where `h ∈ G_sc(K)` conjugates `γ_G ∈ G(F)` to `γ_T ∈ T(F)` (the image of `γ_H`
under an admissible isomorphism), and its Tate–Nakayama pairing with the image of `s_T` in the dual
of `T_sc`. Here `K` is a separable closure of `F`, so `Aut(K/F)` is the absolute Galois group.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

section Points

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- The map `G_sc(K) → G(K)` of the simply connected cover of the derived group. -/
abbrev coverPoints :
    affinePoints a.cover (CommAlgCat.of F K) →* affinePoints G (CommAlgCat.of F K) :=
  affinePointsTarget a.cover (a.covering ≫ a.derivedInclusion) (CommAlgCat.of F K)

/-- The map `T(K) → G(K)` of the maximal torus. -/
abbrev torusPoints :
    affinePoints a.torus.toGrp (CommAlgCat.of F K) →* affinePoints G (CommAlgCat.of F K) :=
  affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K)

/-- The map `T_sc(K) → G_sc(K)` of the preimage of `T` in the simply connected cover. -/
abbrev scTorusPoints :
    affinePoints a.scTorus.toGrp (CommAlgCat.of F K) →* affinePoints a.cover (CommAlgCat.of F K) :=
  affinePointsTarget a.scTorus.toGrp a.scInclusion (CommAlgCat.of F K)

/-- A cocycle `z` of `Aut(K/F)` in `T_sc(K)` represents `inv(γ_H, γ_G)` of Langlands–Shelstad
(3.4) for the `F`-points `γ_G ∈ G(F)` and `γ_T ∈ T(F)` (the image of `γ_H`): there is
`h ∈ G_sc(K)` with `h γ_G h⁻¹ = γ_T` in `G(K)` and `z(σ) = h σ(h)⁻¹` in `G_sc(K)`. -/
def IsInvariantCocycle (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K))) : Prop :=
  ∃ h : affinePoints a.cover (CommAlgCat.of F K),
    coverPoints F K a h * GaloisPoint.extend F K G γG * (coverPoints F K a h)⁻¹ =
        torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) ∧
      ∀ σ : K ≃ₐ[F] K, scTorusPoints F K a (z.val σ) = h * (σ • h)⁻¹

/-- `c ∈ H¹(F, T_sc)` is `inv(γ_H, γ_G)` of Langlands–Shelstad (3.4): it is the class of a
locally constant cocycle satisfying `IsInvariantCocycle`. -/
def IsInvariantClass (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (c : TorusH1 F K a.scTorus) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val), IsInvariantCocycle F K a γG γT z ∧ lcClass z hz = c

/-- The image of `s_T ∈ \hat T = Hom(X_*(T_K), ℂ^×)` in the dual torus `\hat T / Z(\hat G)` of
`T_sc`: restriction along `X_*(T_sc,K) → X_*(T_K)`. -/
def scRestriction (sT : Multiplicative (a.lattice K) →* ℂˣ) :
    Multiplicative (a.scLattice K) →* ℂˣ :=
  sT.comp (AddMonoidHom.toMultiplicative (a.corootMap K).toAddMonoidHom)

end Points

section Pairing

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- `v = Δ_III₁(γ_H, γ_G) = ⟨inv(γ_H, γ_G), s_T⟩⁻¹` (Langlands–Shelstad (3.4), quasi-split `G`):
the Tate–Nakayama pairing (`HasTorusValue`) of a class `inv(γ_H, γ_G) ∈ H¹(F, T_sc)` with the
`Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)` is `v⁻¹`. -/
def IsDeltaIIIOneValue (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (v : ℂˣ) : Prop :=
  ∃ (c : TorusH1 F K a.scTorus) (κ : fixedDual (torusAction F K a.scTorus)),
    IsInvariantClass F K a γG γT c ∧ κ.val = scRestriction F K a sT ∧
      HasTorusValue F K a.scTorus κ c v⁻¹

/-- The Tate–Nakayama pairing of a class in `H¹(F, T)` with an `Aut(K/F)`-fixed point of the dual
torus has exactly one value, by local duality for tori (`torusDuality`). -/
theorem existsUnique_hasTorusValue (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) :
    ∃! v : ℂˣ, HasTorusValue F K T κ y v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K T hT
  exact ⟨e (component _ κ) y, (he κ y _).1 rfl, fun w hw => ((he κ y w).2 hw).symm⟩

/-- Given a class `inv(γ_H, γ_G)` and an `Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)`,
`Δ_III₁` has a value. -/
theorem exists_isDeltaIIIOneValue (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (c : TorusH1 F K a.scTorus)
    (hc : IsInvariantClass F K a γG γT c) (κ : fixedDual (torusAction F K a.scTorus))
    (hκ : κ.val = scRestriction F K a sT) :
    ∃ v, IsDeltaIIIOneValue F K a γG γT sT v := by
  obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K a.scTorus a.scPreimage_isTorus κ c
  exact ⟨w⁻¹, c, κ, hc, hκ, by rwa [inv_inv]⟩

open Classical in
/-- `Δ_III₁(γ_H, γ_G)` of Langlands–Shelstad (3.4) for quasi-split `G`, as a total function:
a value satisfying `IsDeltaIIIOneValue`, and `1` when there is none. -/
def deltaIIIOne (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) : ℂˣ :=
  if h : ∃ v, IsDeltaIIIOneValue F K a γG γT sT v then h.choose else 1

/-- When `Δ_III₁` has a value, `deltaIIIOne` is one. -/
theorem isDeltaIIIOneValue_deltaIIIOne (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (h : ∃ v, IsDeltaIIIOneValue F K a γG γT sT v) :
    IsDeltaIIIOneValue F K a γG γT sT (deltaIIIOne F K a γG γT sT) := by
  classical
  unfold deltaIIIOne
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

end Pairing

end Langlands.Endoscopy.TransferFactor
