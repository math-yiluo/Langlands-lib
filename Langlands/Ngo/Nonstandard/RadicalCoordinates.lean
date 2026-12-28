import Langlands.Ngo.Nonstandard.ColumnIsometry
import Langlands.Ngo.Nonstandard.TateRadicals
import Langlands.Ngo.Support.AffineDimensionSpecialization
import Langlands.AbelianScheme.ChevalleyRanksWellDefinedProof

/-! # Computing the abelian cap quotient from a neutral geometric fibre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry CommGroupScheme AbelianScheme GroupScheme

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {x : X} {T : Modules ℓ X}
    {ω : CondensedQbarPairing ℓ X T} {K : Type u} [Field K] [IsAlgClosed K]
    {P : CommGroupScheme (Spec (.of K))} {d a δ : ℕ}
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}

/-- An intrinsic condition on a quotient used by the cap product.
The kernel is the radical of the given coefficient pairing at this point. -/
def IsRadicalProjection (ω : CondensedQbarPairing ℓ X T) (x : X)
    (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V) : Prop :=
  Function.Surjective q ∧ ∃ B, IsGeometricFiberPairing ℓ X T ω x B ∧
    LinearMap.ker B = LinearMap.ker q

/-- Realization of the same coefficient pairing on the neutral component
of a possibly disconnected geometric group. -/
def RealizesNeutralPairing (P : CommGroupScheme (Spec (.of K)))
    (ω : CondensedQbarPairing ℓ X T) (x : X) : Prop :=
  ∃ (G : CommGroupScheme (Spec (.of K))) (i : G ⟶ P),
    IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i) ∧
    ∃ B, IsGeometricFiberPairing ℓ X T ω x B ∧ RealizesTatePolarization ℓ G B

/-- The projection to the radical quotient, composed with the canonical
linear equivalence to its `ULift` in the same universe, qualifies. -/
theorem IsRadicalProjection.mkQ {B} (hB : IsGeometricFiberPairing ℓ X T ω x B) :
    IsRadicalProjection ω x
      ((ULift.moduleEquiv.symm : _ ≃ₗ[PadicAlgCl ℓ]
        ULift.{u+1} (((fiber ℓ X x).obj T) ⧸ LinearMap.ker B)).toLinearMap.comp
        (LinearMap.ker B).mkQ) := by
  refine ⟨ULift.moduleEquiv.symm.surjective.comp (Submodule.mkQ_surjective _), B, hB, ?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), Submodule.ker_mkQ]

variable [TopologicalSpace.NoetherianSpace X]

/-- For a smooth connected group the affine dimension determines the rank
of every radical quotient of the realized polarization. -/
theorem IsRadicalProjection.of_affineDimension (hq : IsRadicalProjection ω x q)
    (hω : IsAlternatingCoefficientPairing ℓ X T ω) (hℓ : (ℓ : K) ≠ 0)
    (hd : SmoothOfRelativeDimension d P.X.hom) (hc : ConnectedSpace P.X.left)
    (hδ : HasAffineDimension P δ) {B} (hB : IsGeometricFiberPairing ℓ X T ω x B)
    (pol : RealizesTatePolarization ℓ P B) :
    Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = 2 * (d - δ) ∧
      IsTateCoordinate ω d x q := by
  obtain ⟨sur, C, hC, ker⟩ := hq
  have eq := ((condensedQbarPairing ℓ X T ω hω).1 x).unique hB hC
  subst C
  obtain ⟨A, f, hf, e, he⟩ := pol
  have : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d _
  obtain ⟨n, m, -, hn, hm, sum⟩ := (chevalleyDimensionFormula K P d hd
    (GroupScheme.quasiCompact_of_smooth_connected P.toGrp) hc).2 A f hf
  have hnδ := (chevalleyQuotientUniqueness K P).2 δ n hδ ⟨A, f, hf, hn⟩
  obtain ⟨l, hl⟩ := tateCoordinates_of_radical hℓ hd hc hf e he sur ker
  obtain ⟨-, -, -, -, -, -, fin, -, rank⟩ := geometricChevalleyTate K ℓ hℓ P d hd hc A m hm f hf
  refine ⟨Module.Finite.of_surjective l.toLinearMap l.surjective, ?_,
    K, inferInstance, inferInstance, P, A, f, e, l, B, hℓ, hd, hc, hf, hB, he, hl⟩
  rw [l.symm.finrank_eq, rank]
  omega

/-- The prescribed ranks of the whole geometric group may have been computed
using a different representative of its identity component. -/
theorem RealizesNeutralPairing.coordinates (pol : RealizesNeutralPairing P ω x)
    (hω : IsAlternatingCoefficientPairing ℓ X T ω) (hℓ : (ℓ : K) ≠ 0)
    (hd : SmoothOfRelativeDimension d P.X.hom) (ranks : HasChevalleyRanks P a δ)
    (hq : IsRadicalProjection ω x q) :
    Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = 2 * (d - δ) ∧
      IsTateCoordinate ω d x q := by
  obtain ⟨G, i, hi, B, hB, hG⟩ := pol
  have hs := SmoothOfRelativeDimension.smooth d P.X.hom
  obtain ⟨⟨A, f, hf, -, hn⟩, -⟩ := GeometricChevalley.on_component (i := i) hi hs ranks
  have : IsOpenImmersion (CommGroupScheme.hom i) := hi.isOpenImmersion
  have hd' : SmoothOfRelativeDimension d G.X.hom := by
    rw [← Over.w (CommGroupScheme.groupHom i).hom.hom]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (CommGroupScheme.hom i ≫ P.X.hom))
  exact hq.of_affineDimension hω hℓ hd'
    (RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent hi)
    ⟨A, f, hf, hn⟩ hB hG

end Langlands.Ngo.Nonstandard
