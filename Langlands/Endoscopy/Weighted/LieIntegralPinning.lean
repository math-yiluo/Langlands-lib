import Langlands.Endoscopy.Weighted.LieCompactCharacter
import Langlands.GroupScheme.IntegralModel.SplitIntegralPoints
import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # An integral conjugating element over the base field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality TwistedConjugacy ClassFieldTheory.Local GaloisCohomology.Local
open StableOrbit LieOrbitFactor Ramification.Local Nonstandard ConnectedCentreDatum
open GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u v w r s t l m i j

variable {F E K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] [Field K] [Algebra F K] [IsSepClosure F K] [Algebra E K]
  [IsScalarTower F E K] (O : LocalField.TopologicalData F E)
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (D : BasedDatum.{i,j,j})

variable {S : Type v} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type w} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  {P₀ : Type r} {P : Type s} {B : Type t} {Z : Type l} {C : Type m}
  [CommGroup P₀] [CommGroup P] [CommGroup B] [CommGroup Z] [CommGroup C]
  [MulDistribMulAction (K ≃ₐ[F] K) P₀] [MulDistribMulAction (K ≃ₐ[F] K) P]
  [MulDistribMulAction (K ≃ₐ[F] K) B] [MulDistribMulAction (K ≃ₐ[F] K) Z]
  (L : LieAuxiliaryTori d hc P₀ P B Z C)
  (I : LieInertiaData O T D L)
  (M Q J : Type*) [AddCommGroup M] [CommGroup Q] [Group J]
  [MulDistribMulAction (K ≃ₐ[F] K) Q]
  (A : LieAmbientPinning O T D L I M Q J)
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (H : LocalFieldIntegralModel F G)

/-- Base change using the integer ring of the splitting field. -/
abbrev lieModelExtension :=
  letI := O.valuativeRel
  letI := O.valuativeExtension
  H.baseChangeValued E

/-- A closed split torus of the integral model over the splitting field.
The geometric map from the ambient torus agrees with its generic fibre
on cocharacter evaluations in the indicated integer coordinates. -/
structure LieIntegralPinning (N : Type u) [Finite N] where
  incl : Q →* affinePoints G (CommAlgCat.of F K)
  equivariant : ∀ (τ : K ≃ₐ[F] K) q, incl (τ • q) = GaloisPoint.conjugate F K G τ (incl q)
  torus : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group
  closed : IsClosedSubgroup torus
  coords : M →+ (N → ℤ)
  evaluation : ∀ (z : unitsRepresentation F E) m,
    incl (A.eval z m).toMul = GaloisPoint.relativeExtend F E K G (baseChangeCoeffEquiv F E G
      ((lieModelExtension O H).genericSplitTorusValue torus
        (fun n => (Additive.toMul (show Additive Eˣ from z)) ^ (coords m n))))

namespace LieIntegralPinning
variable {O T D L I M Q J A H} {N : Type u} [Finite N]
  (U : LieIntegralPinning O T D L I M Q J A H N)

/-- Map integral points over the splitting field to geometric points. -/
def extendedPoints (O : LocalField.TopologicalData F E) (K : Type u) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] (H : LocalFieldIntegralModel F G) :
    Subgroup (affinePoints G (CommAlgCat.of F K)) :=
  (lieModelExtension O H).integralPoints.map ((GaloisPoint.relativeExtend F E K G).comp
    (baseChangeCoeffEquiv F E G).toMonoidHom)

omit [FiniteDimensional F E] [IsSepClosure F K] in
/-- Each integral evaluation is integral over the splitting field. -/
theorem eval_mem (z : unitsRepresentation F E) (hz : z ∈ inertiaUnits O) (m : M) :
    U.incl (A.eval z m).toMul ∈ extendedPoints O K H := by
  rw [U.evaluation]
  refine ⟨_, ?_, rfl⟩
  refine ((lieModelExtension O H).genericSplitTorusValue_mem_integralPoints_iff U.torus
    U.closed _).mpr ?_
  obtain ⟨v, rfl⟩ := hz
  intro n
  refine ⟨v.toMul ^ (U.coords m n), ?_⟩
  rw [map_zpow]
  rfl

variable [IsAffine G.X.left]

omit [FiniteDimensional F E] [IsGalois F E] in
/-- Descent for the image of the integral points, inside geometric points. -/
theorem descend (O : LocalField.TopologicalData F E) (H : LocalFieldIntegralModel F G)
    {q : affinePoints G (CommAlgCat.of F K)} (hq : q ∈ extendedPoints O K H)
    (hf : ∀ τ : K ≃ₐ[F] K, GaloisPoint.conjugate F K G τ q = q) :
    ∃ g ∈ H.integralPoints, GaloisPoint.extend F K G (rationalCoeffEquiv F G g) = q := by
  let := O.valuativeRel
  let := O.valuativeExtension
  let y : GaloisPoint.fixedSubgroup F K G := ⟨q, hf⟩
  let g := (rationalCoeffEquiv F G).symm (GaloisPoint.algebraicDescend F K G y)
  have hg : GaloisPoint.extend F K G (rationalCoeffEquiv F G g) = q := by
    unfold g
    rw [MulEquiv.apply_symm_apply]
    exact GaloisPoint.extend_algebraicDescend F K G y
  refine ⟨g, ?_, hg⟩
  obtain ⟨h, hh, he⟩ := hq
  have he' : GaloisPoint.relativeExtend F E K G (baseChangeCoeffEquiv F E G h) = q := he
  have eq : rationalExtend F E G g = h := by
    apply (baseChangeCoeffEquiv F E G).injective
    apply GaloisPoint.relativeExtend_injective F E K G
    rw [he', ← hg]
    change GaloisPoint.relativeExtend F E K G ((baseChangeCoeffEquiv F E G)
      ((baseChangeCoeffEquiv F E G).symm _)) = _
    rw [MulEquiv.apply_symm_apply]
    apply (GaloisPoint.coordinates F G K).injective
    ext a
    rw [MonoidHom.comp_apply, GaloisPoint.coordinates_relativeExtend, GaloisPoint.coordinates_extend,
      GaloisPoint.coordinates_extend, ← IsScalarTower.algebraMap_apply F E K]
    rfl
  rw [← H.mem_integralPoints_rationalExtend_iff_valued E, eq]
  exact hh

omit [FiniteDimensional F E] in
/-- The fixed ambient element descends to the original integral model. -/
theorem integral {q : Q} (hq : q ∈ A.fixedUnits) :
    ∃ g ∈ H.integralPoints, GaloisPoint.extend F K G (rationalCoeffEquiv F G g) = U.incl q := by
  refine descend O H ?_ (fun τ => by rw [← U.equivariant, hq.2 τ])
  change q ∈ (extendedPoints O K H).comap U.incl
  refine Subgroup.mem_closure.mp hq.1 ((extendedPoints O K H).comap U.incl) ?_
  rintro _ ⟨z, m, hz, rfl⟩
  exact U.eval_mem z hz m

/-- A single element of the integral model produces a nontrivial multiplier
for every point, for the forward conjugation convention. -/
theorem exists_conjugation [MulAction (rationalPoints G) V]
    (act : ∀ (g : rationalPoints G) (q : Q) (t : S),
      GaloisPoint.extend F K G (rationalCoeffEquiv F G g) = U.incl q →
      A.project q = A.adjoint t → ∀ y : V, g • y = t • y)
    (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (TorusPointsTensorGalois.baseChanged F E T).toGrp)
    (s : fixedDual (torusAction F K T))
    (hχ : d.χ = lieTorusCharacter F K T hT s⁻¹)
    (σ : E ≃ₐ[F] E) (hσ : σ ∈ inertia O F) (w : D.datum.weylGroup)
    (hw : ∀ b, I.twisted σ⁻¹ b = (weylEquiv D w).val.coweightMap b)
    (hr : w ∉ dualRootWeyl D (I.dualPoint s)) :
    ∃ g ∈ H.integralPoints, ∃ ζ : ℂˣ, ζ ≠ 1 ∧
      ∀ y : V, d.factor (g • y) = (ζ : ℂ) * d.factor y := by
  obtain ⟨q, hq, t, ht, hn⟩ := A.exists_nontrivial hT hE s hχ σ hσ w hw hr
  obtain ⟨g, hg, he⟩ := U.integral hq
  refine ⟨g, hg, d.adjointCharacter hc t, hn, fun y => ?_⟩
  rw [act g q t.val he ht, d.factor_adjoint hc t]

end LieIntegralPinning
end Langlands.Endoscopy.Weighted
