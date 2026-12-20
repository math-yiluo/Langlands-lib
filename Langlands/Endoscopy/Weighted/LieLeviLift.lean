import Langlands.Endoscopy.Weighted.LieCompactCharacter

/-! # Lifting adjoint cocharacters for a standard Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality TwistedConjugacy ClassFieldTheory.Local GaloisCohomology.Local
open StableOrbit LieOrbitFactor Ramification.Local Nonstandard ConnectedCentreDatum
open groupCohomology Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u v w r s t l m i j


section
variable (D G : BasedDatum) (e : D.base.support ↪ G.base.support)

/-- The inclusion of the root lattice of a standard Levi in the ambient
root lattice, in compatible simple root coordinates. -/
def lieLeviRoots : Q D →ₗ[ℤ] Q G :=
  D.base.toWeightBasisInt.constr ℤ (fun i => G.base.toWeightBasisInt (e i))

/-- Projection setting the complementary simple roots to zero. -/
def lieLeviProjection : Q G →ₗ[ℤ] Q D :=
  G.base.toWeightBasisInt.constr ℤ (Function.extend e D.base.toWeightBasisInt 0)

theorem lieLeviProjection_roots (x : Q D) :
    lieLeviProjection D G e (lieLeviRoots D G e x) = x := by
  have h : (lieLeviProjection D G e).comp (lieLeviRoots D G e) = LinearMap.id := by
    apply D.base.toWeightBasisInt.ext
    intro i
    rw [LinearMap.comp_apply, lieLeviRoots, Module.Basis.constr_basis, lieLeviProjection,
      Module.Basis.constr_basis, e.injective.extend_apply]
    rfl
  exact DFunLike.congr_fun h x

/-- Restriction of an enlarged cocharacter to the adjoint root lattice. -/
def lieAdjointCochar : Y D →ₗ[ℤ] Module.Dual ℤ (Q D) :=
  (LinearMap.inl ℤ (Q D) D.X).dualMap

/-- A lift from the enlarged pinned torus to the ambient adjoint torus.
The choice of projection does not require Galois equivariance. -/
def lieLeviLift : Y D →ₗ[ℤ] Module.Dual ℤ (Q G) :=
  (lieLeviProjection D G e).dualMap.comp (lieAdjointCochar D)

theorem lieLeviLift_apply (b : Y D) (x : Q D) :
    lieLeviLift D G e b (lieLeviRoots D G e x) = b (x, 0) := by
  change b (lieLeviProjection D G e (lieLeviRoots D G e x), 0) = _
  rw [lieLeviProjection_roots]

theorem lieLeviLift_simple (b : Y D) (i : D.base.support) :
    lieLeviLift D G e b (G.base.toWeightBasisInt (e i)) = b (root D i) := by
  have h : D.base.toWeightBasisInt i = D.datum.rootSpanMem ℤ i :=
    Subtype.ext (D.base.coe_toWeightBasisInt_apply i)
  have k := lieLeviLift_apply D G e b (D.base.toWeightBasisInt i)
  rw [lieLeviRoots, Module.Basis.constr_basis, h] at k
  exact k

end

namespace LieAmbientPinning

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
  (G : BasedDatum) (e : D.base.support ↪ G.base.support)
  (U J : Type*) [CommGroup U] [Group J] [MulDistribMulAction (K ≃ₐ[F] K) U]

/-- Construct the ambient pinning using simple root coordinates on the
adjoint torus of the Levi. The action on ambient simple root coordinates is
unramified. Equality after projection is stable under geometric Galois action. -/
def ofStandardLevi
    (adjoint : S →* J) (kernel : adjoint.ker = Subgroup.center S)
    (pinned : P →* J) (restrict : ∀ a, pinned (L.i a) = adjoint (L.pin a))
    (kill : ∀ z, pinned (L.zp z) = 1)
    (project : U →* J)
    (action : Representation ℤ (E ≃ₐ[F] E) (Module.Dual ℤ (Q G)))
    (fixed : ∀ (g : inertia O F) m i,
      action g.val m (G.base.toWeightBasisInt i) = m (G.base.toWeightBasisInt i))
    (eval : (unitsRepresentation F E) →+ Module.Dual ℤ (Q G) →+ Additive U)
    (equivariant : ∀ (τ : K ≃ₐ[F] K) z m, τ • (eval z m).toMul =
      (eval ((unitsRepresentation F E).ρ (τ.restrictNormal E) z)
        (action (τ.restrictNormal E) m)).toMul)
    (stable : ∀ (τ : K ≃ₐ[F] K) u p, project u = pinned p → project (τ • u) = pinned (τ • p))
    (torus : (D.base.support → Eˣ) →* J)
    (ambient : ∀ z m, project (eval z m).toMul = torus (fun i =>
      (Additive.toMul (show Additive Eˣ from z)) ^ (m (G.base.toWeightBasisInt (e i)))))
    (levi : ∀ z b, pinned (I.pinEval z b).toMul = torus (fun i =>
      (Additive.toMul (show Additive Eˣ from z)) ^ (b (root D i)))) :
    LieAmbientPinning O T D L I (Module.Dual ℤ (Q G)) U J where
  adjoint := adjoint
  kernel := kernel
  pinned := pinned
  restrict := restrict
  kill := kill
  project := project
  action := action
  unramified g m := G.base.toWeightBasisInt.ext (fixed g m)
  eval := eval
  equivariant := equivariant
  lifts b := by
    refine ⟨lieLeviLift D G e b, fun z g => ?_⟩
    have surj : Function.Surjective (fun τ : K ≃ₐ[F] K => τ.restrictNormal E) :=
      AlgEquiv.restrictNormalHom_surjective K
    obtain ⟨τ, hτ⟩ := surj g
    change τ.restrictNormal E = g at hτ
    let u := (unitsRepresentation F E).ρ g⁻¹ z
    have hu : (unitsRepresentation F E).ρ g u = z := by
      unfold u
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have h : project (eval u (lieLeviLift D G e b)).toMul = pinned (I.pinEval u b).toMul := by
      rw [ambient, levi]
      simp only [lieLeviLift_simple]
    have h' := stable τ _ _ h
    rw [equivariant, I.pinGalois, hτ, hu] at h'
    exact h'

end LieAmbientPinning
end Langlands.Endoscopy.Weighted
