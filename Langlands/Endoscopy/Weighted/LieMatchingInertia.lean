import Langlands.Endoscopy.Weighted.LieRamifiedDatum
import Langlands.Endoscopy.Weighted.LieTermTransport

/-! # Ramification detected on a matching Lie centralizer torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Langlands.Ngo MulAction Multiplicative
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

/-- In the matching coordinates, inertia acts through the ambient Weyl group
on the original torus and trivially on the auxiliary centre. -/
structure LieMatchingInertia : Prop where
  weyl : ∀ σ : inertia O F, ∃ w : D.datum.weylGroup, ∀ y,
    (latticeRepresentation F E T).ρ σ.val⁻¹ (I.identify y) = I.identify (w.val.coweightMap y)
  central : ∀ (σ : inertia O F) (y : Module.Dual ℤ D.X),
    I.twisted σ.val ((LinearMap.snd ℤ (Q D) D.X).dualMap y) =
      (LinearMap.snd ℤ (Q D) D.X).dualMap y

namespace LieMatchingInertia
variable {O T D L I} (R : LieMatchingInertia O T D L I)
omit [IsNonarchimedeanLocalField F] [FiniteDimensional F E]

/-- The centre condition follows from a common central evaluation in the two
tori, injectivity of the pinned central inclusion, and separation of
cocharacters by evaluation over the splitting field. -/
theorem of_commonCentre
    (hw : ∀ σ : inertia O F, ∃ w : D.datum.weylGroup, ∀ y,
      (latticeRepresentation F E T).ρ σ.val⁻¹ (I.identify y) = I.identify (w.val.coweightMap y))
    (hi : Function.Injective L.zp)
    (he : ∀ a b, (∀ z, I.twistEval z a = I.twistEval z b) → a = b)
    (hc : ∀ (z : unitsRepresentation F E) (y : Module.Dual ℤ D.X), ∃ c : Z,
      L.zp c = (I.pinEval z ((LinearMap.snd ℤ (Q D) D.X).dualMap y)).toMul ∧
      L.zq c = (I.twistEval z ((LinearMap.snd ℤ (Q D) D.X).dualMap y)).toMul) :
    LieMatchingInertia O T D L I := by
  refine ⟨hw, fun σ y => he _ _ fun z => ?_⟩
  have surj : Function.Surjective (fun τ : K ≃ₐ[F] K => τ.restrictNormal E) :=
    AlgEquiv.restrictNormalHom_surjective K
  obtain ⟨τ, hτ⟩ := surj σ.val
  change τ.restrictNormal E = σ.val at hτ
  let u := (unitsRepresentation F E).ρ σ.val⁻¹ z
  have hu : (unitsRepresentation F E).ρ σ.val u = z := by
    unfold u
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨c, hp, hq⟩ := hc u y
  obtain ⟨c', hp', hq'⟩ := hc z y
  have h : τ • c = c' := by
    apply hi
    rw [L.zpEquivariant, hp, hp', I.pinGalois, hτ, hu, I.unramified σ]
  have e := congrArg L.zq h
  rw [L.zqEquivariant, hq, hq', I.twistGalois, hτ, hu] at e
  exact congrArg Additive.ofMul e

private theorem weyl_ext {w v : D.datum.weylGroup}
    (he : ∀ y, w.val.coweightMap y = v.val.coweightMap y) : w = v := by
  apply Subtype.ext
  apply RootPairing.Equiv.coweightHom_injective D.datum
  apply MulOpposite.unop_injective
  exact LinearEquiv.ext he

section
omit [IsSepClosure F K]
private theorem original_choose (σ : inertia O F) (y : D.Y) :
    I.original σ.val⁻¹ y = (R.weyl σ).choose.val.coweightMap y := by
  apply I.identify.injective
  rw [I.transport]
  exact (R.weyl σ).choose_spec y

/-- The Weyl coordinates are multiplicative by faithfulness of the
cocharacter action. -/
def weylHom : inertia O F →* D.datum.weylGroup where
  toFun σ := (R.weyl σ).choose
  map_one' := by
    apply weyl_ext
    intro y
    rw [← R.original_choose, Subgroup.coe_one, inv_one, map_one]
    rfl
  map_mul' σ τ := by
    apply weyl_ext
    intro y
    change _ = (R.weyl τ).choose.val.coweightMap ((R.weyl σ).choose.val.coweightMap y)
    rw [← R.original_choose, ← R.original_choose, ← R.original_choose, Subgroup.coe_mul,
      mul_inv_rev, map_mul]
    rfl

theorem original (σ : inertia O F) (y : D.Y) :
    I.original σ.val⁻¹ y = (R.weylHom σ).val.coweightMap y := R.original_choose σ y

theorem twisted (σ : inertia O F) :
    I.twisted σ.val⁻¹ = (weylEquiv D (R.weylHom σ)).val.coweightMap := by
  apply lieAuxiliary_weyl D
  · intro y
    rw [← I.intertwine, R.original]
  · exact R.central σ⁻¹

end

variable (hE : IsSplitTorus (TorusPointsTensorGalois.baseChanged F E T).toGrp)
  (s : fixedDual (torusAction F K T))

include hE in
/-- Transport fixedness of the geometric parameter through the splitting
field and the matching lattice identification. -/
theorem fixes (σ : inertia O F) : FixesDualPoint D (I.dualPoint s) (R.weylHom σ) := by
  intro y
  change s.val (ofAdd (cocharacterLattice.towerExtension F E K T
    (I.identify ((R.weylHom σ).val.coweightMap y)))) = _
  rw [← R.original, I.transport]
  have surj : Function.Surjective (fun τ : K ≃ₐ[F] K => τ.restrictNormal E) :=
    AlgEquiv.restrictNormalHom_surjective K
  obtain ⟨τ, hτ⟩ := surj σ.val⁻¹
  rw [← hτ]
  have eq := cocharacterLattice.towerExtension_galois F E K T hE (τ.restrictNormal E) τ
    (fun u => (τ.restrictNormal_commutes E u).symm) (I.identify y)
  exact (congrArg (fun z => s.val (ofAdd z)) eq).trans (s.property τ _)

variable (b : (kappaRootDatum D (I.dualPoint s)).Base)

/-- Based endoscopic action induced by the actual finite splitting field
coordinates of the centralizer torus. -/
def based : inertia O F →* basedAutomorphisms (kappaRootDatum D (I.dualPoint s)) b :=
  lieBasedAction D (I.dualPoint s) b R.weylHom (R.fixes hE s)

/-- Nontriviality on the based datum supplies an inertia element and the
corresponding auxiliary action needed for compact detection. -/
theorem obstruction (hr : R.based hE s b ≠ 1) :
    ∃ σ : E ≃ₐ[F] E, σ ∈ inertia O F ∧ ∃ w : D.datum.weylGroup,
      (∀ y, I.twisted σ⁻¹ y = (weylEquiv D w).val.coweightMap y) ∧
        w ∉ dualRootWeyl D (I.dualPoint s) := by
  obtain ⟨σ, hσ⟩ := (lieBasedAction_ne_one_iff D (I.dualPoint s) b R.weylHom
    (R.fixes hE s)).mp hr
  exact ⟨σ.val, σ.property, R.weylHom σ, DFunLike.congr_fun (R.twisted σ), hσ⟩

end LieMatchingInertia

namespace LieIntegralPinning

variable {O T D L I}
  {M Q J : Type*} [AddCommGroup M] [CommGroup Q] [Group J]
  [MulDistribMulAction (K ≃ₐ[F] K) Q]
  {A : LieAmbientPinning O T D L I M Q J}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {H : LocalFieldIntegralModel F G}
  {N : Type u} [Finite N]
  (U : LieIntegralPinning O T D L I M Q J A H N)
  [IsAffine G.X.left] [MulAction Q V]

/-- Cancellation for a ramified based endoscopic action, using the same
representatives for the Lie factor and the orbital terms. -/
theorem based_ramified_value_zero
    (act : ∀ (q : Q) (t : S), A.project q = A.adjoint t → ∀ y : V, q • y = t • y)
    (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (TorusPointsTensorGalois.baseChanged F E T).toGrp)
    (s : fixedDual (torusAction F K T))
    (hχ : d.χ = lieTorusCharacter F K T hT s⁻¹)
    (R : LieMatchingInertia O T D L I)
    (b : (kappaRootDatum D (I.dualPoint s)).Base)
    (hr : R.based hE s b ≠ 1)
    (W : LieSumData F) (meas : W.Measures) (f : W.L → V)
    (P : LieOrbitRepresentatives (fixedGroup (K ≃ₐ[F] K) S)
      (orbit S x.val ∩ fixedPoints (K ≃ₐ[F] K) V) (fun c => f (W.point c)))
    (change : ∀ g ∈ H.integralPoints, ∀ q ∈ A.fixedUnits,
      GaloisPoint.extend F K G (rationalCoeffEquiv F G g) = U.incl q →
      ∀ i j, q • f (W.point i) ∈ orbit (fixedGroup (K ≃ₐ[F] K) S) (f (W.point j)) →
        Nonempty (W.TermTransport meas i j)) :
    W.value meas (fun c => d.factor (f (W.point c))) = 0 := by
  obtain ⟨σ, hσ, w, hw, hn⟩ := R.obstruction hE s b hr
  exact U.ramified_value_zero act hT hE s hχ σ hσ w hw hn W meas f P change

end LieIntegralPinning
end Langlands.Endoscopy.Weighted
