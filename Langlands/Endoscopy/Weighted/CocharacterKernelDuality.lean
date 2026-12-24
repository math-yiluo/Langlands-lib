import Langlands.Endoscopy.Weighted.CocharacterPairing
import Langlands.Endoscopy.Weighted.TorusKernelDuality

/-! # Cocharacter evaluation on the geometric kernel torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CocharacterComplex
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Principal LocalDuality Tate groupCohomology ClassFieldTheory.Local GaloisCohomology.Local
open Multiplicative LatticeExponential TorusLogarithm TorusLogCup
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K] [IsGalois F E]
  {W X Y : Type} [Group W] [AddCommGroup X] [AddCommGroup Y]
  {D : CocharacterComplex W X Y} {π : W →* (K ≃ₐ[F] K)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The cocharacter map of a torus killed by the geometric differential. -/
structure KernelMap (D : CocharacterComplex W X Y) (π : W →* (K ≃ₐ[F] K))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  f : cocharacterLattice (baseChanged F K T) →+ X
  equivariant : ∀ w x, f (torusAction F K T (π w) x) = D.act₀ w (f x)
  killed : ∀ x, D.d (f x) = 0

namespace KernelMap
variable (k : D.KernelMap π T) (reg : (W → Dual Y) → Prop)

/-- Pull the geometric Galois action back to the acting group. -/
def action (π : W →* (K ≃ₐ[F] K)) (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    torusActions W (geometricDual F K T) := dualAction ((torusAction F K T).comp π)

theorem eqv (w : W) (b : Dual X) :
    dualMap k.f ((D.dual reg).act₁ w b) = action π T w (dualMap k.f b) := by
  apply MonoidHom.ext
  intro x
  change b (ofAdd (D.act₀ w⁻¹ (k.f x.toAdd))) =
    b (ofAdd (k.f (torusAction F K T (π w⁻¹) x.toAdd)))
  rw [k.equivariant]

theorem trivial_d (b : Dual Y) : dualMap k.f ((D.dual reg).d b) = 1 := by
  apply MonoidHom.ext
  intro x
  change b (ofAdd (D.d (k.f x.toAdd))) = 1
  rw [k.killed, ofAdd_zero, map_one]

variable (hE : IsSplitTorus (baseChanged F E T).toGrp)
  (onto : Function.Surjective ((AlgEquiv.restrictNormalHom E).comp π))

include hE onto in
/-- Surjectivity on the splitting field suffices to detect fixed dual points. -/
theorem fixed (b : geometricDual F K T) (hb : ∀ w, action π T w b = b) :
    b ∈ fixedDual (torusAction F K T) := by
  intro σ x
  obtain ⟨z, rfl⟩ := cocharacterLattice.towerExtension_bijective F E K T hE |>.surjective x
  obtain ⟨w, hw⟩ := onto (σ.restrictNormal E)
  have ha : torusAction F K T σ (cocharacterLattice.towerExtension F E K T z) =
      torusAction F K T (π w) (cocharacterLattice.towerExtension F E K T z) := by
    have h (τ : K ≃ₐ[F] K) := cocharacterLattice.towerExtension_galois F E K T hE
      (τ.restrictNormal E) τ (fun a => (τ.restrictNormal_commutes E a).symm) z
    change (π w).restrictNormal E = σ.restrictNormal E at hw
    unfold torusAction
    rw [← h, ← h (π w), hw]
  rw [ha]
  have e := DFunLike.congr_fun (hb w⁻¹) (ofAdd (cocharacterLattice.towerExtension F E K T z))
  change b (ofAdd (torusAction F K T (π (w⁻¹)⁻¹) (cocharacterLattice.towerExtension F E K T z))) =
    b (ofAdd (cocharacterLattice.towerExtension F E K T z)) at e
  rw [inv_inv] at e
  exact e

private def lifted {Z : Type} [AddCommGroup Z] [Module IntegralScalar.{0} Z] (l : Z →+ ℤ) :
    Z →ₗ[IntegralScalar.{0}] IntegralScalar.{0} :=
  let g : Z →+ IntegralScalar.{0} := AddMonoidHom.mk' (fun z => ULift.up (l z)) (by
    intro x y
    rw [map_add]
    rfl)
  { toAddHom := g.toAddHom
    map_smul' := fun r z => map_intCast_smul g IntegralScalar.{0} IntegralScalar.{0} r.down z }

/-- Restrict both the logarithm and its integral period along the cocharacters
    extended from the splitting field. -/
def projection (hE : IsSplitTorus (baseChanged F E T).toGrp) :
    PeriodProjection (D.exponential reg) ((AlgEquiv.restrictNormalHom E).comp π)
      (latticeRepresentation F E T) where
  log := formMap (k.f.comp (cocharacterLattice.towerExtension F E K T))
  equivariant w s x := by
    have hg := cocharacterLattice.towerExtension_galois F E K T hE
      ((π w⁻¹).restrictNormal E) (π w⁻¹) (fun a => ((π w⁻¹).restrictNormal_commutes E a).symm) x
    rw [← map_inv ((AlgEquiv.restrictNormalHom E).comp π)]
    change s.toAdd (D.act₀ w⁻¹ (k.f (cocharacterLattice.towerExtension F E K T x))) =
      s.toAdd (k.f (cocharacterLattice.towerExtension F E K T
        (cocharacterLattice.galoisRepresentation F E T ((π w⁻¹).restrictNormal E) x)))
    rw [hg, ← k.equivariant]
  killed a := by
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change a.toAdd (D.d (k.f (cocharacterLattice.towerExtension F E K T x))) = 0
    rw [k.killed, map_zero]
  period a := lifted ((period X a).toAdd.comp (k.f.comp (cocharacterLattice.towerExtension F E K T)))
  integral a x := period_apply a (k.f (cocharacterLattice.towerExtension F E K T x))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  [FiniteDimensional F E]
  {U V N : Type} [CommGroup U] [CommGroup V] [CommGroup N] [MulDistribMulAction W N]
  {C : TorusComplex (K ≃ₐ[F] K) U V} (Q : D.Evaluation C π N)
  (j : KernelTorusMap (affinePoints T.toGrp (CommAlgCat.of F K)) C)
  (u : unitsRepresentation F E →+ Additive N)
  {phase' : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ}
  (I : InflationInvariant ((AlgEquiv.restrictNormalHom E).comp π) u (finiteInvariant F E K) phase')
  (heval : ∀ (a : Forms X ℤ) (v : Additive Eˣ) (x : cocharacterLattice (baseChanged F E T)),
    Q.left a (j.incl (tensorPoints F E K T (v ⊗ₜ[IntegralScalar.{0}] x)).toMul) =
      (u v).toMul ^ a.toAdd (k.f (cocharacterLattice.towerExtension F E K T x)))

/-- Pure tensor evaluation and the phase on inflated coefficient cocycles
    give all the logarithmic data for the local Tate comparison. -/
def duality : KernelDuality E (Q.cup reg) j (dualMap k.f) phase' where
  split := hE
  onto := onto
  coeff := u
  P := k.projection reg hE
  exponential _ _ := rfl
  invariant := I
  evaluation := by
    constructor
    intro l v x
    let b := (k.projection reg hE).period l
    have hc : Tate.contractRight (unitsRepresentation F E) (latticeRepresentation F E T) b
        (v ⊗ₜ[IntegralScalar.{0}] x) = (b x).down • v := by
      change b x • v = _
      exact Int.cast_smul_eq_zsmul (ULift.{0} ℤ) (b x).down v
    change Q.left (period X l) (j.incl _) =
      (u (Tate.contractRight (unitsRepresentation F E) (latticeRepresentation F E T) b
        (v ⊗ₜ[IntegralScalar.{0}] x))).toMul
    rw [hc, map_zsmul]
    exact heval (period X l) v x

include I heval in
/-- Restriction of the cocharacter pairing to torus classes, with the
    local Tate pairing on the projected geometric dual point. -/
theorem natural [TopologicalSpace W] [Module.Free ℤ X] [Module.Free ℤ Y]
    (hT : IsTorus T.toGrp) :
    TorusComplex.Natural j.classMap
      (TorusComplex.projection (B' := geometricDual F K T) (D.dual reg) (action π T)
        (dualMap k.f) (k.eqv reg) (k.trivial_d reg))
      (tateClassPairing F K T hT (action π T) (fixed hE onto))
      (Evaluation.pairing phase' Q reg) :=
  (k.duality reg hE onto Q j u I heval).natural hT (exp_surjective Y) (exp_surjective X)
    (action π T) (fixed hE onto) (k.eqv reg) (k.trivial_d reg)

end KernelMap
end Langlands.Endoscopy.Weighted.CocharacterComplex
