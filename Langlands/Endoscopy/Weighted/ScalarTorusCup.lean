import Langlands.Endoscopy.Weighted.ScalarCup
import Langlands.Endoscopy.LocalDuality.TorusDualityProof

/-! # Restricting a torus pairing through a common finite splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality ClassFieldTheory.Local GaloisCohomology.Local Tate groupCohomology Multiplicative
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

variable {F E P K L : Type u} [Field F] [Field E] [Field P] [Field K] [Field L]
    [Algebra F E] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra F K] [Algebra P K] [IsScalarTower F P K]
    [Algebra E L] [Algebra P L] [IsScalarTower E P L]
    [IsGalois F P] [IsGalois E P]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of E))}

/-- A comparison of geometric torus points and finite cocharacters over a
common splitting field. The two comparisons agree on evaluations of units. -/
structure ScalarTorusCup (P K L : Type u) [Field P] [Field K] [Field L]
    [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra F K] [Algebra P K] [IsScalarTower F P K]
    [Algebra E L] [Algebra P L] [IsScalarTower E P L]
    [IsGalois F P] [IsGalois E P]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (U : CommGroupScheme (Spec (CommRingCat.of E))) where
  cup : ScalarCup (latticeRepresentation F P T) (latticeRepresentation E P U)
  restrict : Gal(L/E) →* Gal(K/F)
  finite (σ : Gal(L/E)) : (restrict σ).restrictNormal P = (σ.restrictNormal P).restrictScalars F
  points : affinePoints T.toGrp (CommAlgCat.of F K) →* affinePoints U.toGrp (CommAlgCat.of E L)
  action (σ : Gal(L/E)) (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    points (restrict σ • x) = σ • points x
  pure (x : Additive Pˣ) (ν : cocharacterLattice (baseChanged F P T)) :
    points (GaloisPoint.relativeExtend F P K T.toGrp
      (coefficientEvaluation F P T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul) =
    GaloisPoint.relativeExtend E P L U.toGrp
      (coefficientEvaluation E P U (x ⊗ₜ[ULift.{u} ℤ] cup.lattice ν)).toMul

namespace ScalarTorusCup
variable (C : ScalarTorusCup P K L T U)

/-- Pull back a geometric cocycle and apply the map on points. -/
def cocycle (z : TwistedConjugacy.Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K))) :
    TwistedConjugacy.Cocycle Gal(L/E) (affinePoints U.toGrp (CommAlgCat.of E L)) :=
  ⟨fun σ => C.points (z.val (C.restrict σ)), fun σ τ => by
    simp only [_root_.map_mul, z.property, C.action]⟩

/-- The induced class in ordinary pointed cohomology. -/
def classMap (y : TorusH1 F K T) :
    TwistedConjugacy.H1 Gal(L/E) (affinePoints U.toGrp (CommAlgCat.of E L)) :=
  Quotient.lift (fun z => Quotient.mk _ (C.cocycle z)) (by
    rintro z t ⟨a, ha⟩
    refine Quotient.sound ⟨C.points a, fun σ => ?_⟩
    change C.points (t.val (C.restrict σ)) =
      (C.points a)⁻¹ * C.points (z.val (C.restrict σ)) * σ • C.points a
    rw [ha, _root_.map_mul, _root_.map_mul, map_inv, C.action]) y.val

theorem evaluation (t : Additive Pˣ ⊗[ULift.{u} ℤ] cocharacterLattice (baseChanged F P T)) :
    C.points (GaloisPoint.relativeExtend F P K T.toGrp (coefficientEvaluation F P T t).toMul) =
    GaloisPoint.relativeExtend E P L U.toGrp (coefficientEvaluation E P U (C.cup.tensor t)).toMul := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact C.pure x y
  | add x y hx hy => simp only [map_add, toMul_add, _root_.map_mul, hx, hy]

theorem splitting {s : TensorH1 F P T ≃* TorusH1 F K T} (hs : IsSplittingMap F P K T s)
    {s' : TensorH1 E P U ≃* TorusH1 E L U} (hs' : IsSplittingMap E P L U s')
    (z : cocycles₁ (unitsRepresentation F P ⊗ latticeRepresentation F P T)) :
    C.classMap (s (ofAdd (H1π _ z))) = (s' (ofAdd (H1π _ (C.cup.cocycle z)))).val := by
  obtain ⟨c, hc, he, h⟩ := hs z
  obtain ⟨d, hd, he', h'⟩ := hs' (C.cup.cocycle z)
  rw [h, h']
  change Quotient.mk _ (C.cocycle c) = Quotient.mk _ d
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change C.points (c.val (C.restrict σ)) = d.val σ
  rw [he, he', C.finite, C.evaluation]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [ValuativeExtension F E]
    [FiniteDimensional F P] [FiniteDimensional E P]
    [Algebra F L] [IsScalarTower F P L] [IsScalarTower F E L]
    [IsSepClosure F K] [IsSepClosure F L] [IsSepClosure E L]

/-- The power rule at the common finite splitting field. -/
theorem value_over (hc : Continuous (algebraMap F E)) (hU : IsTorus U.toGrp)
    (hsU : IsSplitTorus (baseChanged E P U).toGrp)
    (κ : fixedDual (torusAction F K T)) (κ' : fixedDual (torusAction E L U))
    (hκ : ∀ ν : cocharacterLattice (baseChanged F P T),
      κ.val (ofAdd (cocharacterLattice.towerExtension F P K T ν)) =
      κ'.val (ofAdd (cocharacterLattice.towerExtension E P L U (C.cup.lattice ν))))
    {y : TorusH1 F K T} {y' : TorusH1 E L U} (hy : C.classMap y = y'.val)
    {v : ℂˣ} (hv : HasTorusValueOver F P K T κ y v) :
    HasTorusValueOver E P L U κ' y' (v ^ Module.finrank F E) := by
  obtain ⟨s, hs, χ, hχ, b, hb, z, hz, hv⟩ := hv
  obtain ⟨s', hs', -⟩ := torusSplitting E P L U hU hsU
  refine ⟨s', hs', C.cup.character χ, ?_, C.cup.boundary b, C.cup.exponential hb,
    C.cup.cocycle z, ?_, C.cup.value K L hc hv⟩
  · intro ν
    change χ.val (ofAdd (C.cup.lattice.symm ν)) = _
    rw [hχ, hκ, LinearEquiv.apply_symm_apply]
  · apply Subtype.ext
    rw [← C.splitting hs hs' z, hz, hy]

/-- A comparison of the values of the canonical class maps on restricted cocycles. -/
theorem value (hc : Continuous (algebraMap F E)) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (hsT : IsSplitTorus (baseChanged F P T).toGrp) (hsU : IsSplitTorus (baseChanged E P U).toGrp)
    (κ : fixedDual (torusAction F K T)) (κ' : fixedDual (torusAction E L U))
    (hκ : ∀ ν : cocharacterLattice (baseChanged F P T),
      κ.val (ofAdd (cocharacterLattice.towerExtension F P K T ν)) =
      κ'.val (ofAdd (cocharacterLattice.towerExtension E P L U (C.cup.lattice ν))))
    {y : TorusH1 F K T} {y' : TorusH1 E L U} (hy : C.classMap y = y'.val)
    {d : TorusH1 F K T ≃* TorusClasses F K T} (hd : IsTorusClassMap F K T d)
    {d' : TorusH1 E L U ≃* TorusClasses E L U} (hd' : IsTorusClassMap E L U d') :
    torsionRestriction (torusAction E L U) κ' (d' y') =
      torsionRestriction (torusAction F K T) κ (d y) ^ Module.finrank F E := by
  have H := finiteTorusDuality freeTensorCup normZeroCocycle finiteTensor finiteInvariantStatement
    localTateClass exponentialCup torusSplitting
  obtain ⟨-, a, ha⟩ := H F P K T hT hsT
  have hv := ha κ y
  have he := (hd κ y _).mpr ⟨P, _, _, _, _, _, _, hsT, hv⟩
  rw [he]
  exact (hd' κ' y' _).mpr ⟨P, _, _, _, _, _, _, hsU, C.value_over hc hU hsU κ κ' hκ hy hv⟩

end ScalarTorusCup
end Langlands.Endoscopy.Weighted
