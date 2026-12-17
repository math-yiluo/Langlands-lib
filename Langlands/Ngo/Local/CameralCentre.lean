import Langlands.Ngo.Local.CameralSplitting
import Langlands.Ngo.Local.WeilCentre

/-! # Integral sections of the cameral torus and central classes -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v t r

/-- The quotient and torsion maps for a specified branch satisfy all coordinate
formulas, including restriction to integral and central sections. -/
def CameralCentreFormula {K : Type u} {L : Type r} [Field K] [Field L]
    [IsAlgClosed K] [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L)
    (s : letI := discResidue K; integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K)
    (hb : letI := discResidue K; ∀ w ∈ π.range, ∀ z, s (b (ρ w z)) = s (b z)) : Prop :=
    letI := discResidue K
    let τ := characterAction D.datum
    let α := characterRep D π
    let β := cocharacterRep D π
    let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    let res := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K)))
    let red := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) K))
    let ev := weilBranchCharacter D π ρ (s.comp b) hb
    let Z := D.X ⧸ Q D
    let sp := Units.map (PowerSeries.constantCoeff : PowerSeries K →+* K).toMonoidHom
    let n := Module.finrank (LaurentSeries K) L
    let Formula := fun f : FixedWeil.points ρ τ F →* Multiplicative β.Coinvariants =>
      ∀ (d : Coordinates K L) (η : Kˣ) (i : I),
        IsPrimitiveRoot (η : K) n → IsGenerator d η (θ i) →
        ∀ p m, f p = ofAdd (Coinvariants.mk β m) ↔
          tameRepresents d η (α i) (weilGenericEval ρ τ y p) (D.datum.flip.toPerfPair m)
    (∃! f, Formula f) ∧
    ∃! j : CentreTorsionEquiv D π K,
      (∀ (d : Coordinates K L) (η : Kˣ) (i : I),
        IsPrimitiveRoot (η : K) n → IsGenerator d η (θ i) →
          IsCentreTorsion D π (π i) n η j) ∧
      ∀ f, Formula f → Function.Surjective f ∧
        (∀ q, f (res q) = ofAdd (j (diagonalComponentProjection K α.Coinvariants
          (ev (red q)))).toAdd.val) ∧
        (∀ q, f (res q) = 1 ↔ diagonalComponentProjection K α.Coinvariants (ev (red q)) = 1) ∧
        (∀ χ : Multiplicative Z →* (PowerSeries K)ˣ, f (res (weilCentre D ρ O χ)) =
          centreToCoinvariants D π j (diagonalComponentProjection K Z (sp.comp χ))) ∧
        ∀ m, coinvariantMap D π m = 0 ↔ ∃ χ, f (res (weilCentre D ρ O χ)) = ofAdd m

set_option maxHeartbeats 1600000 in
/-- A single quotient map and a single torsion identification work in every tame
coordinate on the monodromy field. They compute the classes of all integral
cameral sections and the image of the central sections. -/
def CameralCentreStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
      [Module.Finite (PowerSeries K) (cameralAlgebra a)]
      [Module.Free (PowerSeries K) (cameralAlgebra a)],
    Module.finrank (PowerSeries K) (cameralAlgebra a) = Nat.card D.datum.weylGroup →
    Function.Injective (generic (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)) →
    ∀ (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
      (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x),
    let π := cameralMonodromy D.datum x h
    letI : Algebra (PowerSeries K) (monodromyField π) := inferInstance
    letI : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
    letI := discResidue K
    ∀ (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers π)
      (s : branchIntegers π →ₐ[PowerSeries K] K), IsCameralBranch a x h r →
    ∀ hs : ∀ w ∈ π.range, ∀ b, s (r (normalizedAction a w b)) = s (r b),
    let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
    let ρ := cameralAction a
    let b := r.comp (normalizationMap a)
    let hb : ∀ w ∈ π.range, ∀ z, s (b (ρ w z)) = s (b z) := fun w hw z =>
      (congrArg (fun t => s (r t)) (normalizedAction_map a w z).symm).trans
        (hs w hw (normalizationMap a z))
    ∃ _ : FiniteDimensional (LaurentSeries K) (monodromyField π),
    ∃ _ : IsGalois (LaurentSeries K) (monodromyField π),
    CameralCentreFormula D (branchGalois π) π ρ y b s hb

end Langlands.Ngo.Local
