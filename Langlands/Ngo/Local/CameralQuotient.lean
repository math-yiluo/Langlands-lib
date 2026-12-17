import Langlands.Ngo.Local.CameralSplitting
import Langlands.Ngo.Local.TameWeilQuotient
import Langlands.Ngo.Local.CyclicCentreImage

/-! # The component map on the generic cameral torus -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v

set_option maxHeartbeats 1600000 in
/-- Evaluation of the generic cameral torus at a branch determines a unique norm
quotient onto inertia coinvariants. Its kernel consists of the sections extending
on the normalization with reduction in the neutral component. -/
def CameralQuotientStatement : Prop :=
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
    let τ := characterAction D.datum
    let α := characterRep D π
    let β := cocharacterRep D π
    let σ := normalizedAction a
    let pull := FixedWeil.coverMapHom (cameralAction a) σ τ (normalizationMap a)
      (action_pullback (LaurentSeries K) (cameralAction a))
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))
    let res := FixedWeil.map σ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K)))
    let red := FixedWeil.map σ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) K))
    let ev := neronEvaluation σ τ π.range (s.comp r) hs K
    ∃ _ : FiniteDimensional (LaurentSeries K) (monodromyField π),
    ∃ _ : IsGalois (LaurentSeries K) (monodromyField π),
    ∃! f : FixedWeil.points (cameralAction a) τ
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
        Multiplicative β.Coinvariants, Function.Surjective f ∧
      (∀ (d : Coordinates K (monodromyField π)) (η : Kˣ) (i : Inertia K),
        IsPrimitiveRoot (η : K) (Module.finrank (LaurentSeries K) (monodromyField π)) →
        IsGenerator d η (branchGalois π i) →
        ∀ p m, f p = ofAdd (Coinvariants.mk β m) ↔
          tameRepresents d η (α i) (weilGenericEval (cameralAction a) τ y p)
            (D.datum.flip.toPerfPair m)) ∧
      ∀ p, f p = 1 ↔ ∃ q, res q = pull p ∧
        fixedTorusSpecPoint α (inertiaFixedPoint τ π α (fun _ _ => rfl) (ev (red q))) ∈
          connectedComponent (fixedTorusSpecPoint α (1 : fixedDualPoints α K))

end Langlands.Ngo.Local
