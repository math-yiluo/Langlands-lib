import Langlands.Ngo.Local.CentreEquivariance
import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.Local.FixedWeilDescent
import Langlands.Ngo.Local.TameBranchReduction

/-! # Central sections and the component of a branch evaluation -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open CategoryTheory GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u v t r

variable (D : BasedDatum.{u,v,v})

/-- Central sections in the fixed Weil restriction. Character values come
from the test algebra and the character factors through the quotient by roots. -/
def weilCentre {R C : Type v} [CommRing R] [CommRing C] [Algebra R C]
    (ρ : D.datum.weylGroup →* (C →ₐ[R] C)) (A : CommAlgCat.{v} (CommRingCat.of R)) :
    (Multiplicative (D.X ⧸ Q D) →* Aˣ) →* FixedWeil.points ρ (characterAction D.datum) A where
  toFun χ := ⟨(Units.map (Algebra.TensorProduct.includeRight
    (R := R) (A := C) (B := A)).toMonoidHom).comp
      (χ.comp (Q D).mkQ.toAddMonoidHom.toMultiplicative), by
    intro w x
    let π := MonoidHom.id D.datum.weylGroup
    have h : (Q D).mkQ (characterAction D.datum w x) = (Q D).mkQ x :=
      congrArg (restrictCentre D π) (Coinvariants.mk_self_apply (characterRep D π) w x)
    apply Units.ext
    change (1 : C) ⊗ₜ[R] (χ (ofAdd ((Q D).mkQ (characterAction D.datum w x)))).val =
      FixedWeil.act ρ A w ((1 : C) ⊗ₜ[R] (χ (ofAdd ((Q D).mkQ x))).val)
    rw [h]
    simp [FixedWeil.act]⟩
  map_one' := Subtype.ext (MonoidHom.ext fun _ => map_one
    (Units.map (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := A)).toMonoidHom))
  map_mul' χ ψ := Subtype.ext (MonoidHom.ext fun m => map_mul
    (Units.map (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := A)).toMonoidHom)
    (χ (ofAdd ((Q D).mkQ m.toAdd))) (ψ (ofAdd ((Q D).mkQ m.toAdd))))

/-- Character of the inertia coinvariants obtained by evaluating a point of
the special fibre on the branch. -/
def weilBranchCharacter {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
    {R C K : Type v} [CommRing R] [CommRing C] [Algebra R C] [Field K] [Algebra R K]
    (ρ : D.datum.weylGroup →* (C →ₐ[R] C)) (p : C →ₐ[R] K)
    (hp : ∀ g ∈ w.range, ∀ b, p (ρ g b) = p b)
    (q : FixedWeil.points ρ (characterAction D.datum) (CommAlgCat.of (CommRingCat.of R) K)) :
    Multiplicative (characterRep D w).Coinvariants →* Kˣ :=
  let a := neronEvaluation ρ (characterAction D.datum) w.range p hp K q
  (coinvariantDualEquiv (characterRep D w) K).symm
    ⟨a.val, fun i m => a.property (w i) ⟨i, rfl⟩ m⟩

/-- On integral sections the tame formula only depends on the component of
the residual point. On central sections it gives exactly the centre image. -/
def WeilCentreStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,v}),
    (∀ {R C : Type v} [CommRing R] [CommRing C] [Algebra R C]
      (ρ : D.datum.weylGroup →* (C →ₐ[R] C)) {A B : CommAlgCat.{v} (CommRingCat.of R)}
      (f : A ⟶ B) (χ : Multiplicative (D.X ⧸ Q D) →* Aˣ),
      FixedWeil.map ρ (characterAction D.datum) f (weilCentre D ρ A χ) =
        weilCentre D ρ B ((Units.map f.hom.toMonoidHom).comp χ)) ∧
    ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
      [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
      [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
      [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L) (ζ : Kˣ)
      (σ : L ≃ₐ[LaurentSeries K] L),
      let n := Module.finrank (LaurentSeries K) L
      IsPrimitiveRoot (ζ : K) n → IsGenerator c ζ σ →
      ∀ {I : Type t} [Group I] (w : I →* D.datum.weylGroup) (s : D.datum.weylGroup),
        Subgroup.zpowers s = w.range → s ^ n = 1 →
        ∀ {C : Type v} [CommRing C] [Algebra (PowerSeries K) C]
          (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
          (x : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
          (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L),
          letI := (PowerSeries.constantCoeff : PowerSeries K →+* K).toAlgebra
          ∀ (k : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
          (∀ z, (b z : L) = x (Algebra.TensorProduct.includeRight z)) →
          ∀ h : ∀ g ∈ w.range, ∀ z, k (b (ρ g z)) = k (b z),
          let τ := characterAction D.datum
          let res := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
            (Algebra.ofId (PowerSeries K) (LaurentSeries K)))
          let red := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
            (Algebra.ofId (PowerSeries K) K))
          let ev := weilBranchCharacter D w ρ (k.comp b) h
          let Z := D.X ⧸ Q D
          let B := (characterRep D w).Coinvariants
          let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
          let sp := Units.map (PowerSeries.constantCoeff : PowerSeries K →+* K).toMonoidHom
          ∃! j : CentreTorsionEquiv D w K, IsCentreTorsion D w s n ζ j ∧
            (∀ q y, tameRepresents c ζ s.val.weightMap (weilGenericEval ρ τ x (res q))
              (D.datum.flip.toPerfPair y) ↔
              Coinvariants.mk (cocharacterRep D w) y =
                (j (diagonalComponentProjection K B (ev (red q)))).toAdd.val) ∧
            (∀ χ : Multiplicative Z →* (PowerSeries K)ˣ,
              ev (red (weilCentre D ρ O χ)) = (sp.comp χ).comp
                (restrictCentre D w).toAddMonoidHom.toMultiplicative) ∧
            ∀ f : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of (PowerSeries K))
                (LaurentSeries K)) →* Multiplicative (cocharacterRep D w).Coinvariants,
              (∀ p y, f p = ofAdd (Coinvariants.mk (cocharacterRep D w) y) ↔
                tameRepresents c ζ s.val.weightMap (weilGenericEval ρ τ x p)
                  (D.datum.flip.toPerfPair y)) →
              (∀ χ : Multiplicative Z →* (PowerSeries K)ˣ, f (res (weilCentre D ρ O χ)) =
                centreToCoinvariants D w j (diagonalComponentProjection K Z (sp.comp χ))) ∧
              ∀ m, coinvariantMap D w m = 0 ↔
                ∃ χ, f (res (weilCentre D ρ O χ)) = ofAdd m

end Langlands.Ngo.Local
