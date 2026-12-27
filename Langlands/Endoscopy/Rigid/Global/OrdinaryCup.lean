import Langlands.Endoscopy.Rigid.Global.DivisorEvaluation
import Langlands.Endoscopy.Rigid.Global.TateCanonical
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # The ordinary Tate cup in global torus duality -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy StableOrbit
open scoped _root_.CategoryTheory.MonObj

universe u w

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {i : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "X" => i.PlacesAbove ιF

namespace RatioCocycle

variable {B : Type w} [CommGroup B] [MulDistribMulAction Gal(AlgebraicClosure F/F) B]
  (P : CupPairing i.quotient (i.PlaceRatios ιF) B)

/-- Contract the ratio cocycle with a degree minus one cycle. -/
def ordinaryCocycle (a : i.RatioCocycle ιF) : Cocycle Γ B :=
  ⟨P.oneCochain a.a, fun σ τ => by
    have h := congrArg (P.contract (i.quotient σ * i.quotient τ))
      (funext (a.cocycle σ (i.quotient τ)))
    rw [P.contract_mul, P.contract_mul, P.contract_const, mul_one,
      P.contract_smul, P.contract_shift, mul_comm] at h
    unfold CupPairing.oneCochain
    rw [map_mul]
    exact h.symm⟩

theorem ordinaryCocycle_lc (a : i.RatioCocycle ιF) :
    IsLocallyConstant (a.ordinaryCocycle P).val :=
  i.locallyConstant_quotient.comp fun q => P.contract q (a.a q)

/-- The cup in continuous first cohomology for discrete coefficients. -/
def ordinaryClass (a : i.RatioCocycle ιF) : LocallyConstantH1 Γ B :=
  LocalDuality.lcClass (a.ordinaryCocycle P) (a.ordinaryCocycle_lc P)

theorem ordinaryClass_congr {x y : i.RatioCocycle ιF} (t : i.level.Quot → i.PlaceRatios ιF)
    (ht : ∀ (σ : Γ) q, x.a (i.quotient σ) q * t (i.quotient σ * q) =
      t (i.quotient σ) * (σ • t q) * y.a (i.quotient σ) q) :
    x.ordinaryClass P = y.ordinaryClass P := by
  apply Subtype.ext
  refine Quotient.sound ⟨(P.contract 1 t)⁻¹, fun σ => ?_⟩
  have h := congrArg (P.contract (i.quotient σ)) (funext (ht σ))
  have ht₁ := P.contract_shift 1 (i.quotient σ) t
  have ht₂ := P.contract_smul σ 1 t
  rw [one_mul] at ht₁
  rw [mul_one] at ht₂
  rw [P.contract_mul, P.contract_mul, P.contract_mul, P.contract_const, one_mul, ht₁, ht₂] at h
  change P.contract (i.quotient σ) (y.a (i.quotient σ)) =
    ((P.contract 1 t)⁻¹)⁻¹ * P.contract (i.quotient σ) (x.a (i.quotient σ)) * σ • (P.contract 1 t)⁻¹
  rw [inv_inv, smul_inv', mul_comm (P.contract 1 t), h]
  rw [mul_comm (σ • P.contract 1 t), mul_inv_cancel_right]

end RatioCocycle

set_option backward.isDefEq.respectTransparency false
variable {S T : CommGroupScheme (Spec (CommRingCat.of F))} {q : S ⟶ T}
set_option maxHeartbeats 800000
local notation "C" => torusCoefficients (AlgebraicClosure F) q
local notation "Pts" => affinePoints T.toGrp (CommAlgCat.of F (AlgebraicClosure F))

variable (hs : i.Splits (torusCoefficients (AlgebraicClosure F) q)) (b : i.PlacesAbove ιF)
  (f : i.PlacesAbove ιF →₀ Ylat F (AlgebraicClosure F) T) (hf : CocharacterData.degree f = 0)
  (hn : divisorNorm ιF i (torusCoefficients (AlgebraicClosure F) q) f = 0)

namespace TateCocycle

/-- Ordinary Tate cup of a cocharacter divisor with the third Tate component. -/
def ordinaryCup (c : i.TateCocycle ιF) : LocallyConstantH1 Γ Pts :=
  c.ratioComponent.ordinaryClass (B := Pts)
    (divisorPairing (i := i) (ιF := ιF) (T := T) q hs b f hf hn)

theorem ordinaryCup_congr {c d : i.TateCocycle ιF} (e : X)
    (h : c.cohomologyClass = d.cohomologyClass) :
    c.ordinaryCup hs b f hf hn = d.ordinaryCup hs e f hf hn := by
  have he :
      divisorPairing (i := i) (ιF := ιF) (T := T) q hs b f hf hn =
        divisorPairing (i := i) (ιF := ιF) (T := T) q hs e f hf hn := by
    suffices hp : ∀ r : i.level.Quot, evalRatios b ((C).translate (Quotient.out r) f) =
        evalRatios e ((C).translate (Quotient.out r) f) by
      unfold divisorPairing
      congr 1
      exact funext hp
    intro r
    apply MonoidHom.ext
    intro x
    apply divisorEval_eq
    rw [CocharacterData.degree_translate, hf, map_zero]
  unfold ordinaryCup
  rw [he]
  obtain ⟨t, ht⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq h
  refine RatioCocycle.ordinaryClass_congr _ (fun q => TateValue.toRatios (t q)) ?_
  intro σ q
  open TateValue in
    exact (show toRatios (c (i.quotient σ, q)) * toRatios (t (i.quotient σ * q)) =
        toRatios (t (i.quotient σ)) * (σ • toRatios (t q)) * toRatios (d (i.quotient σ, q)) by
      rw [← toRatios_smul, ← map_mul, ← map_mul, ← map_mul, ht])

theorem IsFundamental.ordinaryCup_eq {c d : i.TateCocycle ιF}
    (hc : c.IsFundamental) (hd : d.IsFundamental) (e : X) :
    c.ordinaryCup hs b f hf hn = d.ordinaryCup hs e f hf hn :=
  ordinaryCup_congr hs b f hf hn e (hc.class_eq hd b)

end TateCocycle
end Langlands.Endoscopy.Rigid.Global.Index
