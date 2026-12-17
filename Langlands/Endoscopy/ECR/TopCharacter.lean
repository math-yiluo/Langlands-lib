import Langlands.Endoscopy.ECR.PowerBound
import Langlands.Endoscopy.ECR.DerivativeExtension

/-! # The twisted derivative at a prescribed top rank -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
open Packet GradedDerivative DirectSum
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m n : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    {B : SmoothRep.{0,v,w} ℂ (GeneralLinear n E.Carrier)}
    (T : TwistedExtension (glTwist σ n hσ) B.representation) (hf : B.HasFiniteLength)

open OrdinarySelection SmoothRep.FiniteLengthGrothendieckGroup

/-- The twisted character of an actual finite-length extension in the direct sum. -/
def totalCharacter : ⨁ i, Characters.{u,v,w} σ hσ μ i :=
  inclusion σ hσ μ n (finiteCharacter σ hσ (μ n) (B := B) T hf)

include hc in
theorem totalCharacter_ne_zero (hs : B.IsIrreducible) : totalCharacter σ hσ μ (B := B) T hf ≠ 0 := by
  intro h
  have hz := inclusion_injective σ hσ μ n (h.trans (map_zero _).symm)
  exact T.trace_ne_zero (continuous_glTwist σ n hσ hc) (glTwist_glTwist σ n hσ)
    ((finiteLengthAdmissibility E {}).1 _ B hf) hs (μ n) (congrArg Subtype.val hz)

variable [∀ m, MeasurableSpace (Product d m E.Carrier)] [∀ m, BorelSpace (Product d m E.Carrier)]
    (k : ℕ)
local notation "K" => totalDerivative σ hσ hc τ ha hi hd μ
local notation "X" => totalCharacter σ hσ μ (B := B) T hf
local notation "M" => GeneralLinear m E.Carrier
local notation "Δ" => ordinaryPower (E := E) σ τ hd k m n (ofRepresentation B hf)

/-- The rank may be too small even for the requested cut. In that case the
ordinary zero-length hypothesis has no instances. -/
theorem totalCharacter_vanish (hz : ∀ j, n = j + 2*d*k →
    (total (GeneralLinear j E.Carrier)).onK0
      (ordinaryPower (E := E) σ τ hd k j n (ofRepresentation B hf)) = 0) : divided K k X = 0 := by
  by_cases hn : n < 2*d*k
  · exact divided_above (V := Characters.{u,v,w} σ hσ μ) (d := d)
      (step σ hσ hc τ ha hi hd μ) k hn _
  obtain ⟨j,hj⟩ : ∃ j, n = j + 2*d*k := ⟨n-2*d*k,by omega⟩
  let x := finiteCharacter σ hσ (μ n) (B := B) T hf
  have hb : TraceBound (glTwist σ n hσ) (μ n) (ofRepresentation B hf) x.val :=
    TraceBound.actual (B := B) T ((finiteLengthAdmissibility E {}).1 _ B hf) hf
  have h := higherDerivative_of_length_zero σ hσ hc τ ha hi hd μ k j n (x := x) hb (hz j hj)
  rw [totalCharacter,← higherDerivative_inclusion σ hσ hc τ ha hi hd μ k j n hj,h,map_zero]

variable (Y : Simple.{v,w} (GeneralLinear m E.Carrier))
    (U : TwistedExtension (glTwist σ m hσ) Y.obj.representation)
def simpleCharacter := totalCharacter σ hσ μ (B := Y.obj) U
  (SmoothRep.hasFiniteLength_of_isIrreducible Y.property.1)
local notation "Z" => simpleCharacter σ hσ μ Y U

/-- The scalar at a rank supported on one ordinary type is uniquely defined
on the twisted component, even if the derivative is zero. -/
theorem totalCharacter_scalar (hn : n = m + 2*d*k)
    (hy : (specific Y.obj.representation).onK0 Δ = (total M).onK0 Δ) :
    ∃! q : ℚ, divided K k X = (q : ℂ) • Z := by
  let x := finiteCharacter σ hσ (μ n) (B := B) T hf
  have hb : TraceBound (glTwist σ n hσ) (μ n) (ofRepresentation B hf) x.val :=
    TraceBound.actual (B := B) T ((finiteLengthAdmissibility E {}).1 _ B hf) hf
  obtain ⟨z,_,hz⟩ := higherDerivative_scalar σ hσ hc τ ha hi hd μ k m n (x := x) hb Y U hy
  have he : divided K k X = (((z : ℚ) / k.factorial : ℚ) : ℂ) • Z := by
    rw [totalCharacter,← higherDerivative_inclusion σ hσ hc τ ha hi hd μ k m n hn,hz,map_smul]
    rfl
  refine ⟨_,he,fun q hq => ?_⟩
  have hu : Z ≠ 0 := totalCharacter_ne_zero σ hσ hc μ (B := Y.obj) U _ Y.property.1
  exact Rat.cast_injective (α := ℂ) (smul_left_injective ℂ hu (hq.symm.trans he))

/-- The multiplicity-one base case has a nonzero coefficient without a
positivity hypothesis on the extension. -/
theorem totalCharacter_sign (hn : n = m + 2*d) (hy :
    ordinaryPower (E := E) σ τ hd 1 m n (ofRepresentation B hf) = simpleClass Y) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ divided K 1 X = e • Z := by
  have he : n = d+m+d := by omega
  clear hn
  subst n
  rw [ordinaryPower_succ, ordinaryPower_self, LinearMap.id_comp] at hy
  obtain ⟨e,hs,h⟩ := derivative_of_ordinary_simple σ hσ hc τ ha hi hd B T hf Measure.haar (μ m) Y U hy
  refine ⟨e,hs,?_⟩
  rw [divided_one,totalCharacter,totalDerivative_inclusion,simpleCharacter,totalCharacter,← map_smul]
  apply congrArg (inclusion σ hσ μ m)
  apply Subtype.ext
  rw [step_character σ hσ hc τ ha hi hd μ T hf Measure.haar]
  exact h

end Langlands.Endoscopy.ECR.SymmetricBlocks
