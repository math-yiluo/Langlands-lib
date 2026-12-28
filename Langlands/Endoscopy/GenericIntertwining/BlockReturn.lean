import Langlands.Endoscopy.GenericIntertwining.BlockExchange
import Langlands.Endoscopy.GenericIntertwining.MeasuredEntry
import Langlands.Endoscopy.GenericIntertwining.BlockWeylChart

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels
open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
local notation "T₀" => F.canonicalTopologicalData
local instance returnTopology : TopologicalSpace F.Carrier := (T₀).topology
local instance returnValuative : ValuativeRel F.Carrier := (T₀).valuativeRel
local instance returnField : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
local instance returnRing : IsTopologicalRing F.Carrier := isTopologicalRing T₀
local instance returnT2 : T2Space F.Carrier := (T₀).fieldT2
local instance returnCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T₀).generalLinearLocallyCompactSpace n
local instance returnNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T₀).generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B σ
local notation "A₀" => permutedShape B σ
local notation "A₁" => permutedShape A₀ σ⁻¹
local notation "w₁" => weyl F B σ
local notation "w₂" => weyl F A₀ σ⁻¹
local notation "r₀" => reverseWeylProduct (F := F) B σ

theorem forwardTransport : (w₁).Transports Q₀ (standard F A₀).toLevi := by
  rw [blockTarget_eq]
  exact (w₁).transports_pullback

/-- The total representative for the reverse entry starts at the
conjugate parabolic. It is a signed Levi element. -/
def totalLift : Lift (Q₀).toParabolic (standard F A₁) where
  rep := r₀
  carries g := by
    change g ∈ B.leviSubgroup F.Carrier ↔ r₀ * g * (r₀)⁻¹ ∈ (A₁).leviSubgroup F.Carrier
    rw [permutedShape_reverse]
    exact Subgroup.mem_normalizer_iff.mp
      (Subgroup.le_normalizer (reverseWeylProduct_mem_leviSubgroup (F := F) B σ)) g

theorem reverseTransport : (totalLift F B σ).Transports P₀ (standard F A₁).toLevi := by
  have hm := reverseWeylProduct_mem_leviSubgroup (F := F) B σ
  constructor
  · intro g
    change g ∈ B.parabolic F.Carrier ↔ r₀ * g * (r₀)⁻¹ ∈ (A₁).parabolic F.Carrier
    rw [permutedShape_reverse]
    exact Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer ((P₀).split.levi_le hm)) g
  · intro g
    change g ∈ B.unipotentSubgroup F.Carrier ↔
      r₀ * g * (r₀)⁻¹ ∈ (A₁).unipotentSubgroup F.Carrier
    rw [permutedShape_reverse]
    exact Subgroup.mem_normalizer_iff.mp ((P₀).split.levi_le_normalizer hm) g

local notation "c₀" => Lift.Transports.conjugator (forwardTransport F B σ)
local notation "D₁" => WeylQuotient (LeviParabolic.N P₀) (LeviParabolic.N Q₀) 1
local notation "D₂" => WeylQuotient (LeviParabolic.N Q₀) (LeviParabolic.N P₀) 1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ τ' : Representation ℂ (B.leviSubgroup F.Carrier) V}

/-- Reverse operator on the original carrier, including both translations. -/
def reverseEntry (τ' : Representation ℂ (B.leviSubgroup F.Carrier) V)
    (J' : ((standard F A₀).ind ((w₁).act τ')).IntertwiningMap
      ((standard F A₁).ind ((w₂).act ((w₁).act τ')))) :
    ((Q₀).toParabolic.ind τ').IntertwiningMap ((standard F B).ind τ') :=
  (reverseTransport F B σ).returnEntry (w := w₂) c₀ rfl τ' J'

theorem reverseEntry_eval
    (J' : ((standard F A₀).ind ((w₁).act τ')).IntertwiningMap
      ((standard F A₁).ind ((w₂).act ((w₁).act τ'))))
    (f : (Q₀).toParabolic.sections τ') (g : GeneralLinear N F.Carrier) :
    (standard F B).eval τ' (reverseEntry F B σ τ' J' f) g =
      (standard F A₁).eval _ (J' ((c₀).left τ' f)) (r₀ * g) :=
  (reverseTransport F B σ).returnEntry_eval (w := w₂) c₀ rfl τ' J' f g

local instance returnGroupMeasurable : MeasurableSpace (GeneralLinear N F.Carrier) := borel _
local instance returnFrontMeasurable : MeasurableSpace D₁ := borel _
local instance returnBackMeasurable : MeasurableSpace D₂ := borel _
local instance returnFrontBorel : BorelSpace D₁ := ⟨rfl⟩
local instance returnBackBorel : BorelSpace D₂ := ⟨rfl⟩
local instance returnWeylMeasurable (A : BlockShape N) (s : Equiv.Perm (Fin A.length)) :
    MeasurableSpace (weyl F A s).domain := borel _
local instance returnWeylBorel (A : BlockShape N) (s : Equiv.Perm (Fin A.length)) :
    BorelSpace (weyl F A s).domain := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)

theorem realizes_forward
    {J : ((standard F B).ind τ).IntertwiningMap ((standard F A₀).ind ((w₁).act τ))}
    (hj : (w₁).Realizes τ (weylMeasure F B σ μ) J) :
    (P₀).Realizes Q₀ τ (forwardQuotientMeasure F B σ μ) ((forwardTransport F B σ).entry J) := by
  apply (forwardTransport F B σ).realizes_entry (forwardPoint F B σ)
    (forwardSlice F B σ μ).measured _ hj
  convert measurePreserving_weylChart F B σ μ using 1
  funext x
  rw [Lift.Transports.quotient_mk, weylChart_apply]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change (w₁).rep * ((w₁).rep⁻¹ * inversionRadical B σ x * ((w₁).rep⁻¹)⁻¹) * (w₁).rep⁻¹ = _
  rw [inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

theorem realizes_reverse
    {J' : ((standard F A₀).ind ((w₁).act τ')).IntertwiningMap
      ((standard F A₁).ind ((w₂).act ((w₁).act τ')))}
    (hj' : (w₂).Realizes ((w₁).act τ') (weylMeasure F A₀ σ⁻¹ μ) J') :
    (Q₀).Realizes P₀ τ' (reverseQuotientMeasure F B σ μ) (reverseEntry F B σ τ' J') := by
  apply (reverseTransport F B σ).realizes_returnEntry (w := w₂) (π := τ')
    (reversePoint F B σ) c₀ rfl (reverseSlice F B σ μ).measured _ hj'
  convert measurePreserving_weylChart F A₀ σ⁻¹ μ using 1
  funext y
  rw [weylChart_apply]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change r₀ * ((r₀)⁻¹ * inversionRadical A₀ σ⁻¹ y * ((r₀)⁻¹)⁻¹) * (r₀)⁻¹ = _
  rw [inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

/-- A pair of actual Weyl integrals gives measured common-Levi integrals
on the original carrier, without any quotient or Jacobian hypotheses. -/
theorem pairedWeyl [μ.IsAddHaarMeasure]
    {J : ((standard F B).ind τ).IntertwiningMap ((standard F A₀).ind ((w₁).act τ))}
    {J' : ((standard F A₀).ind ((w₁).act τ')).IntertwiningMap
      ((standard F A₁).ind ((w₂).act ((w₁).act τ')))}
    (hj : (w₁).Realizes τ (weylMeasure F B σ μ) J)
    (hj' : (w₂).Realizes ((w₁).act τ') (weylMeasure F A₀ σ⁻¹ μ) J') :
    PairedIntegrals (maximalCompact T₀ N) P₀ Q₀ τ τ'
      ((forwardTransport F B σ).entry J) (reverseEntry F B σ τ' J') :=
  pairedIntegrals F B σ μ (realizes_forward F B σ μ hj) (realizes_reverse F B σ μ hj')

end Langlands.Endoscopy.GenericIntertwining.BlockModels
