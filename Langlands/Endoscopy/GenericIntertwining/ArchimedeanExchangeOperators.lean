import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExchangePullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExchangeIntegral
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExchangeTopology

/-! Full intertwiners reconstructed from one exchanged summand. -/
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.WeylReflection
open Langlands.RealReductive MeasureTheory
universe u v z d
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}
  {P Q : ParabolicPair S} {w : WeylLift P Q}
  (t : WeylReflection c w) (r : c.Realized S R)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (hq : c.ε ∈ (r.inclusion.ambient Q).parabolicSubgroup)
  (hw : P.splitPart.map (S.ad w.rep) = Q.splitPart)
  (π : HilbertRepresentation.{z,d} (r.fullLevi P hp))
  {V : Submodule ℂ π.Space} (hV : (r.leviCharts P hp).Constituent π V)
  (ν : P.ComplexDual) (hex : V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ)
  (hν : (r.selfOuter P hp).parameter ν = ν) {ξ : P.ComplexDual}
  (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ)
local notation "σ" => onZero (part (r.leviCharts P hp) π hV)
local notation "π'" => pullCoefficient t r hp hq hw π
local notation "hV'" => pull_constituent t r hp hq hw π hV
local notation "χ" => pullParameter t
local notation "J" => Realized.exchange r P hp π hV ν hex hν hξ
local notation "J'" => fun b => Realized.exchange r Q hq ((π') b) ((hV') b) ((χ) b ν)
  (pull_exchange t r hp hq hw π hV hex b) (pull_invariant t r hp hq hν b)
  (pull_split t r hp hq hw π hV hξ b)
local notation "Y(" b ")" => induced c Q (onZero (part (r.leviCharts Q hq) ((π') b) ((hV') b)))
  ((χ) b ν + (χ) b ξ) none

theorem target_space : c.induced Q (w.act (σ)) (w.parameter (ν + ξ)) none = Y(false) := by
  have he : w.parameter (ν + ξ) = t.pullParameter false ν + t.pullParameter false ξ := rfl
  rw [he]
  apply SetLike.ext
  intro F
  erw [c.mem_induced_iff, c.mem_induced_iff]
  simp only [t.part_zero r hp hq hw π hV]
  rfl

theorem target_space_outer :
    c.induced Q (w.act (t.source.act (σ))) (w.parameter (t.source.parameter (ν + ξ))) none =
      Y(true) := by
  have he : w.parameter (t.source.parameter (ν + ξ)) = t.pullParameter true ν + t.pullParameter true ξ := rfl
  rw [he]
  apply SetLike.ext
  intro F
  erw [c.mem_induced_iff, c.mem_induced_iff]
  simp only [t.part_zero_outer r hp hq hw π hV]
  rfl

set_option maxHeartbeats 640000 in
/-- Transport through the two projection equivalences. -/
def viaExchange (b : Bool) {W : Submodule ℂ (H → V)} (hs : LeftStable W)
    (hy : c.full W none = Y(b))
    (N : (c.induction P (σ) (ν + ξ) none).IntertwiningMap (c.action W none hs)) :
    (r.fullAction P hp π ν).IntertwiningMap (r.fullAction Q hq ((π') b) ((χ) b ν)) where
  toLinearMap := {
    toFun F := ((J') b).symm ⟨(N ((J) F)).val, hy ▸ (N ((J) F)).property⟩
    map_add' F F' := by rw [← map_add, map_add (J), map_add N]; rfl
    map_smul' a F := by rw [RingHom.id_apply, ← map_smul, map_smul (J), map_smul N]; rfl }
  isIntertwining' x := by
    apply LinearMap.ext
    intro F
    let e : c.full W none → Y(b) := fun f => ⟨f.val, hy ▸ f.property⟩
    change ((J') b).symm (e (N ((J) (r.fullAction P hp π ν x F)))) =
      r.fullAction Q hq ((π') b) ((χ) b ν) x (((J') b).symm (e (N ((J) F))))
    have hn := DFunLike.congr_fun (N.isIntertwining' x) ((J) F)
    refine (congrArg (fun f => ((J') b).symm (e f)) hn).trans ?_
    apply Subtype.ext
    funext g
    let f := (N ((J) F)).val
    let D := ((π') b).action (r.leviCharts Q hq).ε
    change V.subtype (f (x⁻¹ * g)) + D (V.subtype (f (x⁻¹ * (g * c.ε)))) =
      V.subtype (f (x⁻¹ * g)) + D (V.subtype (f (x⁻¹ * g * c.ε)))
    rw [mul_assoc]

local notation "N" => viaExchange t r hp hq hw π hV ν hex hν hξ

section Transport
variable (b : Bool) {W : Submodule ℂ (H → V)} (hs : LeftStable W)
local notation "I" => Representation.IntertwiningMap (induction c P (σ) (ν + ξ) none) (action c W none hs)

theorem viaExchange_project (hy : c.full W none = Y(b)) (T : I) (F : r.fullSections P hp π ν) :
    (((J') b) ((N) b hs hy T F)).val = (T ((J) F)).val :=
  congrArg Subtype.val (((J') b).apply_symm_apply ⟨(T ((J) F)).val, hy ▸ (T ((J) F)).property⟩)

set_option maxHeartbeats 640000 in
theorem viaExchange_scalar (hy : c.full W none = Y(b)) (T U : I) (a : ℂ) :
    (∀ F, (N) b hs hy T F = a • (N) b hs hy U F) ↔ ∀ f, T f = a • U f := by
  have he (F : r.fullSections P hp π ν) :
      (N) b hs hy T F = a • (N) b hs hy U F ↔ T ((J) F) = a • U ((J) F) := by
    rw [← ((J') b).injective.eq_iff, map_smul, ← Subtype.val_inj, ← Subtype.val_inj (a := T ((J) F))]
    change (((J') b) _).val = a • (((J') b) _).val ↔ _ = a • (U ((J) F)).val
    rw [viaExchange_project, viaExchange_project]
    rfl
  constructor
  · intro h f
    exact ((J).apply_symm_apply f) ▸ (he ((J).symm f)).mp (h _)
  · exact fun h F => (he F).mpr (h _)

local notation "γ" => S.coverOneParameter (MonoidHom.id H)

theorem viaExchange_family (hy : c.full W none = Y(b)) {Z : Type*} [TopologicalSpace Z] (T : Z → I)
    (F : Z → r.fullSections P hp π ν) :
    SmoothFamily (c.curves γ) (fun z => ((N) b hs hy (T z) (F z)).val) ↔
      SmoothFamily (c.curves γ) (fun z => (T z ((J) (F z))).val) := by
  refine (r.family_exchange Q hq ((π') b) ((hV') b) ((χ) b ν)
    (t.pull_exchange r hp hq hw π hV hex b) (t.pull_invariant r hp hq hν b)
    (t.pull_split r hp hq hw π hV hξ b) (fun z => (N) b hs hy (T z) (F z))).trans ?_
  exact iff_of_eq (congrArg (SmoothFamily (c.curves γ)) (funext fun z =>
    t.viaExchange_project r hp hq hw π hV ν hex hν hξ b hs hy (T z) (F z)))

end Transport

def exchangeLift (T : w.Operator (σ) (ν + ξ)) :
    (r.fullAction P hp π ν).IntertwiningMap (r.fullAction Q hq ((π') false) ((χ) false ν)) :=
  (N) false (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property)
    (t.target_space r hp hq hw π hV ν) (lift T (c.compatible_none none _))

def exchangeLiftOuter (T : w.Operator (t.source.act (σ)) (t.source.parameter (ν + ξ))) :
    (r.fullAction P hp π ν).IntertwiningMap (r.fullAction Q hq ((π') true) ((χ) true ν)) :=
  (N) true (fun y f => ParabolicPair.translate_mem_normalizedInductionSmooth y f.property)
    (t.target_space_outer r hp hq hw π hV ν) (liftOuter t.source T (c.compatible_none none _))

local notation "J₀" => exchangeLift t r hp hq hw π hV ν hex hν hξ
local notation "J₁" => exchangeLiftOuter t r hp hq hw π hV ν hex hν hξ

theorem exchangeLift_values (T : w.Operator (σ) (ν + ξ)) (F : r.fullSections P hp π ν) (g : G) :
    ((J₀) T F).val g = r.exchangeValues P hp π ((σ).action t.m⁻¹)
      (lift T (c.compatible_none none _) ((J) F)).val g := by
  let f := (lift T (c.compatible_none none _) ((J) F)).val
  change V.subtype (f g) + ((π') false).action (r.leviCharts Q hq).ε
    (V.subtype (f (g * c.ε))) = _
  rw [t.pull_reflection]
  rfl

theorem exchangeLiftOuter_values (T : w.Operator (t.source.act (σ)) (t.source.parameter (ν + ξ)))
    (F : r.fullSections P hp π ν) (g : G) :
    ((J₁) T F).val g = r.exchangeValues P hp π ((t.source.act (σ)).action t.m⁻¹)
      (liftOuter t.source T (c.compatible_none none _) ((J) F)).val g := by
  let f := (liftOuter t.source T (c.compatible_none none _) ((J) F)).val
  change V.subtype (f g) + ((π') true).action (r.leviCharts Q hq).ε
    (V.subtype (f (g * c.ε))) = _
  rw [t.pull_reflection_outer]
  rfl

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}

theorem realizes_exchangeLift
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    {T : w.Operator (σ) (ν + ξ)} (hT : w.Realizes μ T) (hμ : μ.map t.changeVariables = μ)
    (F : r.fullSections P hp π ν) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep)
      (μ.map (c.domainInc w)) F.val g (((J₀) T F).val g) := by
  rw [exchangeLift_values]
  exact r.exchange_integral P hp π hV ν hex hν hξ t hT hμ F g

theorem realizes_exchangeLiftOuter
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    {T : w.Operator (t.source.act (σ)) (t.source.parameter (ν + ξ))}
    (hT : w.Realizes μ T) (hμ : μ.map t.changeVariables = μ)
    (F : r.fullSections P hp π ν) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε)
      (μ.map (domainOuter t.source w)) F.val g (((J₁) T F).val g) := by
  rw [exchangeLiftOuter_values]
  exact r.exchange_outer_integral P hp π hV ν hex hν hξ t t.source hT hμ F g

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.WeylReflection
