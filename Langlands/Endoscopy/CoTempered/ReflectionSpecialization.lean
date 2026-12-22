import Langlands.Endoscopy.CoTempered.MaximalValues

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Filter _root_.Topology MeasureTheory MaximalReflection

universe g v

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- Identify the twice-translated action on its original vector space. -/
def returnCast {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {x y z : Lift D D} (p : LiftProduct x y z) (hz : z.rep = 1) (π : Representation ℂ D.M V) :
    (y.act (x.act π)).Equiv π := by
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ V) ?_
  intro m
  rw [← p.act π]
  have hm : z.levi.symm m = m := by
    apply Subtype.ext
    change z.rep⁻¹ * (m : G) * z.rep = (m : G)
    simp [hz]
  change π (z.levi.symm m) = π m
  rw [hm]

/-- Compose the return family with the identification of inducing actions. -/
def returnOperator {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {x y z : Lift D D} (p : LiftProduct x y z) (hz : z.rep = 1)
    (π : ℂ → Representation ℂ D.M V)
    (T : ∀ s, (D.ind (x.act (π s))).IntertwiningMap (D.ind (y.act (x.act (π s))))) (s : ℂ) :
    (D.ind (x.act (π s))).IntertwiningMap (D.ind (π s)) :=
  (D.map (returnCast p hz (π s))).comp (T s)

section
variable {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K) (w : Lift A.D A.D)
    [MeasurableSpace w.domain] (ρ : Measure w.domain) (m : ℂ → ℂ) (U : Set ℂ)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))

set_option maxHeartbeats 1400000 in
/-- Denominator and chamber conditions, prior to assigning any limiting value. -/
def ClearedIntegral : Prop :=
  A.ClearedValues (A.translate w) R ∧ IsOpen U ∧ U.Nonempty ∧ 0 ∉ U ∧
  ∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))),
    w.Realizes (A.family s) ρ J ∧ ∀ f, R s f = m s • J f

set_option maxHeartbeats 1400000 in
/-- The value at zero has been specialized in compact charts. -/
def RegularWeyl
    (S : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s)))) : Prop :=
  (∀ s, s ≠ 0 → S s = R s) ∧ A.ClearedValues (A.translate w) S ∧
  Normalized K.toSubgroup w A.family ρ (fun s => (m s)⁻¹) S Set.univ U ∧
  Charts.Holomorphic A.induced (A.translate w).induced (A.chart 0) ((A.translate w).chart 0) S

end

section
variable {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π σ : ℂ → Representation ℂ D.M V}
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind (σ s)))
    (T : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (π s)))

/-- Inversion before assigning a value at zero. -/
def PuncturedInverse : Prop :=
  ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, T s (R s f) = f) ∧ ∀ g, R s (T s g) = g

variable [MeasurableSpace G] (K : Subgroup G) (ν : Measure G) (β : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

/-- Adjunction on the punctured imaginary axis. -/
def AxisAdjoint : Prop :=
  ∀ᶠ s in imaginaryAxis, ∀ f g, pairing K ν β _ (R s f) g = pairing K ν β _ f (T s g)

/-- The inverse and adjoint relations at the unitary point. -/
def SpecializedPair : Prop :=
  Function.Bijective (R 0) ∧ Function.Bijective (T 0) ∧
  (∀ f, T 0 (R 0 f) = f) ∧ (∀ g, R 0 (T 0 g) = g) ∧
  (∀ f g, pairing K ν β _ (R 0 f) g = pairing K ν β _ f (T 0 g)) ∧
  ∀ f f', pairing K ν β _ (R 0 f) (R 0 f') = pairing K ν β _ f f'

end

set_option maxHeartbeats 5500000 in
/-- Construct the two specializations from chamber data and punctured laws. -/
def ReflectionSpecializationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K)
    (w b c : Lift A.D A.D) (q : LiftProduct w b c) (hc : c.rep = 1)
    [MeasurableSpace w.domain] [mb : MeasurableSpace b.domain]
    (ρ : Measure w.domain) (ρ' : Measure b.domain) (m m' : ℂ → ℂ) (U U' : Set ℂ)
    (ν : Measure G) [ν.IsHaarMeasure] (a : A.D.M → ℝ) (β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))
    (T : ∀ s, (A.D.ind (w.act (A.family s))).IntertwiningMap
      (A.D.ind (b.act (w.act (A.family s))))),
    IsLine A.family a → Continuous a → (∀ m n, a (m * n) = a m + a n) →
    IsInner β → IsAdmissible (A.D.ind (A.family 0)) → IsAdmissible (A.D.ind (w.act (A.family 0))) →
    ClearedIntegral A w ρ m U R →
    @ClearedIntegral G _ _ _ _ K (A.translate w) b mb ρ' m' U' T →
    PuncturedInverse R (returnOperator q hc A.family T) →
    AxisAdjoint R (returnOperator q hc A.family T) K.toSubgroup ν β →
    ∃ (S : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))
      (V : ∀ s, (A.D.ind (w.act (A.family s))).IntertwiningMap
        (A.D.ind (b.act (w.act (A.family s))))),
      RegularWeyl A w ρ m U R S ∧
      @RegularWeyl G _ _ _ _ K (A.translate w) b mb ρ' m' U' T V ∧
      SpecializedPair S (returnOperator q hc A.family V) K.toSubgroup ν β

end Langlands.Endoscopy.CoTempered.MainDiagram
