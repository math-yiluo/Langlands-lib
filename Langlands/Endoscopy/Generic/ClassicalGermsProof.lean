import Langlands.Endoscopy.Generic.ClassicalGerms
import Langlands.Endoscopy.Generic.AdjointChartProof
import Langlands.Endoscopy.Generic.PreparedExpansionProof
import Langlands.Endoscopy.Generic.EvenPreparationProof
import Langlands.Endoscopy.Generic.UnitaryPreparationProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof

/-! # The regular character coefficients of both classical families -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Whittaker
universe i v r w

/-- A preparation of the regular orbits, an invariant pairing and equivariant charts
give `ClassicalGerms`; the coefficient formula comes from `Tempered.ordinaryCoefficient`. -/
private theorem fromPreparation {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [DistribMulAction G Y] {β : LinearMap.BilinForm F Y}
    {chart : OpenPartialHomeomorph Y G → Prop} {N : Set Y} {P : Y → Prop} {d : ℕ}
    [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [IsModuleTopology F Y] [ContinuousSMul G Y] [SMulCommClass G F Y] [μ.IsMulRightInvariant]
    (hs : β.IsSymm) (hn : β.Nondegenerate) (hi : ∀ (g : G) x y, β (g • x) (g • y) = β x y)
    (he : ∃ e : OpenPartialHomeomorph Y G, 0 ∈ e.source ∧ e 0 = 1 ∧ chart e)
    (heq : ∀ e, chart e → ∀ (g : G) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹)
    (hq : ∀ y ∈ N, ∃ R, QuotientOrbital μ y R)
    (hp : ∀ (X : Y) (R₀ : Distribution Y), P X → QuotientOrbital μ X R₀ →
      ∀ I : Type i, ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y)
        (b : ℕ) (χ : Y → Fin b → F) (D : CharacterGerm.{i,0,0,0} I Y O),
        x a₀ = X ∧ (∀ a, P (x a)) ∧ χ ⁻¹' {χ 0} = N ∧ D.dim = d ∧ D.regular a₀ = R₀ ∧
          GermPreparation.{0,i,v,0,0,r} μ D x χ) :
    ClassicalGerms.{i,v,r} μ β chart N P d := by
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,hs,hn,hi,he,hq,?_⟩
  intro X R₀ hX hR I
  obtain ⟨O,hO,a₀,x,b,χ,D,hx,hp',hf,hd,hr,hprep⟩ := hp X R₀ hX hR I
  refine ⟨O,hO,a₀,x,b,χ,D,hx,hp',hf,hd,hr,hprep.choose,?_⟩
  intro _ _ ψ dY π e h0 h1 t T hchart ht hb
  obtain ⟨c,c',hc,hreg,hlower,ho,horb,hinv,_,ha⟩ :=
    preparedExpansion.{0,i,v,0,0,r} ψ hs hn dY μ π D x χ e h0 h1 N t hprep hf ht (heq e hchart) hi hb
  refine ⟨c,c',hc,hreg,hlower,ho,horb,hinv,?_⟩
  intro a U ξ hL
  have hat := ha a U ξ hL
  refine ⟨hat,?_⟩
  obtain ⟨hreg',hlower',hlat,hone⟩ := hat
  exact ordinaryCoefficient.{0,i,v,0,0,0,0,r} ψ hs hn dY μ π (D.withCoefficients c c') e a (x a)
    U ξ h0 h1 hc hreg hlower hreg' hlower' hlat hone

open Tempered.TraceCartan

/-- Both classical families, from their preparations and `adjointChart`. -/
theorem classicalGerms : ClassicalGermsStatement.{i,v,r,w} := by
  constructor
  · intro p _ K T F m d c G Y _ _ μ _
    let _ := T.topology
    let _ := T.valuativeRel
    let _ := T.localField
    let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
    let _ : T2Space F := t2Space_of_finiteDimensional F F
    let _ := evenLinearAdjoint m d
    obtain ⟨hl,hs,hng,hd,ht,hc,hm,hr,hq,hp⟩ := evenPreparation.{i,v,r,w} T m d μ
    obtain ⟨hy,hn,hi,he,heq⟩ := (adjointChart F c).1 m d
    apply fromPreparation hy hn hi he heq hq
    exact fun X R hX => hp X R hX.1 hX.2.1 hX.2.2
  · intro F _ _ _ _ _ a _ n c G Y _ _ μ _
    let _ := LocalField.FiniteExtension.normedField F (Extension a)
    let _ := unitaryLinearAdjoint a (n+1)
    obtain ⟨hl,hs,hng,hd,ht,hc,hm,hr,hq,hp⟩ := unitaryPreparation.{i,v,r} F a n μ
    obtain ⟨hy,hn,hi,he,heq⟩ := (adjointChart F c).2 a (n+1)
    apply fromPreparation hy hn hi he heq hq
    exact fun X R hX => hp X R hX.1 hX.2.1 hX.2.2

end Langlands.Endoscopy.Generic
