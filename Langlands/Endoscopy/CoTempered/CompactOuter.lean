import Langlands.Endoscopy.CoTempered.ChamberEvaluation
import Langlands.Endoscopy.CoTempered.StageDescent

/-! # Compact tests for the last reflection in induction in stages -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter MeasureTheory GenericIntertwining
open scoped TensorProduct _root_.Topology

universe g r m n

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G}

/-- A single inclusion suffices for a column at an outer reflection. -/
def CompactColumn.ofInclusion (I J : Series.{g,r,0} ℂ K)
    (i : ∀ s, (I.induced s).act.IntertwiningMap (J.induced s).act)
    (hi : ∀ s, Function.Injective (i s)) (j : I.A →ₗ[ℂ] J.A)
    (hj : ∀ s f (k : K), (i s f).1.1 (k : G) = j (f.1.1 (k : G))) :
    CompactColumn I I where
  P₁ := I
  P₀ := J
  reorder := fun _ => Representation.IntertwiningMap.id _
  quotient := fun _ => Representation.IntertwiningMap.id _
  onto := fun _ v => ⟨v,rfl⟩
  includeImage := i
  injective := hi
  atOne := j
  values := hj

/-- Continuity at zero tested at one compact argument and one dual vector
of the value space at a time. -/
def Series.ContinuousValues (A B : Series.{g,r,0} ℂ K)
    (T : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) : Prop :=
  ∀ (f : (A.induced 0).Sec) (k : K) (ω : Module.Dual ℂ B.A),
    ContinuousAt (fun s => ω ((T s (A.chart 0 s f)).1.1 k.val)) 0

set_option maxHeartbeats 1200000 in
/-- The normalized maps on the maximal and refined induction are tested
separately over the same unipotent radical. The inclusion at zero is read
in the coordinates of the chosen intermediate summand. -/
structure OuterTests [T2Space G] [SecondCountableTopology G]
    (P Q : Inducing.{g,r} G) (U : Type r) [AddCommGroup U] [Module ℂ U]
    {X : Type r} {Y : Type (max g r)} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (view : P.Sec →ₗ[ℂ] (G → U ⊗[ℂ] Y)) (e : X →ₗ[ℂ] Y)
    (a : Module.End ℂ P.Sec) (b : Module.End ℂ Q.Sec) where
  {P₀ M₀ N₀ : Subgroup G}
  parabolic : OuterParabolic P₀ M₀ N₀
  reflection : Reflection parabolic
  closed : IsClosed (reflection.fine.M : Set G)
  [measN : MeasurableSpace N₀]
  [borelN : BorelSpace N₀]
  [measMax : MeasurableSpace reflection.maximalDomain]
  [borelMax : BorelSpace reflection.maximalDomain]
  [measRef : MeasurableSpace reflection.refinedDomain]
  [borelRef : BorelSpace reflection.refinedDomain]
  μ : Measure N₀
  [haar : μ.IsHaarMeasure]
  subgroup : OpenSubgroup G
  D : CompactDiagram.{g,r} subgroup
  B : ∀ s, (D.fiber s).Bottom
  c : ℂ → ℂ
  meromorphic : Meromorphic c
  nonzero : ∀ z, ∀ᶠ s in 𝓝[≠] z, c s ≠ 0
  chamber : ∃ z, ∀ᶠ s in 𝓝[≠] z, c s ≠ 0 →
    Nonempty (ChamberAtOne.{g,r,m,n} reflection μ (B s) (c s) (c s))
  maximal : D.I.ClearedValues D.wI D.maximal
  refined : D.left.P₀.ClearedValues D.right.P₀ B
  maxZero : D.I.ContinuousValues D.wI D.maximal
  refZero : D.left.P₀.ContinuousValues D.right.P₀ B
  eD : (D.fiber 0).right.P₀.act.IntertwiningMap (D.fiber 0).left.P₀.act
  eO : (D.fiber 0).wI.act.IntertwiningMap (D.fiber 0).I.act
  extension : ∀ f, eD ((D.fiber 0).right.includeImage f) = (D.fiber 0).left.includeImage (eO f)
  bridgeP : Representation.Equiv P.act (D.fiber 0).left.P₀.act
  bridgeQ : Representation.Equiv Q.act (D.fiber 0).I.act
  opP : ∀ f, a f = bridgeP.symm (eD (B 0 (bridgeP f)))
  opQ : ∀ f, b f = bridgeQ.symm (eO ((D.fiber 0).maximal (bridgeQ f)))
  value : Q.levi ≃ₗ[ℂ] U ⊗[ℂ] X
  values : ∀ f g, view (bridgeP.symm ((D.fiber 0).left.includeImage (bridgeQ f))) g =
    TensorProduct.map LinearMap.id e (value (f.1.1 g))

/-- Obtain the outer line used in `StageRealization` for this summand. -/
def CompactOuterStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {P Q : Inducing.{g,r} G} {U : Type r} [AddCommGroup U] [Module ℂ U]
    {X : Type r} {Y : Type (max g r)} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {view : P.Sec →ₗ[ℂ] (G → U ⊗[ℂ] Y)} {e : X →ₗ[ℂ] Y}
    {a : Module.End ℂ P.Sec} {b : Module.End ℂ Q.Sec},
    OuterTests.{g,r,m,n} P Q U view e a b → Nonempty (OuterLine.{g,r,m,n} P Q U view e a b)

end Langlands.Endoscopy.CoTempered.MainDiagram
