import Langlands.Endoscopy.CoTempered.FlagUnitary

/-! # Specializing the two maximal operators on a flag -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining MeasureTheory MaximalReflection ReflectionAdjoint LiteralInverse
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open scoped ComplexConjugate
universe u g v x y i j
set_option maxHeartbeats 5600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option genSizeOf false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K)
  (w : Lift A.D A.D) [MeasurableSpace A.D.N] [BorelSpace A.D.N]
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  [mb : MeasurableSpace (reverseDomain w)] [BorelSpace (reverseDomain w)]
  (dn : Measure A.D.N)

local notation "ρ₀" => dn.map (fun u : A.D.N => (Quotient.mk _ u : w.domain))
local notation "ρ₁" => @Measure.map A.D.N (reverseDomain w) _ mb
  (fun u : A.D.N => (Quotient.mk _ u : reverseDomain w)) dn

/-- Both analytic families with the actual inverse lift and with both
quotient measures pushed from the same radical. -/
structure RegularPair (m m' : ℂ → ℂ) (ν : Measure G) (β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ) where
  c : ℝ
  pos : 0 < c
  direct : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s)))
  reverse : ∀ s, (A.D.ind (w.act (A.family s))).IntertwiningMap
    (A.D.ind ((back w).act (w.act (A.family s))))
  regular : RegularIntegral A w (ρ₀) m {s | c < s.re} direct
  regular' : @RegularIntegral G _ _ _ _ K (A.translate w) (back w) mb
    (ρ₁)
    m' {s | c < (-s).re} reverse
  inner : IsInner β
  pair : SpecializedPair direct (returnOperator (forthBack w) rfl A.family reverse) K.toSubgroup ν β

variable {X : StarFactors.{u}} (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : G → InversionFields X.ψF)

/-- The forward graded Arthur block at the maximal Levi. -/
abbrev outerBlock (X : StarFactors.{u}) {d : ℕ}
    (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d) : ArthurBlock X.F :=
  ⟨X.E, _, X.n, d, X.gl, associatedArtinRep X.ψ₀, τ⟩

variable [MeasurableSpace A.D.M] [BorelSpace A.D.M]
  [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
  [BorelSpace (WeylQuotient A.D.N w.pullback.N 1)]
  [mr : MeasurableSpace (WeylQuotient A.D.N (back w).pullback.N 1)]
  [BorelSpace (WeylQuotient A.D.N (back w).pullback.N 1)]

local notation "C₀" => outerBlock X τ
local notation "I₀" => inv w.rep
local notation "I₁" => inv w.rep⁻¹

/-- Input from the two same-Levi chambers and the unitary factors. The
closure of the parabolic, Iwasawa property and projection are those of `A`.
The reverse constant is determined by the two left factors. -/
structure ReflectionInput where
  ν : Measure G
  [haar : ν.IsHaarMeasure]
  dm : Measure A.D.M
  [haarM : dm.IsHaarMeasure]
  [finiteM : SFinite dm]
  right : dm.IsMulRightInvariant
  preserves : MeasurePreserving w.levi dm dm
  reciprocal : ∀ m : A.D.M,
    conj (A.D.half.toMonoidHom (Subgroup.inclusion A.D.split.levi_le m) : ℂ) *
      (A.D.half.toMonoidHom (Subgroup.inclusion A.D.split.levi_le (w.levi m)) : ℂ) = 1
  β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ
  inner : IsInner β
  tensor : LeviTensor.{u,g,v,x,y} (2 * (X.h.val * X.a.val * X.b.val) + X.n) (A.family 0) β
  degree : tensor.k = X.h.val * X.a.val * X.b.val
  gl : tensor.UnitaryGL
  below : tensor.UnitaryBelow
  other : ArthurBlock X.F
  consistent : w.pullback = A.D.toLevi → other = C₀
  opp : (C₀).Opposite ψ other
  unit : ‖(C₀).left ψ (I₀) 0‖ = 1
  B : ∀ s, SameLeviFamily A.D.M (A.family s)
  B' : ∀ s, SameLeviFamily A.D.M (w.act (A.family s))
  B'' : ∀ s, SameLeviFamily A.D.M ((back w).act (w.act (A.family s)))
  positive : OnChamber.{g,v,i,j} A w (ρ₀) id (arthurSameLevi ψ (C₀).X (C₀).Y (C₀).T)
    ((C₀).left ψ (I₀)) B
  negative : @OnChamber.{g,v,i,j} G _ _ _ _ K (A.translate w) (back w) mb mr (ρ₁)
    (fun s => -s) (fun s => arthurSameLevi ψ other.X other.Y other.T (-s))
    (fun s => (reverseCorrection ψ (C₀) other (I₀) (I₁) : ℂ) * other.left ψ (I₁) (-s)) B'
  products : ArthurRelations A w B B' B''

variable [dn.IsHaarMeasure]

def ReflectionInput.specialize (H : ReflectionInput.{u,g,v,x,y,i,j} A w dn ψ τ inv)
    (line : IsLine A.family A.logDirection) (adm : A.A.IsAdmissible) :
    RegularPair A w dn (X.maximalMultiplier ψ τ (I₀))
      (fun s => (reverseCorrection ψ (C₀) H.other (I₀) (I₁) : ℂ) *
        H.other.multiplier ψ (I₁) (-s)) H.ν H.β := by
  classical
  letI := H.haar
  letI := H.haarM
  letI := H.finiteM
  let blocks : LeviParabolic A.D.M → LeviParabolic A.D.M → ArthurBlock X.F :=
    fun P _ => if P = A.D.toLevi then C₀ else H.other
  have h : blocks A.D.toLevi w.pullback = C₀ := by simp [blocks]
  have h' : blocks w.pullback A.D.toLevi = H.other := by
    dsimp only [blocks]
    split
    · exact (H.consistent (by assumption)).symm
    · rfl
  have geo : Geometry K.toSubgroup w H.dm dn (ρ₀) (ρ₁) :=
    ⟨A.compact, K.isOpen, A.iwasawa, A.closed, A.projection, H.positive.2.1.1,
      H.reciprocal, H.right, H.preserves, ⟨continuous_quotient_mk'.measurable, rfl⟩,
      ⟨continuous_quotient_mk'.measurable, rfl⟩⟩
  have t := maximalRegularity.{u,g,v,x,y,i,j} A w H.ν H.dm dn (ρ₀) (ρ₁) A.logDirection H.β _
    H.tensor ψ blocks inv H.B H.B' H.B'' geo line A.continuous_logDirection A.logDirection_mul
    H.inner H.gl H.below (A.admissible_point adm 0) (A.admissible_reflection w adm 0)
  rw [h,h'] at t
  have hspec := t H.opp H.unit H.positive H.negative H.products
  apply Classical.choice
  obtain ⟨c,hc,S,V,hS,hV,hpair⟩ := hspec
  exact ⟨⟨c,hc,S,V,hS,hV,H.inner,hpair⟩⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
