import Langlands.Ngo.Nonstandard.PicardMass
import Langlands.Ngo.Nonstandard.TorusHaar
import Langlands.Ngo.Nonstandard.HaarCountProof

/-! # Comparing two local Picard counts with their respective index factors -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MulAction MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

open Counting TwistedCoset GroupoidCardinality Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l

variable {k : Type i} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp) (dt : pointMeasure J)

local notation "R" => rationalPoints J.toGrp
local instance : TopologicalSpace R := rationalPointTopology k J.X
local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp
local instance : T2Space R := rationalPoint_t2Space k J.toGrp
local instance : MeasurableSpace R := borel _
local instance : BorelSpace R := ⟨rfl⟩

set_option maxHeartbeats 1800000 in
/-- A local Picard action with its comparison to a normalized stable orbit.
The two integrality conditions on the coset locus are expressed using `L` and `V`. -/
structure PicardPresentation where
  Ω : Type i
  [fieldΩ : Field Ω]
  [valuationΩ : ValuativeRel Ω]
  [algebraΩ : Algebra k Ω]
  [extensionΩ : ValuativeExtension k Ω]
  ρ : Ω ≃ₐ[k] Ω
  hρ : ∀ z : Ω, ρ z ∈ Set.range (algebraMap ↥𝒪[Ω] Ω) ↔ z ∈ Set.range (algebraMap ↥𝒪[Ω] Ω)
  Γ : Type r
  [groupΓ : Group Γ]
  [topΓ : TopologicalSpace Γ]
  B : Type u
  [groupB : Group B]
  [galoisB : MulDistribMulAction Γ B]
  X : Type v
  [galoisX : MulAction Γ X]
  [actionX : MulAction B X]
  [compatX : SMulDistribClass Γ B X]
  x : fixedPoints Γ X
  [classes : Finite (RationalClasses B x)]
  locallyConstant : ∀ b : B, IsLocallyConstant (fun z : Γ => z • b)
  A : OrbitalFamily B x
  G : Type w
  [groupG : Group G]
  σ : G ≃* G
  Y : Type t
  [actionY : MulAction G Y]
  θ : Y ≃ Y
  compatY : ∀ g y, θ (g • y) = σ g • θ y
  [topF : TopologicalSpace (fixedGroup Γ B)]
  [groupTopF : IsTopologicalGroup (fixedGroup Γ B)]
  [measF : MeasurableSpace (fixedGroup Γ B)]
  [borelF : BorelSpace (fixedGroup Γ B)]
  [t2F : T2Space (fixedGroup Γ B)]
  [topQ : TopologicalSpace (rational σ)]
  [groupTopQ : IsTopologicalGroup (rational σ)]
  [measQ : MeasurableSpace (rational σ)]
  [borelQ : BorelSpace (rational σ)]
  E : (fixedGroup Γ B) ≃ₜ* (rational σ)
  f : fixedPoints Γ X ≃ {y : Y // θ y = y}
  equivariant : ∀ a : fixedGroup Γ B, ∀ p q : fixedPoints Γ X,
    a • p.val = q.val ↔ E a • (f p).val = (f q).val
  orbit_iff : ∀ p : fixedPoints Γ X, p.val ∈ orbit B x.val ↔ (f p).val ∈ orbit G (f x).val
  K : Subgroup (fixedGroup Γ B)
  L : Subgroup G
  U : Set X
  V : Set Y
  stableL : ∀ k ∈ L, σ k ∈ L
  langL : ∀ k ∈ L, ∃ a ∈ L, k * σ a = a
  stableV : ∀ k ∈ L, ∀ z ∈ V, k • z ∈ V
  integral_iff : ∀ a, E a ∈ integral σ L ↔ a ∈ K
  test_iff : ∀ p : fixedPoints Γ X, (f p).val ∈ V ↔ p.val ∈ U
  c : rationalPoints (baseChanged k Ω J.toGrp) ≃* stabilizer G (f x).val
  conjugate : ∀ a, (c (rationalConjugate k Ω J.toGrp ρ a)).val = σ (c a).val
  langJ : ∀ a ∈ (𝓙.baseChangeValued Ω).integralPoints,
    ∃ b ∈ (𝓙.baseChangeValued Ω).integralPoints, a * rationalConjugate k Ω J.toGrp ρ b = b
  M : Type l
  [actionM : MulAction (PicardPoints 𝓙 Ω) M]
  τ : M ≃ M
  compatM : ∀ a m, τ (a • m) = picardAut 𝓙 Ω ρ hρ a • τ m
  [skeleton : Finite (Skeleton (TwistedGroupoid (picardAut 𝓙 Ω ρ hρ) τ compatM))]
  D : M ≃ ↥(locus L (f x).val V)
  twistD : ∀ m, (D (τ m)).val = TwistedCoset.twist σ L stableL 1 (D m).val
  actionD : ∀ a m, (D (picardClass 𝓙 Ω a • m)).val = (c a).val • (D m).val
  e : R ≃ₜ* stabilizer (fixedGroup Γ B) x.val
  extension : ∀ a, (c (rationalExtend k Ω J.toGrp a)).val = (E (e a).val).val
  κ : stabilizer (rational σ) (f x).val →* isotropy B x
  isotropy_eq : ∀ a, (κ a).val = (E.symm a.val).val
  transport : ∀ (b : Transporter B x) (g : G), g • (f x).val = (f ⟨b.val • x.val, b.property⟩).val →
    ∀ (a : stabilizer (rational σ) (f x).val) (d : fixedGroup Γ B),
      d.val = b.val * (κ a).val * b.val⁻¹ → (E d).val = g * a.val.val * g⁻¹
  dg : Measure (fixedGroup Γ B)
  [haarG : dg.IsHaarMeasure]
  [haarJ : dt.IsHaarMeasure]
  openK : IsOpen (K : Set (fixedGroup Γ B))
  compactK : IsCompact (K : Set (fixedGroup Γ B))
  volumeK : dg (K : Set (fixedGroup Γ B)) = 1
  normalized : IsNormalized B x ((toIsotropy B x).comp e.toMonoidHom) dg dt A

namespace PicardPresentation

variable {𝓙 dt} (P : PicardPresentation 𝓙 dt)

attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ groupΓ topΓ groupB galoisB
  galoisX actionX compatX classes groupG actionY topF groupTopF measF borelF t2F topQ groupTopQ
  measQ borelQ actionM skeleton haarG

/-- Stable orbital integral of the unit test in the specified rational action. -/
def orbital : ℂ := stableOrbitalIntegral P.B P.x P.A (unitTest P.U)

local notation "C" => TwistedGroupoid (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM

set_option maxHeartbeats 1800000 in
theorem mass : ∃ hf : GroupoidCardinality.IsFinite C,
    stableCard hf = (dt.real (𝓙.integralPoints : Set R) : ℂ) * P.orbital := by
  let := P.haarJ
  exact stableMass_picard 𝓙 P.Ω P.ρ P.hρ P.Γ P.B P.X P.x P.locallyConstant P.A P.G P.σ P.Y
    P.θ P.compatY P.E P.f P.equivariant P.orbit_iff P.K P.L P.U P.V P.stableL P.langL P.stableV
    P.integral_iff P.test_iff P.c P.conjugate P.langJ P.M P.τ P.compatM P.D P.twistD P.actionD
    P.e P.extension P.κ P.isotropy_eq P.transport P.dg dt _ rfl P.openK P.compactK P.volumeK P.normalized

/-- The unweighted count of the twisted Picard quotient. -/
def count : ℂ := stableCard P.mass.choose

theorem count_eq : P.count = (dt.real (𝓙.integralPoints : Set R) : ℂ) * P.orbital :=
  P.mass.choose_spec

end PicardPresentation

variable {K : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine K.X.left]
  [LocallyOfFiniteType K.X.hom] (𝓚 : IntegralModel ↥𝒪[k] k K.toGrp) (du : pointMeasure K)

/-- The two relative indices use the intersection of the image and the second
integral subgroup. The kernel contributes on the second side. -/
def BalancedPicardCount (p : J ⟶ K) (m n : ℂ) : Prop :=
  let f := rationalPoints.map (CommGroupScheme.groupHom p)
  let I := 𝓙.integralPoints.map f
  let a := I.relIndex 𝓚.integralPoints
  let b := Nat.card ↥(𝓙.integralPoints ⊓ f.ker) * 𝓚.integralPoints.relIndex I
  (a : ℂ) * m = (b : ℂ) * n

omit [TopologicalSpace k] [IsNonarchimedeanLocalField k] [IsAffine J.X.left] [IsAffine K.X.left]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType K.X.hom] in
/-- A map surjective on the two integral subgroups leaves just the kernel factor. -/
theorem balancedPicardCount_of_image (p : J ⟶ K) (m n : ℂ)
    (h : 𝓙.integralPoints.map (rationalPoints.map (CommGroupScheme.groupHom p)) = 𝓚.integralPoints) :
    BalancedPicardCount 𝓙 𝓚 p m n ↔
      m = (Nat.card ↥(𝓙.integralPoints ⊓ (rationalPoints.map (CommGroupScheme.groupHom p)).ker) : ℂ) * n := by
  simp only [BalancedPicardCount, h, Subgroup.relIndex_self, mul_one, Nat.cast_one, one_mul]

variable {𝓙 dt 𝓚 du} (P : PicardPresentation 𝓙 dt) (Q : PicardPresentation 𝓚 du)

/-- Cancel the volumes of both integral subgroups using the matched measures. -/
theorem balancedPicardCount_iff (p : J ⟶ K)
    (hp : MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom p)) dt du) :
    BalancedPicardCount 𝓙 𝓚 p P.count Q.count ↔ P.orbital = Q.orbital :=
  haarCount _ (integralOpen 𝓙) (integralOpen 𝓚) dt du (integralOpen_compact 𝓙)
    (integralOpen_compact 𝓚) hp P.count Q.count P.orbital Q.orbital P.count_eq Q.count_eq

open Langlands.Endoscopy.Nonstandard

/-- Paired measures supply an integral representative making the index formula
for these actual groupoid counts equivalent to equality of stable integrals. -/
theorem balancedPicardCount_of_paired {A B : BasedDatum} (ψ : Isogeny A B)
    (e : A.X ≃ₗ[ℤ] geometricCharacters J) (d : B.X ≃ₗ[ℤ] geometricCharacters K)
    (h : PairedHaar ψ e d dt du) :
    ∃ (n : ℕ) (p : J ⟶ K), (ringChar 𝓀[k]).Coprime n ∧ RepresentsMultiple e d ψ.pull n p ∧
      MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom p)) dt du ∧
      (BalancedPicardCount 𝓙 𝓚 p P.count Q.count ↔ P.orbital = Q.orbital) := by
  obtain ⟨n, p, hn, hp, hm⟩ := h
  exact ⟨n, p, hn, hp, hm, balancedPicardCount_iff P Q p hm⟩

end Langlands.Ngo.Nonstandard
