import Langlands.Endoscopy.CoTempered.FlagJacquet
import Langlands.Representation.Plancherel.DynamicCommonLeviPresentations
import Langlands.Representation.Plancherel.UnramifiedRationalJacquetGeometryFiniteness
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # A positive inducing chart for the rational flag of a cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Support.DynamicFlag
open RealTorusSpace Aubert.General Aubert.General.RationalPointFamily
open Aubert.General.RepresentedParabolic Mixed.FlagTorus
open Plancherel.DynamicCommonLeviPresentations
universe u v
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

section
variable {H L : Type u} [Group H] [Group L] [TopologicalSpace H] [TopologicalSpace L]
  (e : H ≃ₜ* L) (ψ : L →* ℂˣ) (ho : IsOpen (ψ.ker : Set L)) (B : SmoothRep.{0,u,v} ℂ H)

/-- Retwisting the pulled-back inducing module recovers its original action. -/
def retwist : Representation.Equiv
    ((twist ψ (((SmoothRep.pullbackFunctor e.symm).obj B).twist ψ⁻¹
      (isOpen_ker_inv ho)).representation).comp e.toMonoidHom) B.representation := by
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_
  intro m
  apply LinearMap.ext
  intro x
  change (ψ (e m) : ℂ) • ((ψ (e m))⁻¹ : ℂˣ).val • B.representation (e.symm (e m)) x =
    B.representation m x
  rw [e.symm_apply_apply, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  (hG : IsConnectedReductive G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "χ'" => Dynamic.inverseCocharacter χ
local notation "Q₀" => pointFlag hG χ
local notation "R₀" => (Dynamic.unipotent (χ')).rationalPoints

/-- The two signs of the cocharacter use one split component of the same centralizer. -/
def pair : CommonData χ χ (χ') :=
  commonData χ χ (χ') hG rfl (Dynamic.centralizer_inverseCocharacter χ)

local notation "D₀" => pair hG χ
local notation "D₁" => (D₀).first
local notation "D₂" => (D₀).second
local notation "hp₁" => (D₁).r.isCompatible.parabolic
local notation "hl₁" => (D₁).r.isCompatible.levi
local notation "T₀" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The common model for the negative sign realizes the exact ambient Levi map. -/
def opposite : OppositeLeviParabolicData (D₁).p (D₁).l where
  parabolic := (D₂).P
  radical := (D₂).U
  inclusion := (D₂).p
  levi := (D₂).l
  unipotent := (D₂).n
  isParabolic := (D₂).r.isCompatible.parabolic
  isLevi := (D₂).r.isCompatible.levi
  isRadical := (D₂).radical
  multiplication := (D₂).r.isIso_subgroupMultiplication_of_radical (D₂).radical
  levi_comp := (D₂).levi_comp.trans (D₁).levi_comp.symm
  intersection := by
    have eq : SubgroupFunctor.range (D₁).p ⊓ SubgroupFunctor.range (D₂).p =
        SubgroupFunctor.range ((D₁).l ≫ (D₁).p) := by
      rw [(D₁).realizes.parabolic, (D₂).realizes.parabolic, (D₁).realizes.levi]
      exact Dynamic.parabolic_inf_opposite_eq_centralizer χ
    exact congrArg (fun S : SubgroupFunctor G => S.carrier (T₀)) eq

omit [Smooth G.X.hom] in
theorem levi : pointImage ((D₁).l ≫ (D₁).p) = (Q₀).M :=
  congrArg (fun S : SubgroupFunctor G => S.carrier (T₀)) (D₁).realizes.levi

/-- Use reflections of the actual maximal split torus in the positive presentation. -/
def reflections : haveI := (D₁).r.isCompatible.maximalSplit.isSplitSubtorus.mono
    RelativeRootReflectionData (D₁).r.data.i := by
  haveI := (D₁).r.isCompatible.maximalSplit.isSplitSubtorus.mono
  exact Classical.choose (relativeRootReflectionExistence k G hG (D₁).r.data.T
    (D₁).r.data.i (D₁).r.isCompatible.maximalSplit)

local notation "X₀" => leviUnramifiedCharacters (D₁).l (hl₁)

/-- Remove the specified unramified exponent from the entire inducing module. -/
def base (B : SmoothRep.{0,u,max u v} ℂ (Q₀).M) (ψ : X₀) :
    letI := leviPointTopology (D₁).l (hl₁)
    SmoothRep.{0,u,max u v} ℂ (rationalPoints (Plancherel.DynamicOppositeStandardIntertwining.parameterScheme χ)) :=
  letI := leviPointTopology (D₁).l (hl₁)
  haveI := leviPoints_nonarchimedeanGroup (D₁).p (D₁).l (hp₁) (hl₁)
  ((SmoothRep.pullbackFunctor (leviChart (hp₁) (hl₁) (levi hG χ))).obj B).twist
    ψ.val.toMonoidHom⁻¹ (isOpen_ker_inv (Plancherel.unramifiedCharacter_isOpen_ker _ ψ))

def InChamber (ψ : X₀) : Prop :=
  haveI := (D₁).r.isCompatible.maximalSplit.isSplitSubtorus.mono
  leviUnramifiedRealPart (D₁).l (hl₁) (D₀).a (D₁).r.isCompatible.splitComponent ψ ∈
    restrictedCorootChamber (D₁).r.data.i (D₁).r.data.ν (D₁).r.data.J (D₁).r.data.f
      (reflections hG χ)

/-- The two representation-theoretic tests suffice on any dynamic flag. -/
def positive (B : SmoothRep.{0,u,max u v} ℂ (Q₀).M) (ψ : X₀)
    (ht : haveI := (hl₁).isConnectedReductive.isAffineHom
      letI := leviPointTopology (D₁).l (hl₁)
      haveI := leviPoints_locallyCompactSpace (D₁).p (D₁).l (hp₁) (hl₁)
      haveI := leviPoints_nonarchimedeanGroup (D₁).p (D₁).l (hp₁) (hl₁)
      IsNormalizedExponentTempered (hl₁).isConnectedReductive (base hG χ B ψ))
    (hc : InChamber hG χ ψ) : PositiveFlag.{u,v} (Q₀) (R₀) B := by
  apply PositiveFlag.rational hG χ
  exact { P := (D₁).P, M := _, N := (D₁).U, p := (D₁).p, l := (D₁).l, r := (D₁).n
          hp := hp₁, hl := hl₁, hr := (D₁).radical
          hmul := (D₁).r.isIso_subgroupMultiplication_of_radical (D₁).radical
          O := opposite hG χ
          hP := congrArg (fun S : SubgroupFunctor G => S.carrier (T₀)) (D₁).realizes.parabolic
          hL := levi hG χ
          hN := congrArg (fun S : SubgroupFunctor G => S.carrier (T₀)) (D₁).realizes.radical
          hR := congrArg (fun S : SubgroupFunctor G => S.carrier (T₀)) (D₂).realizes.radical
          A := (D₀).T, a := (D₀).a, pres := (D₁).r, reflection := reflections hG χ
          σ := base hG χ B ψ, ψ := ψ, tempered := ht, positive := hc
          chart := by
            letI := leviPointTopology (D₁).l (hl₁)
            haveI := leviPoints_nonarchimedeanGroup (D₁).p (D₁).l (hp₁) (hl₁)
            exact retwist (leviChart (hp₁) (hl₁) (levi hG χ)).symm ψ.val.toMonoidHom
              (Plancherel.unramifiedCharacter_isOpen_ker _ ψ) B }

end Langlands.Endoscopy.CoTempered.MainDiagram.Support.DynamicFlag
