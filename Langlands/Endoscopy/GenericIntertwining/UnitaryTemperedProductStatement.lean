import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviParameter
import Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame
import Langlands.Endoscopy.GenericIntertwining.PadicScalarData

/-! # Products of Arthur's normalized Weyl operators on quasi-split unitary groups for tempered representations

Proposition 1.7.2 of AGIKMS v3 on the matrix model `QuasiSplitUnitary.points F E₀ b n` of the
quasi-split unitary group of a quadratic extension `E₀/F` of p-adic fields, for an irreducible
representation `π` of a standard Levi subgroup whose unramified twist `π_{s₀}` has a tempered
Levi parameter (`QuasiSplitUnitary.IsTemperedLeviParameter`), with the L-normalization given by
the Weil–Deligne pairs of that parameter. The same-Levi parts are the values at `s₀` of Arthur's
normalized family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)`; their multiplicativity on the parabolic
decompositions of the Levi subgroup is a hypothesis. The scalars are those of any parameter
datum whose pairs are the unitary block pairs of the Levi parameter of `π_{s₀}` and whose
rank-one splitting is the one of the quadratic field `E'` of the parameter.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open Weil.Local Parameter
open _root_.Langlands.Endoscopy.Classification
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

universe u v w y uP uA vL wL i g r o a z

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split unitary groups at an unramified twist `π_{s₀}`
with a tempered Levi parameter, for Tits lifts with a Tits correction and Arthur's normalized
same-Levi operators at `s₀`, assuming their multiplicativity on `P(M)`; the scalars are those of
the unitary block pairs of the Levi parameter of `π_{s₀}`, with the rank-one splitting of its
quadratic field. -/
def UnitaryTemperedProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E₀ : PadicField.{w} p)
    [Algebra F.Carrier E₀.Carrier] [Algebra.IsQuadraticExtension F.Carrier E₀.Carrier]
    [IsScalarTower (Padic p) F.Carrier E₀.Carrier]
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
    (b : SplitBC.Family) (n : ℕ) (c₁ c₂ c₃ : Cuts n)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length →
      ClassicalTits.Lattice (SplitBC.size b n))
    (pair : Weight (SplitBC.size b n) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (QuasiSplitUnitary.points F E₀ b n)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field E₀.Carrier :=
      ((algebraMap F.Carrier E₀.Carrier).comp
        (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (Unitary.level b c₁) →
  ∀ (w w' : Signed (SplitBC.size b n)), w.valid .linear →
    (Unitary.level b c₁).Relative (Unitary.level b c₂) w →
  ∀ (P : Path (Weight (SplitBC.size b n))) (x : (Unitary.level b c₁).splitCenter)
    (c : Weight (SplitBC.size b n) → (Unitary.level b c₁).splitCenter)
    (A R : Path (ClassicalTits.Lattice (SplitBC.size b n))),
    ClassicalWeight.Realizes (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) w w' P x c →
    ClassicalFold.Realizes (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) w w' A R →
  ∀ (h : (Unitary.frame F E₀ b n).Realizes (Unitary.level b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₁)
      (baseExtension F).field)
    {r : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₂)}
    {s : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₂) (QuasiSplitUnitary.standardParabolic F E₀ b c₃)}
    {t : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₃)}
    (q : Correction h w w' r s t),
    (Unitary.frame F E₀ b n).read r.rep = ClassicalTits.matrix .linear E₀.Carrier w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (π : Representation ℂ (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M V)
    (Jπ : ∀ z, SameLeviFamily (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M
      (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M
      (r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z)))
    (s₀ : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length → ℂ),
    IsCompact (K : Set (QuasiSplitUnitary.points F E₀ b n)) →
    IsOpen (K : Set (QuasiSplitUnitary.points F E₀ b n)) → r.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M,
      ∀ g : QuasiSplitUnitary.points F E₀ b n, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ (D : Extension F) (κ : D.field ≃ₐ[Padic p] E₀.Carrier)
    (cGL : FullMap.{w,uP,uA} E₀), IsFullCorrespondence E₀ cGL →
  ∀ (qD : Quadratic (localWeilGroup F))
    (Λ : LocalSystem.{u,vL,wL,i,g,r,o,a} (localWeilGroup F))
    (ψL : (QuasiSplitUnitary.unitaryIndex qD (SplitBC.size b (n - c₁.last))).Param)
    (e : ((Λ.table (QuasiSplitUnitary.unitaryIndex qD (SplitBC.size b (n - c₁.last))).extension).group
      ((QuasiSplitUnitary.unitaryIndex qD (SplitBC.size b (n - c₁.last))).key ψL)).X ≃ₜ*
        QuasiSplitUnitary.points F E₀ b (n - c₁.last))
    (X : Weight (SplitBC.size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    {W : c₁.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c₁.ends, Representation ℂ (GL (Fin (c₁.width k)) E₀.Carrier) (W k))
    {Uσ : Type z} [AddCommGroup Uσ] [Module ℂ Uσ]
    (σ : Representation ℂ (QuasiSplitUnitary.points F E₀ b (n - c₁.last)) Uσ),
    QuasiSplitUnitary.IsTemperedLeviParameter F E₀ D κ b c₁ (GLNormalization.artinMap E₀ cGL)
      qD Λ ψL e X
      (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) τ σ →
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M)
        (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M)
        (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ))
        (unitaryArthurMeasure F E₀ b n μF) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M)
        (fun z => r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M)
        (fun z => r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z))
        (unitaryArthurMeasure F E₀ b n μF) Jπ' →
    let Rπ := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M)
      (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ)) Jπ
      (fun z => normalizingFactor (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M N
        (frameWeightData (Unitary.frame F E₀ b n) (Unitary.level b c₁) wt pair cont) z) s₀
    let Rπ' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M)
      (fun z => r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z)) Jπ'
      (fun z => normalizingFactor (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M N
        (frameWeightData (Unitary.frame F E₀ b n) (Unitary.level b c₂) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β))) z) s₀
    Rπ.MultiplicativeOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M) →
  ∀ (hD : Module.finrank F.Carrier D.field = 2) (σW : ClassicalReflection.Tower.base F)
    (hσW : σW ∉ ClassicalReflection.Tower.sub F D)
    (J : PadicClassical.Parameter.{u,v} ψ C.w (Unitary.level b c₁) P),
    UnitaryBlockPairs hD σW hσW (SplitBC.size b (n - c₁.last)) (Unitary.level b c₁) X J.pair →
    J.splitting.IsQuadraticOver D →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    t.normalizedOperator
        (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) Rπ B.direct =
      ((QuasiSplitUnitary.standardParabolic F E₀ b c₃).map
          (q.p.cast (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀))).comp
        ((s.normalizedOperator (r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀)) Rπ' B.second).comp
          (r.normalizedOperator (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
