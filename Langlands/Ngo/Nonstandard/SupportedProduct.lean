import Langlands.Ngo.Nonstandard.ProductDescent
import Langlands.Ngo.Nonstandard.ArithmeticComparison
import Langlands.Ngo.Nonstandard.StableFiber

/-! # From support on the good open to local Lie integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme.GaloisPoint
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ToralTwist Geometry.Perverse
universe u v i j y z r w

attribute [local instance 30000] adicDerived
attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft

section

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type r) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- Two complexes on a common base with support on a cover and the torsor
comparison on a smooth irreducible affine open. -/
structure GoodOpenData where
  X : Over (Spec (.of k))
  [lft : LocallyOfFiniteType X.hom]
  [qc : QuasiCompact X.hom]
  [sep : IsSeparated X.hom]
  C : Db ℓ X.left
  F : Db ℓ X.left
  U : Scheme.{r}
  j : U ⟶ X.left
  [imm : IsOpenImmersion j]
  [irr : IrreducibleSpace U]
  [aff : IsAffine U]
  d : ℕ
  [smooth : SmoothOfRelativeDimension d (j ≫ X.hom)]
  E : Type r
  [field : Field E]
  base : IsFiniteOrGeometric E
  different : ringChar E ≠ ℓ
  D : SupportCover.{r,w} ℓ E j
  left_support : ∀ i, D.HasSupportedLift (perverseGrading X.hom C i)
  right_support : ∀ i, D.HasSupportedLift (perverseGrading X.hom F i)
  left_lisse : LisseCohomology ℓ ((pull ℓ j).obj C)
  right_lisse : LisseCohomology ℓ ((pull ℓ j).obj F)
  transverse :
    letI : Smooth (j ≫ X.hom) := SmoothOfRelativeDimension.smooth d _
    ∀ y, TransverseAt (j ≫ X.hom) y (smoothMonodromy (j ≫ X.hom) ℓ)
      (ordinaryLisse _ left_lisse) (ordinaryLisse _ right_lisse)

end

attribute [local instance] GoodOpenData.lft GoodOpenData.qc GoodOpenData.sep
  GoodOpenData.imm GoodOpenData.irr GoodOpenData.aff GoodOpenData.smooth GoodOpenData.field

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type r} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    (S : GoodOpenData.{r,w} ℓ k)

theorem GoodOpenData.comparison :
    GradedComparison (perverseGrading S.X.hom S.C) (perverseGrading S.X.hom S.F) := by
  have : Smooth (S.j ≫ S.X.hom) := SmoothOfRelativeDimension.smooth S.d _
  exact gradedComparison_of_complex S.j S.X.hom S.D S.base S.different S.d S.C S.F
    S.left_support S.right_support S.left_lisse S.right_lisse S.transverse

theorem GoodOpenData.localPowerTrace_eq (x : S.X.left.finitePoints) (m : ℕ) (hm : 0 < m) :
    localPowerTrace ℓ S.X x S.C m = localPowerTrace ℓ S.X x S.F m :=
  (localPowerTrace_eq_iff ℓ S.X x S.C S.F).mp
    (fun n _ y _ => S.comparison.arithmeticTrace_eq S.X n y) m hm

end

namespace TracePair
attribute [local instance] field algebra finite left_qc right_qc left_lft right_lft
  left_compact right_compact left_sep right_sep isFinite onto prime different

variable {k : Type r} [Field k] {G H : CommGroupScheme (Spec (.of k))}
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {X Y : Over (Spec (.of k))} {a : SchemeAction G.toGrp X} {b : SchemeAction H.toGrp Y}
    (D : TracePair k G H a b)

local instance : Fintype D.E := Fintype.ofFinite _
local instance : Fact (ringChar D.E).Prime := ⟨CharP.char_is_prime D.E _⟩
local instance : Fact (ringChar (AlgebraicClosure D.E)).Prime := by
  rw [← Algebra.ringChar_eq D.E (AlgebraicClosure D.E)]
  infer_instance
local instance : Fact (ringChar (AlgebraicClosure D.E) ≠ D.ℓ) := by
  rw [← Algebra.ringChar_eq D.E (AlgebraicClosure D.E)]
  infer_instance

/-- Both global products realize cohomology stalks at the same point of a good
open. The point can lie outside the open used for the torsor calculation. -/
def Realized : Prop :=
  ∃ (S : GoodOpenData.{r,w} D.ℓ D.E) (x : S.X.left.finitePoints),
    IsStableFiber D.ℓ S.X x S.C D.L.seq.P D.L.action ∧
    IsStableFiber D.ℓ S.X x S.F D.R.seq.P D.R.action

theorem Realized.powerTrace_eq (h : D.Realized.{r,w}) (m : ℕ) (hm : 0 < m) :
    stablePowerTrace D.ℓ D.E D.L.seq.P D.L.action m =
      stablePowerTrace D.ℓ D.E D.R.seq.P D.R.action m := by
  obtain ⟨S, x, hl, hr⟩ := h
  rw [← hl.powerTrace, ← hr.powerTrace]
  exact S.localPowerTrace_eq x m hm

theorem Realized.trace_eq (h : D.Realized.{r,w}) : D.leftTrace = D.rightTrace := by
  have he := h.powerTrace_eq D 1 Nat.one_pos
  rwa [stablePowerTrace_one, stablePowerTrace_one] at he

end TracePair

attribute [local instance] LatticeModel.group_lft LatticeModel.space_lft
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
open ReductiveLieOrbit.PicardData
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
  (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
  {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle}
  (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom))
  {s : ReductiveLieOrbit J.group} {t : ReductiveLieOrbit K.group}
  {𝓙 : IntegralModel ↥𝒪[F] F J.group.toGrp} {𝓚 : IntegralModel ↥𝒪[F] F K.group.toGrp}
  {P : s.PicardData 𝓙} {Q : t.PicardData 𝓚}
  {κ : Type*} [Field κ] [Finite κ] (U : P.SchemeModel κ) (U' : Q.SchemeModel κ)
  (hp : ∀ z, P.ρ z = z → z ∈ Set.range (algebraMap F P.Ω))
  (hq : ∀ z, Q.ρ z = z → z ∈ Set.range (algebraMap F Q.Ω))
  {I : BoundedTorusModel J.group} {I' : BoundedTorusModel K.group}
  (hx : (P.latticeExtensions U hp).HasNeutralKernel I)
  (hy : (Q.latticeExtensions U' hq).HasNeutralKernel I')
  (good : GoodResidueCharacteristic ψ k) (together : ∀ d, ψ.ActsTogether (a d) (b d))
  (paired : IsPairedTwistIso ψ M N g h) (reg : c.left ⁻¹ᵁ M.regular = ⊤)

include hx hy good together paired reg

/-- Globalize in every sufficiently large degree, with stable fibers at a
common point of a base satisfying the support and transverse hypotheses. -/
theorem matchedLieIntegrals_of_supported_products (n₀ : ℕ)
    (hD : ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ D : TracePair κ U.G U'.G U.a U'.a,
      D.degree = n ∧ D.Realized.{_,w}) : MatchedLieIntegrals ψ g h J K s t := by
  apply matchedLieIntegrals_of_global_traces ψ g h J K U U' hp hq hx hy good together paired reg n₀
  intro n hn hn₀
  obtain ⟨D, hdeg, hreal⟩ := hD n hn hn₀
  exact ⟨D, hdeg, hreal.trace_eq D⟩

end Langlands.Ngo.Nonstandard
