import Langlands.Ngo.Nonstandard.GlobalProduct
import Langlands.Ngo.Nonstandard.StableTrace
import Langlands.Ngo.Nonstandard.LatticeDescent

/-! # Descent of the stable trace comparison to paired local Lie integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme.GaloisPoint
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ToralTwist
universe u v i j y z r

attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft

/-- Two global product presentations over one finite extension, with a finite
surjection between the neutral quotients and a common coefficient prime. -/
structure TracePair (k : Type r) [Field k] (G H : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {X Y : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (b : SchemeAction H.toGrp Y) where
  E : Type r
  [field : Field E]
  [algebra : Algebra k E]
  [finite : Finite E]
  L : GlobalProduct k G a E
  R : GlobalProduct k H b E
  [left_qc : QuasiCompact L.seq.P.X.hom]
  [right_qc : QuasiCompact R.seq.P.X.hom]
  [left_lft : LocallyOfFiniteType L.space.hom]
  [right_lft : LocallyOfFiniteType R.space.hom]
  [left_compact : QuasiCompact L.space.hom]
  [right_compact : QuasiCompact R.space.hom]
  [left_sep : IsSeparated L.space.hom]
  [right_sep : IsSeparated R.space.hom]
  q : finiteTypeIdentityComponent L.seq.A.toGrp ⟶ finiteTypeIdentityComponent R.seq.A.toGrp
  [isFinite : IsFinite q.hom.hom.left]
  [onto : Surjective q.hom.hom.left]
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  [different : Fact (ringChar E ≠ ℓ)]

namespace TracePair
attribute [local instance] field algebra finite left_qc right_qc left_lft right_lft
  left_compact right_compact left_sep right_sep isFinite onto prime different

variable {k : Type r} [Field k] {G H : CommGroupScheme (Spec (.of k))}
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {X Y : Over (Spec (.of k))} {a : SchemeAction G.toGrp X} {b : SchemeAction H.toGrp Y}
    (D : TracePair k G H a b)

/-- Degree of the extension over which both global actions are given. -/
abbrev degree := Module.finrank k D.E

private theorem field_prime : Fact (ringChar D.E).Prime := ⟨CharP.char_is_prime D.E _⟩
private theorem closure_prime : Fact (ringChar (AlgebraicClosure D.E)).Prime :=
  ⟨Algebra.ringChar_eq D.E (AlgebraicClosure D.E) ▸ D.field_prime.out⟩
private theorem closure_ne : Fact (ringChar (AlgebraicClosure D.E) ≠ D.ℓ) :=
  ⟨Algebra.ringChar_eq D.E (AlgebraicClosure D.E) ▸ D.different.out⟩
attribute [local instance] field_prime closure_prime closure_ne

/-- Stable trace on the first global space. -/
def leftTrace := stableTrace D.ℓ D.E D.L.seq.P D.L.action

/-- Stable trace on the second global space. -/
def rightTrace := stableTrace D.ℓ D.E D.R.seq.P D.R.action

/-- At any one extension, equality of global stable traces is equivalent to
equality of the normalized local masses in the corresponding degree. -/
theorem trace_eq_iff [Finite k] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a D.degree))
    (hg : GroupoidCardinality.IsFinite (DegreeTwists k H b D.degree)) :
    D.leftTrace = D.rightTrace ↔
      degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) D.degree hf =
        degreeMass k H b (1 : geometricPoints k H →* ℂˣ) (fun _ => rfl) D.degree hg := by
  let t := GaloisRepresentation.padicAlgClComplexEquiv D.ℓ
  rw [← t.injective.eq_iff, leftTrace, rightTrace,
    stableTrace_eq _ _ _ _ (D.L.finite_global hf), stableTrace_eq _ _ _ _ (D.R.finite_global hg)]
  exact D.L.count_eq_iff hf D.R hg D.q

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

/-- The global presentations and the auxiliary places may vary with the degree.
Only the two local scheme models are fixed throughout the descent. -/
theorem matchedLieIntegrals_of_global_traces (n₀ : ℕ)
    (ht : ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ D : TracePair κ U.G U'.G U.a U'.a,
      D.degree = n ∧ D.leftTrace = D.rightTrace) : MatchedLieIntegrals ψ g h J K s t := by
  apply matchedLieIntegrals_of_lattice_tail ψ g h J K U U' hp hq hx hy good together paired reg n₀
  intro n hn hn₀
  obtain ⟨D, rfl, hD⟩ := ht n hn hn₀
  exact (D.trace_eq_iff ((U.finite P.compatM D.degree hn).of_equivalence (U.twistsEquiv P.compatM D.degree).symm)
    ((U'.finite Q.compatM D.degree hn).of_equivalence (U'.twistsEquiv Q.compatM D.degree).symm)).mp hD

end Langlands.Ngo.Nonstandard
