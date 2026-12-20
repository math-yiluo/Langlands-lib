import Langlands.Ngo.Nonstandard.LatticeModel
import Langlands.Ngo.Nonstandard.NeutralDescent

/-! # Paired Lie integrals from scheme actions with lattice quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ToralTwist
universe u v i j y z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace ReductiveLieOrbit.PicardData
attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ actionM PicardPowers.groupC

variable {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
  {d : ReductiveLieOrbit J} {𝓙 : IntegralModel ↥𝒪[F] F J.toGrp}
  (P : PicardData d 𝓙)

attribute [local instance] picardCommGroup neutralPicardGroup

/-- A scheme presentation of the local Picard action over a finite field. -/
abbrev SchemeModel (κ : Type*) [Field κ] [Finite κ] :=
  LatticeModel (P := PicardPoints 𝓙 P.Ω) (M := P.M) κ (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ

variable {κ : Type*} [Field κ] [Finite κ] (U : P.SchemeModel κ)
  (hp : ∀ z, P.ρ z = z → z ∈ Set.range (algebraMap F P.Ω))

/-- Use the geometric component projection of the scheme presentation. -/
def latticeExtensions := Extensions.mk (P := P) (U.powers P.compatM) hp

/-- Normalized stable scheme count at a positive degree. -/
def schemeCount (n : ℕ) (hn : 0 < n) : ℂ :=
  U.geometricMass n ((U.finite P.compatM n hn).of_equivalence (U.twistsEquiv P.compatM n).symm)

theorem latticeExtensions_mass (n : ℕ) (hn : 0 < n) :
    (P.latticeExtensions U hp).powers.mass n hn = P.schemeCount U n hn :=
  U.mass_eq_geometricMass _ (fun _ => Iff.rfl) n hn _

end ReductiveLieOrbit.PicardData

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

/-- Over the ground field the geometric products agree exactly when the paired
stable Lie orbital integrals agree for every pair of matching measures. -/
theorem matchedLieIntegrals_iff_schemeCount_one : MatchedLieIntegrals ψ g h J K s t ↔
    P.schemeCount U 1 Nat.one_pos = Q.schemeCount U' 1 Nat.one_pos := by
  rw [← P.latticeExtensions_mass U hp, ← Q.latticeExtensions_mass U' hq]
  exact matchedLieIntegrals_iff_mass_one ψ g h J K _ _ hx hy good together paired reg

/-- Apply the scheme version of Corollary 8.1.14 to the two local actions. -/
theorem matchedLieIntegrals_of_lattice_tail (N : ℕ)
    (ht : ∀ n (hn : 0 < n), N ≤ n → P.schemeCount U n hn = Q.schemeCount U' n hn) :
    MatchedLieIntegrals ψ g h J K s t := by
  apply (matchedLieIntegrals_iff_mass_one ψ g h J K _ _ hx hy good together paired reg).mpr
  refine U.mass_eq_of_tail U' (P.latticeExtensions U hp).powers (Q.latticeExtensions U' hq).powers
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) N ?_ 1 Nat.one_pos
  intro n hn hN
  rw [P.latticeExtensions_mass U hp, Q.latticeExtensions_mass U' hq]
  exact ht n hn hN

end Langlands.Ngo.Nonstandard
