import Langlands.Endoscopy.Weighted.ScalarStabilizer
import Langlands.Endoscopy.Weighted.TorusCharacterPeriod
import Langlands.Endoscopy.Weighted.TorusOrders
import Langlands.Endoscopy.Weighted.LocalFamilyCosets
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof

/-! # A common translation group for a local Lie class and its scalar extensions -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 140000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S) (c : LeviClasses (U.y b))

/-- A torus over the ground field representing the Levi centralizer of the
chosen rational class representative. -/
structure StabilizerTorus where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  j : T.toGrp ⟶ C.M
  maximal : IsMaximalTorus j
  centralizes : (Lie.elementCentralizer C.M (GeometricLie.endpoint (SeparableClosure F)
    C.M (U.y b) ((U.orbit b).A.repr c)).toMul).IsRepresentedBy j

/-- A choice independent of any extension of the local field. -/
def stabilizerTorus : U.StabilizerTorus b c := by
  apply Classical.choice
  obtain ⟨X, hx⟩ := toralOrbit_surjective S b.val
  obtain ⟨T, j, _, _, hm, hj, _⟩ := localStabilizerChart U
    (GeometricLie.weylUnitCentralizer _ C.P.toSplitPinning) b X hx c
  exact ⟨T, j, hm, hj⟩

namespace StabilizerTorus

variable {U b c} (R : U.StabilizerTorus b c)

/-- The same free abelian group will parametrize both translation lattices. -/
abbrev Parameters := TorusOrders.Parameters R.T

/-- The two factors control rational characters and the saturation of
the image of character orders, respectively. -/
def period : ℕ := TorusOrders.characterPeriod R.T R.maximal.1 *
  TranslationLattice.torsionOrder (LinearMap.range (TorusOrders.orders R.T))

theorem period_pos : 0 < R.period :=
  Nat.mul_pos (TorusOrders.characterPeriod_pos R.T R.maximal.1)
    (TorusOrders.torsionOrder_pos R.T R.maximal.1)

variable {K : Type u} [Field K] [Algebra F K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FiniteDimensional F K] [IsGalois F K]
  [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]
  {π' : UnramifiedQuotient K Γ} {C' : LocalLevi π' ρ S} (E : LeviExtension C.i C'.i)
  (U' : LocalLieFamily C' e) (b' : RegularParameter π' ρ S) (c' : LeviClasses (U'.y b'))

/-- The two normalized stabilizers have complements with corresponding
representatives whenever the extension preserves orders and satisfies
the degree congruence. -/
theorem lattices (hs : U.Standard) (hs' : U'.Standard)
    (n : rationalPoints C'.M)
    (hp : (show RationalLie.Space C'.G from (U'.family.data b').point c') =
      rationalPoints.map C'.i n • E.lie ((U.family.data b).point c))
    (hord : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (hσ : ∀ (σ : K ≃ₐ[F] K) (x : K), FML.ord K (σ x) = FML.ord K x)
    (hn : Module.finrank F K ≡ 1 [MOD R.period]) :
    ∃ (L : TranslationLattice (U.normalizedCosets b c hs).T R.Parameters)
      (L' : TranslationLattice (U'.normalizedCosets b' c' hs').T R.Parameters),
      ∀ t, rationalPoints.map C'.i n * E.point (L.trans t) =
        (show rationalPoints C'.G from L'.trans t) * rationalPoints.map C'.i n := by
  let P := U.normalizedCosets b c hs
  let Q := U'.normalizedCosets b' c' hs'
  have hi : IsClosedSubgroup C.i := by
    let p := C.parabolics.chart 0
    exact p.inclusion ▸ p.levi.isClosedSubgroup.comp p.parabolic.isClosedSubgroup
  have hj : IsClosedSubgroup C'.i := by
    let p := C'.parabolics.chart 0
    exact p.inclusion ▸ p.levi.isClosedSubgroup.comp p.parabolic.isClosedSubgroup
  have hT := R.maximal.1
  have : IsAffineHom R.T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine R.T.X.left := isAffine_of_isAffineHom R.T.X.hom
  have hK := IsTorus.baseChange_of_isAlgebraic F K R.T.toGrp hT
  have : IsAffineHom (baseChanged F K R.T.toGrp).X.hom :=
    hK.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine (baseChanged F K R.T.toGrp).X.left :=
    isAffine_of_isAffineHom (baseChanged F K R.T.toGrp).X.hom
  obtain ⟨A⟩ := E.stabilizerCharts hi hj R.j R.maximal.2.1 _ R.centralizes
    ((U'.family.data b').point c') n hp ((U.orbit b).inside c) ((U'.orbit b').inside c')
  have hsurj := TorusOrders.surjective R.T K hT
    (hn.of_dvd (Nat.dvd_mul_right _ _))
  have hcop : Nat.Coprime (Module.finrank F K)
      (TranslationLattice.torsionOrder (LinearMap.range (TorusOrders.orders R.T))) := by
    apply Nat.coprime_of_mul_modEq_one 1
    rw [mul_one]
    exact hn.of_dvd (Nat.dvd_mul_left _ _)
  refine ⟨TorusOrders.baseLattice R.T hT A.lower P.compactT P.maximal,
    TorusOrders.extendedLattice R.T K hT A.upper Q.compactT Q.maximal hsurj hord hσ hcop, ?_⟩
  exact fun t => A.compatible (TorusOrders.representative R.T hT t)

end StabilizerTorus
end Langlands.Endoscopy.Weighted.LocalLieFamily
