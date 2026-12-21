import Langlands.Endoscopy.Weighted.ScalarWeights
import Langlands.Endoscopy.Weighted.ScalarOrdinaryClasses
import Langlands.Endoscopy.Weighted.ScalarTorusCoordinates
import Langlands.Endoscopy.Weighted.ScalarTangent

/-! # Matching pinned geometric orbits under scalar extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.StarActionFiniteStage Nonstandard Langlands.Ngo.Nonstandard
open GeometricLie
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section Coordinates

variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (T' : CommGroupScheme (Spec (CommRingCat.of E)))

local notation "b" => algebraBaseMap F E
local notation "s" => algebraBaseMap F K
local notation "q" => algebraBaseMap E L

/-- Coordinates in an identified torus over the upper field. -/
theorem toralCoordinate.scalar (e : (CommGroupScheme.baseChange b).obj T ≅ T')
    (j : K →ₐ[F] L) (r : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (hr : r = Spec.map (CommRingCat.ofHom j.toRingHom)) (h : r ≫ s = q ≫ b)
    (χ : characterLattice ((CommGroupScheme.baseChange s).obj T))
    (t : lieKernel T.toGrp K) :
    toralCoordinate E L T' (scalarTangent (M := T.toGrp) (N := T'.toGrp)
      (CommGroupScheme.groupHom e.hom) j t)
      ((CommGroupScheme.baseChange q).map e.inv ≫ (towerIso b q T).inv ≫
        towerCharacterOf s r T (q ≫ b) h χ) = j (toralCoordinate F K T t χ) := by
  subst r
  let : Algebra K L := j.toRingHom.toAlgebra
  let : IsScalarTower F K L := IsScalarTower.of_algHom j
  refine (toralCoordinate.target E L ((CommGroupScheme.baseChange b).obj T) e.hom
    ((Lie.kernelBaseChangeEquiv F E T.toGrp L).symm (lieKernelMap T.toGrp j t)) _).trans ?_
  rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    (CommGroupScheme.baseChange q).map_id, Category.id_comp]
  exact toralCoordinate.tower F K T E L h χ t

end Coordinates

variable {F E : Type u} [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient E Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {U' : LocalLieFamily C' e}
    {b : RegularParameter π ρ S} {b' : RegularParameter π' ρ S}
    {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure E)}

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

/-- The toral vector over the original pinning torus with geometric coefficients. -/
def LocalLevi.pinnedTangent (C : LocalLevi π ρ S) (z : RegularCartan C.P.toSplitPinning) :
    lieKernel C.P.torus.toGrp Ω :=
  Lie.kernelBaseChangeEquiv F Ω C.P.torus.toGrp Ω z.ξ

theorem LocalLevi.pinnedTangent_weight (z : RegularCartan C.P.toSplitPinning)
    (hz : z.x = C.L.coordinates X) (x : D.X) :
    toralCoordinate F Ω C.P.torus (C.pinnedTangent z) (C.L.weight x) = X x := by
  rw [toralCoordinate, LocalLevi.pinnedTangent, MulEquiv.symm_apply_apply,
    ← C.L.coordinates_apply X x, ← hz]
  exact (z.tangent _).symm

variable [Algebra F E] [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]
    {H : LeviExtension C.i C'.i} (A : TorusAlignment C C' H)
    (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)

/-- The aligned tori identify the two tangent vectors determined by corresponding parameters. -/
theorem TorusAlignment.pinnedTangent (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (z : RegularCartan C.P.toSplitPinning) (z' : RegularCartan C'.P.toSplitPinning)
    (hz : z.x = C.L.coordinates X) (hz' : z'.x = C'.L.coordinates Y) (hY : ∀ x, j (X x) = Y x) :
    scalarTangent (M := C.P.torus.toGrp) (N := C'.P.torus.toGrp)
      (CommGroupScheme.groupHom A.torus.hom) j.toAlgHom (C.pinnedTangent z) =
      C'.pinnedTangent z' := by
  apply toralCoordinate.ext E L C'.P.torus C'.P.isSplitTorus
  intro χ
  obtain ⟨x, rfl⟩ := C'.L.weight.surjective χ
  rw [LocalLevi.pinnedTangent_weight z' hz', A.weight,
    toralCoordinate.scalar _ _ A.torus j.toAlgHom A.sep hj A.tower,
    LocalLevi.pinnedTangent_weight z hz]
  exact hY x

/-- The base vectors of corresponding ordinary parameters become conjugate over
the upper separable closure. -/
theorem TorusAlignment.geometric_match (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)
    (hx : toralOrbit S X = b.val) (hy : toralOrbit S Y = b'.val) (hY : ∀ x, j (X x) = Y x) :
    ∃ a : Points L C'.M, a • (extend L C'.M (U'.y b')).val =
      (extend L C'.M (scalarLie H.levi (U.y b))).val := by
  obtain ⟨z, hz, -, _, -, -, -, -, g, hg, -⟩ := U.represents b X hx
  obtain ⟨z', hz', -, _, -, -, -, -, g', hg', -⟩ := U'.represents b' Y hy
  obtain ⟨a, ha⟩ := scalarTangent.adjoint j.toAlgHom H.levi.hom g
    (extend Ω C.M (U.y b)).val
  rw [scalarTangent.rational, hg] at ha
  change a • (extend L C'.M (scalarLie H.levi (U.y b))).val =
    Additive.ofMul (scalarTangent H.levi.hom j.toAlgHom
      (Lie.targetMap C.P.inclusion Ω (C.pinnedTangent z))) at ha
  rw [scalarTangent.target j.toAlgHom H.levi.hom (CommGroupScheme.groupHom A.torus.hom)
    C.P.inclusion C'.P.inclusion A.inclusion, A.pinnedTangent j hj z z' hz hz' hY] at ha
  refine ⟨a⁻¹ * g', ?_⟩
  rw [mul_smul, inv_smul_eq_iff, ha]
  exact hg'

variable [FiniteDimensional F E] [IsGalois F E]

/-- For aligned families, the classes and their rational representatives match
in degrees congruent to one modulo the ordinary scalar period. -/
theorem TorusAlignment.scalar_classes (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)
    (hM : IsQuasiSplit C.M) (hN : IsQuasiSplit C'.M)
    (hπ : ∀ τ, π.proj (scalarRestriction j τ) = π'.proj τ)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω)) (hX : ToralRegular X)
    (hx : toralOrbit S X = b.val) (hy : toralOrbit S Y = b'.val) (hY : ∀ x, j (X x) = Y x)
    (hn : Module.finrank F E ≡ 1 [MOD U.scalarPeriod b]) :
    ∃ q : LeviClasses (U.y b) ≃ LeviClasses (U'.y b'),
      ∀ c, ∃ n : rationalPoints C'.M,
        endpoint L C'.M (U'.y b') ((U'.orbit b').A.repr (q c)) =
        n • scalarLie H.levi (endpoint Ω C.M (U.y b) ((U.orbit b).A.repr c)) :=
  LocalLieFamily.scalar_classes j H.levi hM hN hπ hW hX hx hy hY hn
    (A.geometric_match j hj U U' hx hy hY)

end Langlands.Endoscopy.Weighted
