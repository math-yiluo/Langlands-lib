import Langlands.Endoscopy.Weighted.FacetLeviMass
import Langlands.Endoscopy.Weighted.FacetLeviFixes
import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.Endoscopy.Weighted.FacetHeightLaw

/-! # Volumes of full fixers over two fields and the Levi masses -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- **The volume of a full fixer is the same over two fields.** Let `C`, `C'` be charts over
local fields `F`, `F'` with the same residue field `k`, normalized by the same words and
realizing the same transport `t`, and let `v₀`, `v` be positions of `t`. For integral models
`M₀`, `M₀'` whose integral points are the full fixers of `v₀`, the mass of the full fixer of `v`
for the Haar measure giving the integral points of `M₀` mass one is the same over the two
fields. This is a chart-level generalization motivated by Waldspurger 2009, §4.1, which gives
the mass of the stabilizer `G_{d,v}` in terms of the reductive quotient over the residue field
for points `v` of `V_d^{(p)}`, whose coordinates have denominators prime to `p`. Here `v` is any
rational point satisfying the root equations of `t.Position`, with no condition on its
denominators, so the statement goes beyond the setting of §4.1. It is the comparison used for
the Levi factor of the constant `c(n')` in formula (14) of the proof of Proposition 6.9. -/
def FixerVolumeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {C : Chart R P} {C' : Chart R P'} {w : Words W} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C'.NormalizedBy w → C.Realizes t → C'.Realizes t →
    t.Position v₀ → t.Position v →
    ∀ (M₀ : IntegralModel ↥𝒪[F] F C.G) (M₀' : IntegralModel ↥𝒪[F'] F' C'.G),
    (∀ g, g ∈ M₀.integralPoints ↔ C.Fixes v₀ g) →
    (∀ g, g ∈ M₀'.integralPoints ↔ C'.Fixes v₀ g) →
    (RationalLie.groupHaar M₀).real {g | C.Fixes v g} =
      (RationalLie.groupHaar M₀').real {g | C'.Fixes v g}

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}

namespace Inherited

/-- `FixerVolumeStatement` gives the equality of the volumes of the compacts of two positions
at the same residual, the first clause of `HeightLawStatement`. -/
theorem At.volume_eq_of_fixerVolume (h : FixerVolumeStatement.{i,x,y,r,u,u'}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (h₀ : t.Position v₀) (hv : t.Position v) (U : Y.At Z) (U' : Y'.At Z) :
    U.volume = U'.volume := by
  have hK : (U.compact.K : Set (rationalPoints Y.C.G)) = {g | Y.C.Fixes v g} :=
    Set.ext U.full
  have hK' : (U'.compact.K : Set (rationalPoints Y'.C.G)) = {g | Y'.C.Fixes v g} :=
    Set.ext U'.full
  unfold At.volume
  rw [hK, hK']
  exact h hp hr Y.words Y'.words Y.realizes Y'.realizes h₀ hv Y.base.model Y'.base.model
    Y.base.points Y'.base.points

namespace Parabolic

/-- At the identity the Levi mass is the mass of the full fixer of `v` in the Levi, when an
element of the Levi fixes `v` exactly when its image does. -/
theorem leviMass_one_eq_of_fixes (J : Y.Parabolic T q) (U : Y.At Z)
    (h : ∀ x, J.L.Fixes v x ↔ Y.C.Fixes v (rationalPoints.map J.l x)) :
    J.leviMass U 1 = (RationalLie.groupHaar J.model).real {x | J.L.Fixes v x} := by
  have hs : {x | (1 : rationalPoints Y.C.G)⁻¹ * rationalPoints.map J.l x * 1 ∈ U.compact.K} =
      {x | J.L.Fixes v x} := by
    ext x
    simp only [Set.mem_ofPred_eq, inv_one, one_mul, mul_one]
    exact (U.full _).trans (h x).symm
  unfold leviMass
  rw [hs]

/-- The integral points of the model of the Levi are the full fixer of `v₀` in the Levi, when
an element of the Levi fixes `v₀` exactly when its image does. -/
theorem mem_model_iff (J : Y.Parabolic T q)
    (h : ∀ x, J.L.Fixes v₀ x ↔ Y.C.Fixes v₀ (rationalPoints.map J.l x))
    (x : rationalPoints J.L.G) : x ∈ J.model.integralPoints ↔ J.L.Fixes v₀ x := by
  rw [J.compact, Subgroup.mem_comap, Y.base.points]
  exact (h x).symm

end Parabolic
end Inherited

/-- `LeviMassStatement` follows from `FixerVolumeStatement` applied to the two Levi charts,
given `LeviFixesStatement` over both fields at `v₀` and `v` and `SubsystemTransportStatement`
over both fields for the transport of the Levi charts. -/
theorem leviMass_of_fixerVolume (hV : FixerVolumeStatement.{i,x,y,r,u,u'})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w})
    (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hT' : SubsystemTransportStatement.{i,x,y,r,u'}) :
    LeviMassStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v N
    hp hr he h₀ hv Y Y' Z U U' J J'
  obtain ⟨s, hs, hL⟩ := hT Y.realizes J.restricts
  obtain ⟨s', hs', hL'⟩ := hT' Y'.realizes J'.restricts
  obtain rfl := hs.unique hs'
  rw [J.leviMass_one_eq_of_fixes U (hF hp hr he h₀ hv J),
    J'.leviMass_one_eq_of_fixes U' (hF' hp hr he h₀ hv J')]
  exact hV hp hr (Y.words.restrict J.restricts) (Y'.words.restrict J'.restricts) hL hL'
    (hs.position h₀) (hs.position hv) J.model J'.model
    (J.mem_model_iff (hF hp hr he h₀ h₀ J)) (J'.mem_model_iff (hF' hp hr he h₀ h₀ J'))

end Langlands.Endoscopy.Weighted.Facet
