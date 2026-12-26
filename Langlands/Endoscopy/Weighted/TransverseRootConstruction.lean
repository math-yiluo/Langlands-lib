import Langlands.Endoscopy.Weighted.BinaryChartRadicals
import Langlands.Endoscopy.Weighted.BinaryCorootDiagonal
import Langlands.Endoscopy.Weighted.PinnedRoots

/-! # The transverse root homomorphism from integral diagonalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open RationalLie GeometricLie InvariantFrame LeviLatticeActual GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {C : LocalLevi π ρ S}
    {i : D.I}
local notation "K" => SeparableClosure F
local notation "ordK" => LocalField.algebraicExtensionAddValuation F K

namespace LocalLevi
attribute [local instance] Facet.affineBaseChange

/-- Realize the given toral tangent by a geometric Levi point whose image
preserves the ambient geometric Lie lattice. -/
def IntegralToralConjugate (C : LocalLevi π ρ S) (Z : ToralPoint D K) (z : Space C.G) : Prop :=
  ∃ (ξ : lieKernel C.Q.toSplitPinning.torus.toGrp K) (m : Points K C.M),
    IsToralTangent ξ (C.A.coordinates Z) ∧ (m ≫ C.i.hom.hom) ∈ latticeFixer C.B ∧
    movedLie (m ≫ C.i.hom.hom) (toralVector C.Q.toSplitPinning ξ) = (extend K C.G z).val

theorem two_ne_zero_of_root (C : LocalLevi π ρ S) (i : D.I) : (2 : K) ≠ 0 :=
  PinnedOrbit.two_ne_zero (p := C.Q.toSplitPinning) C.weylG
    (C.A.index.symm ⟨i, Set.mem_univ _⟩)

variable {Z : ToralPoint D (SeparableClosure F)} {d : F}
    {a b : Fin (C.parabolics.n + 1)} {z : Space C.G}

theorem IntegralToralConjugate.geometricRoot (h : C.IntegralToralConjugate Z z)
    (hc : C.Integral) (ht : ToralPoint.Transverse F Z S i)
    (hs : ∀ j ∈ S, ordK (Z (D.datum.root j)) = 0)
    (hd : algebraMap F K d = Z (D.datum.root i))
    (ha : 0 < (C.direction (C.chartVector a)).z (D.datum.root i))
    (hb : (C.direction (C.chartVector b)).z (D.datum.root i) < 0) :
    Nonempty (C.GeometricRoot a b i z) := by
  obtain ⟨ξ, m, hξ, hm, hz⟩ := h
  obtain ⟨j, hj⟩ := C.A.index.surjective ⟨i, Set.mem_univ _⟩
  have hji : (C.A.index j).val = i := congrArg Subtype.val hj
  subst i
  let A := Facet.TestPinning.original C hc
  let g : Points K C.G := m ≫ C.i.hom.hom
  have h₂ := C.two_ne_zero_of_root (C.A.index j).val
  obtain ⟨N⟩ := A.exists_rootLift hc h₂ j
  have hi := A.movedHom_integral N g hc h₂ hm
  have he := A.movedHom_actions N g hξ hz hd
  refine ⟨{
    map := A.movedHom N g
    x := movedLie g (N.upperVector A.m)
    y := movedLie g (N.lowerVector A.m)
    linked := A.movedHom_linked N g hm ht hs h₂ hξ hz hd
    d := d
    order := by rw [hd, ht.simple]
    upper := fun t => ⟨binary_chart_upper a N A.m m ha t, (he t).1⟩
    lower := fun t => ⟨binary_chart_lower b N A.m m hb t, (he t).2⟩
    upperIntegral := hi.1
    lowerIntegral := hi.2
    diag := binary_diagonal N A.m m }⟩

theorem exists_signed_charts (C : LocalLevi π ρ S) (hi : i ∉ S) :
    ∃ a b, 0 < (C.direction (C.chartVector a)).z (D.datum.root i) ∧
      (C.direction (C.chartVector b)).z (D.datum.root i) < 0 := by
  have hne (a) : (C.direction (C.chartVector a)).z (D.datum.root i) ≠ 0 := by
    intro h
    apply hi
    rw [← C.chart_zeros a]
    exact h
  let δ := C.direction (C.chartVector 0)
  obtain ⟨τ, hτ⟩ := C.direction_bijective.surjective
    ⟨-δ.z, fun g x => by rw [LinearMap.neg_apply, LinearMap.neg_apply, δ.fixed]⟩
  have hz : (C.direction τ).zeros = S := by
    rw [hτ, ← C.chart_zeros 0]
    ext j
    exact neg_eq_zero
  obtain ⟨c, hc⟩ := C.exists_chart τ hz
  rw [C.chart_range] at hc
  have h₁ := (C.parabolic_le_iff _ _).mp hc.le i
  have h₂ := (C.parabolic_le_iff _ _).mp hc.ge i
  rw [hτ] at h₁ h₂
  change 0 ≤ (C.direction (C.chartVector c)).z (D.datum.root i) →
    0 ≤ -(C.direction (C.chartVector 0)).z (D.datum.root i) at h₁
  change 0 ≤ -(C.direction (C.chartVector 0)).z (D.datum.root i) →
    0 ≤ (C.direction (C.chartVector c)).z (D.datum.root i) at h₂
  rcases lt_or_gt_of_ne (hne 0) with hn | hp
  · exact ⟨c, 0, lt_of_le_of_ne (h₂ (neg_nonneg.mpr hn.le)) (hne c).symm, hn⟩
  · exact ⟨0, c, hp, lt_of_not_ge (fun h => hp.not_ge (neg_nonneg.mp (h₁ h)))⟩

end LocalLevi

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

/-- Every integral Levi translate in the family admits geometric integral
conjugation from the same toral parameter. -/
def IntegralToralConjugates (b : RegularParameter π ρ S) (Z : ToralPoint D K) : Prop :=
  ∀ (c : LeviClasses (U.y b)) (m : rationalPoints C.M),
    let z := (rationalAdjoint C.G).smul (rationalPoints.map C.i m)⁻¹ ((U.family.data b).point c)
    z ∈ lattice C.B → C.IntegralToralConjugate Z z

theorem value_of_integralToralConjugates (he : InvariantFrame ρ e) (hc : C.Integral)
    (hr : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    {b : RegularParameter π ρ S} {Z : ToralPoint D K} (hz : toralOrbit S Z = b.val)
    (ht : ToralPoint.Transverse F Z S i) (hs : ∀ j ∈ S, ordK (Z (D.datum.root j)) = 0)
    {d : F} (hd : algebraMap F K d = Z (D.datum.root i)) (h : U.IntegralToralConjugates b Z)
    (χ : LeviClasses (U.y b) → ℂ) :
    U.family.value b χ = ((‖(fixedFlat e ρ S).starProjection (vector e (D.datum.coroot i))‖ *
      (1 - (LocalField.residueCardinality F : ℝ)⁻¹) : ℝ) : ℂ) * (U.localBlock b χ).mass := by
  obtain ⟨a, a', ha, ha'⟩ := C.exists_signed_charts ht.outside
  have hne : a ≠ a' := by rintro rfl; exact ha.not_ge ha'.le
  have hp : S ≠ Set.univ := fun hS => ht.outside (hS.symm ▸ Set.mem_univ _)
  refine U.value_of_representatives he hc hp hr b hne
    (U.chart_ratio_of_transverse hc b hz ht a) ?_ χ
  intro c m z hy
  obtain ⟨R⟩ := (h c m hy).geometricRoot hc ht hs hd ha ha'
  obtain ⟨P, hP⟩ := R.exists_rootHom (C.two_ne_zero_of_root i)
    (U.stabilizerInLevi hc a b c m) (U.stabilizerInLevi hc a' b c m)
  exact P.representatives U he hr hne ht.outside hy hP

end LocalLieFamily
end Langlands.Endoscopy.Weighted
