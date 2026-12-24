import Langlands.Stabilization.Geometric.Descent.UnipotentCoverage
import Langlands.Stabilization.Geometric.Descent.PolynomialPowers
import Langlands.GroupScheme.IdentityComponentPowers
import Langlands.GroupScheme.Rational.SplitTorus

/-! # The rational unipotent factor on the global descendant -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.JordanComponents Polynomial
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points}

namespace GlobalDescendant

variable (E : GlobalDescendant q s H l)

theorem inclusion_closed : IsClosedSubgroup E.inclusion :=
  IsClosedSubgroup.iso_comp E.iso (descendantι_closed _ _ _)

theorem map_injective : Function.Injective (rationalPoints.map E.inclusion) := by
  let := E.inclusion_closed.mono_overHom
  exact fun _ _ h => (cancel_mono E.inclusion.hom.hom).mp h

private theorem power_mem {x : (G.component i).points} (h : Commute s x) :
    ∃ e : ℕ, 0 < e ∧ x ^ e ∈ (rationalPoints.map E.inclusion).range := by
  let hQ := (Q.component (q.index i)).reductive
  let a := rationalPoints.map (q.map i) s
  let C := fullCentralizer hQ a
  have hm : rationalPoints.map (q.map i) x ∈ (rationalPoints.map C.hom).range := by
    change _ ∈ (SubgroupFunctor.range C.hom).carrier (𝟙_ _)
    have ht : toUnit (𝟙_ (Over (Spec (CommRingCat.of F)))) = 𝟙 _ := toUnit_unique _ _
    rw [C.represents.2, mem_pointCentralizer, ht, Category.id_comp]
    exact (h.map (rationalPoints.map (q.map i))).symm
  obtain ⟨b, hb⟩ := hm
  let e := positivePowerExponent C.group b
  have hb' : rationalPoints.map C.hom (b ^ e) = rationalPoints.map (q.map i) (x ^ e) := by
    rw [map_pow, hb, map_pow]
  have hne : b ^ e ∈ rationalIdentitySubgroup C.group := by
    rw [mem_rationalIdentitySubgroup]
    exact ⟨positivePowerPoint C.group b, positivePowerPoint_inclusion C.group b⟩
  obtain ⟨d, hd⟩ := (mem_descendant_iff_neutral hQ a (q.map i) _ _ hb').mpr hne
  refine ⟨e, positivePowerExponent_pos C.group b, rationalPoints.map E.iso.inv d, ?_⟩
  simpa only [hQ, a, inclusion, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    Iso.inv_hom_id_assoc] using hd

theorem exists_factor (p : RationalPair G i s) :
    ∃ y : (H.component l).points, (H.component l).Unipotent y ∧
      p.element = s * rationalPoints.map E.inclusion y := by
  obtain ⟨x, hx, h, hp⟩ := p.jordan.2
  obtain ⟨e, he, w, hw⟩ := E.power_mem h
  obtain ⟨y, _, hy⟩ := PolynomialPowers.interpolate E.inclusion E.inclusion_closed hx e he hw
  refine ⟨specialize (aeval ((e : F)⁻¹)) y, ?_, by rw [hy, hp]⟩
  exact (PolynomialPowers.of_map E.inclusion E.inclusion_closed (hy.symm ▸ hx)).unipotent

/-- The unipotent point of the chosen global descendant in a rational Jordan product. -/
def factor (p : RationalPair G i s) : (H.component l).points := (E.exists_factor p).choose

theorem unipotent_factor (p : RationalPair G i s) : (H.component l).Unipotent (E.factor p) :=
  (E.exists_factor p).choose_spec.1

theorem factor_eq_iff (p : RationalPair G i s) (y : (H.component l).points) :
    E.factor p = y ↔ p.element = s * rationalPoints.map E.inclusion y := by
  rw [(E.exists_factor p).choose_spec.2, mul_right_inj, E.map_injective.eq_iff]
  rfl

end GlobalDescendant

theorem InvariantTerm.Rows.complete_of_unipotent {S : Finset (Place F)}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {K : ∀ j, Levels (G.component j).G} {X : InvariantTerm.{u,v,w,r} A e}
    (W : X.Rows K) (hc : RationalComponentRatioStatement.{u}) (h : W.CoversUnipotent) :
    W.Complete := W.complete_of_factorization hc h X.E.exists_factor

end Langlands.Stabilization.Geometric.Descent
