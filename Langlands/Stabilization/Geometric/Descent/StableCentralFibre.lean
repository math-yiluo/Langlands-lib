import Langlands.Stabilization.Geometric.Descent.StablePeriodSum
import Langlands.Stabilization.Geometric.Descent.TamagawaIso

/-! # Stable descent at a bounded rational central section -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open TwistedElliptic (geometricPoint)

section Field

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Geometric conjugacy with a central rational point forces equality of sections. -/
theorem CentralSection.eq_of_geometric (hG : IsConnectedReductive G) {x y : rationalPoints G}
    (hx : CentralSection x) (he : IsConj (geometricPoint x) (geometricPoint y)) : x = y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp he
  have hc := (mem_geometricCentralizer_iff x g).mp (hx.represents.2.le _
    (SubgroupFunctor.mem_range.mpr ⟨g, Category.comp_id _⟩))
  rw [hc, mul_inv_cancel_right] at hg
  exact geometricPoint_injective hG hg

end Field

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A}

namespace StableBase

/-- A bounded central rational representative in the projected stable fibre. -/
structure CentralOrigin (B : StableBase A e) where
  x : (Q.component (q.index B.i)).points
  central : CentralSection x
  bounded : BoundedOutside S x
  localizes : StableLiftAt Q S (q.index B.i) B.x x

namespace CentralOrigin

variable (Z : CentralOrigin B)

def fibre : B.Fibre := ⟨_, Z.x, Z.localizes, rfl⟩

theorem eq_section {y : (Q.component (q.index B.i)).points}
    (hy : StableLiftAt Q S (q.index B.i) B.x y) : Z.x = y := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  exact Z.central.eq_of_geometric (Q.component (q.index B.i)).reductive
    (Z.localizes.geometric ⟨_, T.arch v⟩ hy)

include Z in
theorem unique : Subsingleton B.Fibre := by
  suffices h : ∀ d : B.Fibre, d = Z.fibre from ⟨fun d a => (h d).trans (h a).symm⟩
  rintro ⟨_, y, hy, rfl⟩
  apply Subtype.ext
  exact congrArg (fun s => {t | StableConjugate (Q.component (q.index B.i)).reductive s t})
    (Z.eq_section hy).symm

variable (Y : StableSum W C B) (R : QuotientChoices Q)

theorem image (d : B.Fibre) : (Y.rep d).image = Z.x :=
  (Z.eq_section (Y.rep d).matchesAt).symm

include Z in
theorem indicator (d : B.Fibre) : (Y.rep d).indicator = 1 := by
  rw [Representative.indicator, Z.image Y d]
  exact ite_eq_left ⟨Z.central.isElliptic _, Z.bounded⟩

include Z in
theorem ratio (d : B.Fibre) : R.ratio (Y.rep d).sectionAt = 1 := by
  change R.ratio ⟨q.index B.i, (Y.rep d).image⟩ = 1
  rw [Z.image Y d]
  exact R.ratio_central _ _ Z.localizes.1 Z.central

include Z in
theorem connected (d : B.Fibre) : ConnectedSpace
    (fullCentralizer (Q.component (q.index B.i)).reductive (Y.rep d).image).group.X.left := by
  rw [Z.image Y d]
  exact Z.central.connected _

include Z in
theorem subsingleton_indices (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) :
    Subsingleton ↥(Y.term d hd).indices := by
  have := Z.connected Y d
  have : Subsingleton (StableComponents (Q.component (q.index B.i)).reductive (Y.rep d).image) :=
    (Components.model _).subsingleton_of_connected
  constructor
  intro a b
  apply Subtype.ext
  obtain ⟨u, hu⟩ := (Set.Finite.mem_toFinset _).mp a.property
  obtain ⟨v, hv⟩ := (Set.Finite.mem_toFinset _).mp b.property
  rw [← hu, ← hv, Subsingleton.elim u v]

include Z in
theorem quotientFormula_iff (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) :
    Y.QuotientFormula R ↔ C.bEll ⟨B.i, B.ambient⟩ e =
      (Y.term d hd).slice.C.bEll ⟨_, (Y.term d hd).slice.descendant⟩ (Y.term d hd).a.val := by
  have := Z.unique
  unfold StableSum.QuotientFormula
  rw [and_iff_right (Set.toFinite _), finsum_eq_single _ d (fun i hi =>
    (hi (Subsingleton.elim i d)).elim), StableSum.quotientSummand, dite_eq_left hd,
    Z.ratio Y R d, Z.indicator Y d, one_mul, one_mul]
  exact Iff.of_eq (congrArg (C.bEll ⟨B.i, B.ambient⟩ e = ·)
    ((Y.term d hd).slice.compatible.normalizedOrbit_of_connected
      (Y.term d hd).slice.surjective _ _ _ _ _ (Z.connected Y d) (Y.term d hd).a))

variable (O : Y.PlainOrbits)

include Z in
/-- The original-coefficient sum has just one term if a contributing
trivial-datum label is given. No comparison on that label is required. -/
theorem plain_eq (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0)
    (a : ↥(O.orbit d hd).labels) :
    ∑ᶠ t, O.summand R t = (O.orbit d hd).coefficient a := by
  have := Z.unique
  have hc := Z.connected Y d
  have : Subsingleton (StableComponents (Q.component (q.index B.i)).reductive (Y.rep d).image) :=
    (Components.model _).subsingleton_of_connected
  have := Z.subsingleton_indices Y d hd
  have : Subsingleton ↥(O.orbit d hd).labels := (O.orbit d hd).matchLabel.injective.subsingleton
  rw [finsum_eq_single _ d (fun i hi => (hi (Subsingleton.elim i d)).elim),
    StableSum.PlainOrbits.summand, dite_eq_left hd, Z.ratio Y R d,
    ← finsum_eq_sum_of_fintype, finsum_eq_single _ a (fun i hi => (hi (Subsingleton.elim i a)).elim)]
  simp [Z.indicator Y d]

end CentralOrigin
end StableBase
end Langlands.Stabilization.Geometric.Descent
