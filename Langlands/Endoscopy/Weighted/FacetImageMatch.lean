import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetModelTame
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof

/-! # Matching elements of two full fixers on common leading terms

For coordinates `f` of a chart over `F` and `b` of a chart over `F'`, an
element `h` of the second group matches an element `g` of the first at a
position `v` when, at every depth, lattice vectors with equal leading terms are
carried by `g` and `h` to lattice vectors with equal leading terms. This is the
conclusion of `CommonImageStatement`. The module shows that matching pairs of
full fixer elements form a subgroup, that it suffices to match generators, and
that two reductions onto one residual group give a matching for every element
of the first full fixer. With the reductions of `TameDescentStatement` this
settles `CommonImageStatement` at positions with tame root values; the
remaining positions form `NonTameImageStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}

theorem rationalAdjoint_sub {C : Chart R P} (g : rationalPoints C.G) (X Y : RationalLie.Space C.G) :
    g • (X - Y) = g • X - g • Y :=
  map_sub (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) X Y

namespace Chart.Coordinates

section OneChart

variable {C : Chart R P} (f : C.Coordinates) {v : ToralPoint D ℚ}

/-- An element of the full fixer distinguishes leading terms: lattice vectors
whose images have equal leading terms have equal leading terms. -/
theorem leading_eq_of_smul {g : rationalPoints C.G} (hg : g ∈ C.fixer v) {d : ℚ}
    {X X' Z Z' : f.lattice v d} (hX : X'.val = g • X.val) (hZ : Z'.val = g • Z.val)
    (e : f.leading v d X' = f.leading v d Z') : f.leading v d X = f.leading v d Z := by
  rw [← sub_eq_zero, ← map_sub, f.leading_zero_iff] at e ⊢
  have hs : g • (X - Z).val ∈ f.strict v d := by
    change g • (X.val - Z.val) ∈ f.strict v d
    rw [rationalAdjoint_sub, ← hX, ← hZ]
    exact e
  have := f.smul_mem_strict (inv_mem hg) hs
  rwa [inv_smul_smul] at this

/-- An element of the full fixer carries lattice vectors with equal leading
terms to lattice vectors with equal leading terms. -/
theorem leading_smul_eq {g : rationalPoints C.G} (hg : g ∈ C.fixer v) {d : ℚ}
    {X X' Z Z' : f.lattice v d} (hX : X'.val = g • X.val) (hZ : Z'.val = g • Z.val)
    (e : f.leading v d X = f.leading v d Z) : f.leading v d X' = f.leading v d Z' := by
  rw [← sub_eq_zero, ← map_sub, f.leading_zero_iff] at e ⊢
  have hs := f.smul_mem_strict hg e
  change g • (X.val - Z.val) ∈ f.strict v d at hs
  rw [rationalAdjoint_sub, ← hX, ← hZ] at hs
  exact hs

end OneChart

variable {C : Chart R P} {E : Chart R Q} (f : C.Coordinates) (b : E.Coordinates)
  (v : ToralPoint D ℚ)

/-- The element `h` of the second group has the same effect as the element `g`
of the first group on the common leading terms of all coordinate lattices at
the position `v`. -/
def Matches (g : rationalPoints C.G) (h : rationalPoints E.G) : Prop :=
  ∀ (d : ℚ) (X X' : f.lattice v d) (Y Y' : b.lattice v d), X'.val = g • X.val →
    Y'.val = h • Y.val → f.leading v d X = b.leading v d Y → f.leading v d X' = b.leading v d Y'

variable {f b v}

theorem matches_one : f.Matches b v 1 1 := by
  intro d X X' Y Y' hX hY e
  have h₁ : X' = X := Subtype.ext (hX.trans (one_smul _ _))
  have h₂ : Y' = Y := Subtype.ext (hY.trans (one_smul _ _))
  rw [h₁, h₂]
  exact e

/-- Matching is symmetric in the two charts. -/
theorem Matches.symm {g : rationalPoints C.G} {h : rationalPoints E.G} (m : f.Matches b v g h) :
    b.Matches f v h g :=
  fun d Y Y' X X' hY hX e => (m d X X' Y Y' hX hY e.symm).symm

theorem Matches.mul {g g' : rationalPoints C.G} {h h' : rationalPoints E.G}
    (hg' : g' ∈ C.fixer v) (hh' : h' ∈ E.fixer v) (m : f.Matches b v g h)
    (m' : f.Matches b v g' h') : f.Matches b v (g * g') (h * h') := by
  intro d X X' Y Y' hX hY e
  exact m d ⟨g' • X.val, f.smul_mem_lattice hg' X.property⟩ X'
    ⟨h' • Y.val, b.smul_mem_lattice hh' Y.property⟩ Y' (hX.trans (mul_smul _ _ _))
    (hY.trans (mul_smul _ _ _)) (m' d X _ Y _ rfl rfl e)

/-- An element acting trivially on the leading terms of the first chart is
matched by the identity. -/
theorem matches_one_of_trivial {g : rationalPoints C.G}
    (hg : ∀ (d : ℚ) (X X' : f.lattice v d), X'.val = g • X.val →
      f.leading v d X' = f.leading v d X) : f.Matches b v g 1 := by
  intro d X X' Y Y' hX hY e
  have h₂ : Y' = Y := Subtype.ext (hY.trans (one_smul _ _))
  rw [h₂, hg d X X' hX]
  exact e

variable {t : Transport R k}

/-- In the presence of the descent range of `fixedGrade`, matching is
inherited by inverses: the leading terms common to both charts form a finite
set, and the matching pair induces the same injective self-map on it. -/
theorem Matches.inv (htC : C.Realizes t) (hv : t.Position v) {g : rationalPoints C.G}
    {h : rationalPoints E.G} (hg : g ∈ C.fixer v) (hh : h ∈ E.fixer v)
    (m : f.Matches b v g h) : f.Matches b v g⁻¹ h⁻¹ := by
  classical
  intro d X X' Y Y' hX hY e
  -- the common leading terms at depth `d`
  let S : Set (Residues R k) := Set.range (f.leading v d) ∩ Set.range (b.leading v d)
  have hST : S ⊆ (t.grade v d : Set (Residues R k)) := fun z hz =>
    fixedGrade htC f v d hv (AddMonoidHom.mem_range.mpr hz.1)
  have : Finite (t.grade v d) := finiteGrade t v d
  have hSf : S.Finite := (Set.toFinite _).subset hST
  have : Finite S := hSf.to_subtype
  -- representatives of the common leading terms
  have rf : ∀ z : S, ∃ U : f.lattice v d, f.leading v d U = z.val := fun z => z.property.1
  have rb : ∀ z : S, ∃ U : b.lattice v d, b.leading v d U = z.val := fun z => z.property.2
  choose Xs hXs using rf
  choose Ys hYs using rb
  let gX : S → f.lattice v d := fun z => ⟨g • (Xs z).val, f.smul_mem_lattice hg (Xs z).property⟩
  let hY' : S → b.lattice v d := fun z => ⟨h • (Ys z).val, b.smul_mem_lattice hh (Ys z).property⟩
  have hφ : ∀ z : S, f.leading v d (gX z) ∈ S := by
    intro z
    refine ⟨⟨_, rfl⟩, ⟨hY' z, ?_⟩⟩
    exact (m d (Xs z) (gX z) (Ys z) (hY' z) rfl rfl ((hXs z).trans (hYs z).symm)).symm
  let φ : S → S := fun z => ⟨f.leading v d (gX z), hφ z⟩
  have hinj : Function.Injective φ := by
    intro z₁ z₂ h₁₂
    have e₁₂ : f.leading v d (gX z₁) = f.leading v d (gX z₂) := congrArg Subtype.val h₁₂
    apply Subtype.ext
    rw [← hXs z₁, ← hXs z₂]
    exact f.leading_eq_of_smul hg rfl rfl e₁₂
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hinj
  have hz : f.leading v d X ∈ S := ⟨⟨X, rfl⟩, ⟨Y, e.symm⟩⟩
  obtain ⟨z₀, hz₀⟩ := hsurj ⟨_, hz⟩
  have e₀ : f.leading v d (gX z₀) = f.leading v d X := congrArg Subtype.val hz₀
  have hXX : (X'.val : RationalLie.Space C.G) = g⁻¹ • X.val := hX
  have hgX' : X.val = g • X'.val := by rw [hXX, smul_inv_smul]
  have hhY' : Y.val = h • Y'.val := by rw [hY, smul_inv_smul]
  -- the leading term of `X'`
  have e₁ : f.leading v d X' = z₀.val := by
    rw [← hXs z₀]
    exact f.leading_eq_of_smul hg hgX' rfl e₀.symm
  -- the leading term of `Y'`
  have e₂ : b.leading v d (hY' z₀) = b.leading v d Y := by
    rw [← e, ← e₀]
    exact (m d (Xs z₀) (gX z₀) (Ys z₀) (hY' z₀) rfl rfl ((hXs z₀).trans (hYs z₀).symm)).symm
  have e₃ : b.leading v d Y' = z₀.val := by
    rw [← hYs z₀]
    exact b.leading_eq_of_smul hh hhY' rfl e₂.symm
  rw [e₁, e₃]

/-- The elements of the first full fixer that are matched by an element of the
second full fixer form a subgroup. -/
def matchedFixer (htC : C.Realizes t) (hv : t.Position v) (f : C.Coordinates)
    (b : E.Coordinates) : Subgroup (rationalPoints C.G) where
  carrier := {g | g ∈ C.fixer v ∧ ∃ h, h ∈ E.fixer v ∧ f.Matches b v g h}
  one_mem' := ⟨one_mem _, 1, one_mem _, matches_one⟩
  mul_mem' := by
    rintro g g' ⟨hg, h, hh, m⟩ ⟨hg', h', hh', m'⟩
    exact ⟨mul_mem hg hg', h * h', mul_mem hh hh', m.mul hg' hh' m'⟩
  inv_mem' := by
    rintro g ⟨hg, h, hh, m⟩
    exact ⟨inv_mem hg, h⁻¹, inv_mem hh, m.inv htC hv hg hh⟩

/-- To match every element of the first full fixer it suffices to match the
elements of a generating set. -/
theorem exists_matches_of_closure (htC : C.Realizes t) (hv : t.Position v)
    {S : Set (rationalPoints C.G)} (hS : C.fixer v ≤ Subgroup.closure S)
    (hm : ∀ g ∈ S, g ∈ C.fixer v ∧ ∃ h, h ∈ E.fixer v ∧ f.Matches b v g h)
    {g : rationalPoints C.G} (hg : g ∈ C.fixer v) :
    ∃ h, E.Fixes v h ∧ f.Matches b v g h := by
  have hle : Subgroup.closure S ≤ matchedFixer htC hv f b :=
    (Subgroup.closure_le _).mpr fun g' hg' => hm g' hg'
  obtain ⟨-, h, hh, m⟩ := hle (hS hg)
  exact ⟨h, hh, m⟩

/-- Elements of two full fixers with the same image under reductions onto one
residual group match. -/
theorem Reduction.matches (htC : C.Realizes t) (htE : E.Realizes t) (hv : t.Position v) {M : Residual t v} (U : f.Reduction M)
    (V : b.Reduction M) {g : C.fixer v} {h : E.fixer v} (e : U.red g = V.red h) :
    f.Matches b v g.val h.val := by
  intro d X X' Y Y' hX hY hXY
  have mX : ∀ Z : f.lattice v d, f.leading v d Z ∈ t.grade v d := fun Z =>
    fixedGrade htC f v d hv ⟨Z, rfl⟩
  have mY : ∀ Z : b.lattice v d, b.leading v d Z ∈ t.grade v d := fun Z =>
    fixedGrade htE b v d hv ⟨Z, rfl⟩
  have e₁ := U.equivariant d g X X' hX (mX X) (mX X')
  have e₂ := V.equivariant d h Y Y' hY (mY Y) (mY Y')
  have e₃ : (⟨f.leading v d X, mX X⟩ : t.grade v d) = ⟨b.leading v d Y, mY Y⟩ :=
    Subtype.ext hXY
  have := congrArg Subtype.val (e₁.trans ((congrArg₂ (· • ·) e e₃).trans e₂.symm))
  exact this

/-- Two reductions of the full fixers onto one residual group match every
element of the first full fixer. -/
theorem exists_matches_of_reductions (htC : C.Realizes t) (htE : E.Realizes t)
    (hv : t.Position v) {M : Residual t v} (U : f.Reduction M) (V : b.Reduction M)
    {g : rationalPoints C.G} (hg : C.Fixes v g) : ∃ h, E.Fixes v h ∧ f.Matches b v g h := by
  obtain ⟨h, e⟩ := V.onto (U.red ⟨g, hg⟩)
  have m : f.Matches b v (⟨g, hg⟩ : C.fixer v).val h.val :=
    Reduction.matches htC htE hv U V e.symm
  exact ⟨h.val, h.property, m⟩

end Chart.Coordinates

/-- `CommonImageStatement` at a single position, for given coordinates, in
terms of matching. -/
theorem commonImage_iff_matches : CommonImageStatement.{i,x,y,r,u,u'} ↔
    ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    ∀ (f : C.Coordinates) (b : E.Coordinates) (g : rationalPoints C.G), C.Fixes v g →
      ∃ h : rationalPoints E.G, E.Fixes v h ∧ f.Matches b v g h :=
  Iff.rfl

/-- `CommonImageStatement` at the positions where the value of some root has a
denominator divisible by the residue characteristic. -/
def NonTameImageStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    (∃ a : R, ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (b : E.Coordinates) (g : rationalPoints C.G), C.Fixes v g →
      ∃ h : rationalPoints E.G, E.Fixes v h ∧
        ∀ (d : ℚ) (X X' : f.lattice v d) (Y Y' : b.lattice v d), X'.val = g • X.val →
          Y'.val = h • Y.val → f.leading v d X = b.leading v d Y →
          f.leading v d X' = b.leading v d Y'

/-- At positions with tame root values, the reductions of the two full fixers
onto one residual group supplied by `TameDescentStatement` match every element
of the first full fixer. -/
theorem commonImage_of_tame (K : TameCompatibility.{i,x,y,r,u})
    (K' : TameCompatibility.{i,x,y,r,u'}) (hD : TameDescentStatement K K')
    {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ} (hp : WaldspurgerGood N (ringChar k)) (hn : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hE : E.NormalizedBy w) (htC : C.Realizes t) (htE : E.Realizes t)
    (hv : t.Position v) (ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    (f : C.Coordinates) (b : E.Coordinates) {g : rationalPoints C.G} (hg : C.Fixes v g) :
    ∃ h : rationalPoints E.G, E.Fixes v h ∧ f.Matches b v g h := by
  obtain ⟨M, -, U, V, -⟩ := hD hp hn hC hE htC htE hv ht f b
  exact Chart.Coordinates.exists_matches_of_reductions htC htE hv U V hg

/-- `CommonImageStatement` follows from the tame descent, used at positions with
tame root values, and from its non-tame case. -/
theorem commonImage_of_pieces (K : TameCompatibility.{i,x,y,r,u})
    (K' : TameCompatibility.{i,x,y,r,u'}) (hD : TameDescentStatement K K')
    (hX : NonTameImageStatement.{i,x,y,r,u,u'}) : CommonImageStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hn hC hE htC htE hv f b g hg
  by_cases ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den
  · exact commonImage_of_tame K K' hD hp hn hC hE htC htE hv ht f b hg
  · push Not at ht
    exact hX hp hn hC hE htC htE hv ht f b g hg

end Langlands.Endoscopy.Weighted.Facet
