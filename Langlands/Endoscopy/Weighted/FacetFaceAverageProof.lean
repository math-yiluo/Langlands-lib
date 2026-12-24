import Langlands.Endoscopy.Weighted.FacetGradeRestriction
import Langlands.Endoscopy.Weighted.FacetFaceAverage
import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.FacetInheritedTop
import Langlands.Endoscopy.Weighted.FacetFaceLevi
import Langlands.Endoscopy.Weighted.FacetFaceTop
import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.FacetFaceCellsOuter
import Langlands.Endoscopy.Weighted.FacetFaceCellsOuterProof

/-!
# Reduction of the paired descent of a face weight

Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §5.3, Lemme 5.1 (pp. 1786–1791).

`faceAverage_of_cells` derives `FaceAverageStatement` from `HeightLawStatement`,
`FaceSplittingStatement`, `FaceLeviStatement` (over both fields) and
`FaceCellsOuterStatement`, by well-founded induction on the Levi roots.
`faceAverage_of_inputs` composes it with `faceCells_of` (module
`FacetFaceCellsOuterProof`), so that `FaceAverageStatement` follows from the
input statements of both reductions.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace Inherited.Parabolic

/-- The mean tests of the two fields agree, by the comparison of outer
height masses in `HeightLawStatement`. -/
theorem meanTest_eq_of_heightLaw (hL : HeightLawStatement.{i,x,y,r,u,u',w})
    {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {s : Transport T k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (h₀e : t₀.Invariant e) (h₀v₀ : t₀.Position v₀) (h₀v : t₀.Position v)
    (h₀d : Finite (t₀.grade v d))
    (he : t.Invariant e) (hv₀ : t.Position v₀) (hv : t.Position v) (hd : Finite (t.grade v d))
    {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
    {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
    (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀')
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) :
    J.meanTest U i ψ = J'.meanTest U' i' ψ := by
  have hm := ((hL hN hX he hv₀ hv hd U U').2 J J').2.1 i i' h₀e h₀v₀ h₀v h₀d
  funext a
  exact J.mean_eq U i d J' U' i' hm _

end Inherited.Parabolic

section Lift

variable {D : BasedDatum.{i,x,y}} {k : Type r} [Field k]

/-- A correction for the transport of a Levi is a correction for the ambient
transport, with the same roots, transport, position, depth, test and
coefficient. -/
def Correction.lift {R S T : Set D.I} {t : Transport R k} {s : Transport T k} {h : T ⊆ R}
    (hs : t.Restricts s h) (c : Correction s S) : Correction t S :=
  ⟨c.roots, c.contains, Set.ssubset_of_ssubset_of_subset c.proper h, c.transport,
    hs.trans c.restriction, c.position, c.fixed, c.depth, c.finite, c.test, c.coefficient⟩

theorem Correction.lift_neg {R S T : Set D.I} {t : Transport R k} {s : Transport T k}
    {h : T ⊆ R} (hs : t.Restricts s h) (c : Correction s S) :
    (c.neg).lift hs = (c.lift hs).neg :=
  rfl

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Coordinate restriction composes along two inclusions. -/
theorem Chart.Coordinates.Restricts.trans {R T U : Set D.I} {C : Chart R P} {L : Chart T P}
    {E : Chart U P} {f : C.Coordinates} {b : L.Coordinates} {c : E.Coordinates}
    {h : T ⊆ R} {l : U ⊆ T} {j : L.G ⟶ C.G} {i : E.G ⟶ L.G}
    (hf : f.Restricts b h j) (hb : b.Restricts c l i) : f.Restricts c (l.trans h) (i ≫ j) where
  coords X := by
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, hf.coords, hb.coords, insertRoots_trans]
  lattice v d X := by
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, hf.lattice, hb.lattice]
  strict v d X := by
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, hf.strict, hb.strict]
  leading v d X := by
    have hx : (⟨Lie.targetMapLinear (i ≫ j) F X.val,
        (by rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, hf.lattice, hb.lattice]
            exact X.property)⟩ : f.lattice v d) =
        ⟨Lie.targetMapLinear j F (Lie.targetMapLinear i F X.val),
          (hf.lattice v d _).mpr ((hb.lattice v d _).mpr X.property)⟩ :=
      Subtype.ext (LinearMap.congr_fun (Lie.targetMapLinear_comp i j F) X.val)
    rw [hx, hf.leading v d ⟨Lie.targetMapLinear i F X.val, (hb.lattice v d _).mpr X.property⟩,
      hb.leading v d X, insertRoots_trans]

end Lift

namespace Inherited.Parabolic.Slice

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {s : Transport T k}
  {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {J : Y.Parabolic T q}

/-- Every rational Levi of a rational parabolic of the Levi `L` of `J` is a
rational Levi of a rational parabolic of the ambient group, compatibly with
the inclusion of `L` (part 3 of `FaceLeviStatement`). -/
def LeviLifts (J : Y.Parabolic T q) : Prop :=
  ∀ {H L₁ : GroupScheme (Spec (CommRingCat.of F))} (q₁ : H ⟶ J.L.G) (i₁ : L₁ ⟶ H),
    IsParabolicSubgroup q₁ → IsRationalLeviSubgroup i₁ →
    ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ Y.C.G) (i : L₁ ⟶ Q),
      IsParabolicSubgroup q ∧ IsRationalLeviSubgroup i ∧ i ≫ q = i₁ ≫ q₁ ≫ J.l

variable (L : J.Slice s v d)

/-- A lower datum of the ambient datum of a slice is a lower datum of the
original group for the lifted correction: compose the inclusion with that of
the Levi of `J`. -/
def liftLower (hl : LeviLifts J) {c : Correction s S} (E : L.inherited.Lower c) :
    Y.Lower (c.lift L.restriction) where
  L := E.L
  b := E.b
  j := E.j
  l := E.l ≫ J.l
  inclusion := by
    rw [← Category.assoc, E.inclusion]
    exact J.inclusion
  levi := by
    obtain ⟨Q₁, q₁, i₁, hq, hi, he⟩ := E.levi
    obtain ⟨Q, q, i, hq', hi', he'⟩ := hl q₁ i₁ hq hi
    exact ⟨Q, q, i, hq', hi', by rw [he', ← Category.assoc, he]⟩
  realizes := E.realizes
  restricts := J.restricts.trans E.restricts
  retains := E.retains
  coords := L.coords.trans E.coords
  range_eq := E.range_eq
  base := E.base
  compact := by
    rw [E.compact]
    change (J.model.integralPoints).comap _ = _
    rw [J.compact, Subgroup.comap_comap]
    congr 1
  parabolics := E.parabolics

/-- The lifted lower datum has the same value: both integrals are taken in
the same relative flat, since the three transports have the same weights. -/
theorem liftLower_value (hl : LeviLifts J) {c : Correction s S} (E : L.inherited.Lower c)
    (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints E.L.G) (Lie.targetMapLinear E.j F z) ≤
      (rationalPoints.map E.j).range)
    (m : OrbitMeasure E.base.model (Lie.targetMapLinear E.j F z)) :
    (L.liftLower hl E).value z hz m = E.value z hz m := by
  change Y.M.integral t e Y.height c.roots E.parabolics z hz m (E.b.inflate E.range_eq c.test) =
    Y.M.integral s e L.inherited.height c.roots E.parabolics z hz m (E.b.inflate E.range_eq c.test)
  exact ((L.restriction.trans c.restriction).integral_eq Y.height E.parabolics z hz m _).trans
    (c.restriction.integral_eq (M := Y.M) L.inherited.height E.parabolics z hz m _).symm

end Inherited.Parabolic.Slice

section Scale

variable {D : BasedDatum.{i,x,y}} {k : Type r} [Field k]

/-- The same correction with its coefficient multiplied by `κ`. -/
def Correction.smul {R S : Set D.I} {t : Transport R k} (κ : ℂ) (c : Correction t S) :
    Correction t S :=
  { c with coefficient := κ * c.coefficient }

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Regularity on a set of roots gives regularity on any subset. -/
theorem Chart.RegularIn.mono {S R T : Set D.I} {M : Chart S P} {z : RationalLie.Space M.G}
    (h : M.RegularIn R z) (hT : T ⊆ R) : M.RegularIn T z := by
  obtain ⟨X, g, hX, hg⟩ := h
  exact ⟨X, g, fun a => hX ⟨a.val, hT a.property⟩, hg⟩

end Scale

namespace Inherited

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

/-- The lower data of a correction serve for the same correction with a scaled
coefficient. -/
def Lower.smul (κ : ℂ) {c : Correction t S} (L : Y.Lower c) : Y.Lower (c.smul κ) :=
  ⟨L.L, L.b, L.j, L.l, L.inclusion, L.levi, L.realizes, L.restricts, L.retains, L.coords,
    L.range_eq, L.base, L.compact, L.parabolics⟩

theorem Lower.smul_value (κ : ℂ) {c : Correction t S} (L : Y.Lower c)
    (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints L.L.G) (Lie.targetMapLinear L.j F z) ≤
      (rationalPoints.map L.j).range)
    (m : OrbitMeasure L.base.model (Lie.targetMapLinear L.j F z)) :
    (L.smul κ).value z hz m = L.value z hz m :=
  rfl

end Inherited

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k}
  {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  {J : Y.Parabolic T q}

/-- A function of the regular orbit and its measure is a combination of the
values of lower data chosen before the orbit, with the coefficients of the
given corrections. -/
def Expresses (J : Y.Parabolic T q)
    (G : ∀ z : RationalLie.Space Y.M.G, J.centralizer z ≤ (rationalPoints.map J.j).range →
      OrbitMeasure J.model (J.point z) → ℂ)
    {n : ℕ} (a : Fin n → Correction t S) : Prop :=
  ∃ E : ∀ j, Y.Lower (a j),
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
    ∀ (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
      (m : OrbitMeasure J.model (J.point z)),
    ∃ (h : ∀ j, stabilizer (rationalPoints (E j).L.G) (Lie.targetMapLinear (E j).j F z) ≤
        (rationalPoints.map (E j).j).range)
      (m' : ∀ j, OrbitMeasure (E j).base.model (Lie.targetMapLinear (E j).j F z)),
    G z hz m = ∑ j, (a j).coefficient * (E j).value z (h j) (m' j)

theorem Slice.descends_iff (L : J.Slice s v d) (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
    {n : ℕ} (a : Fin n → Correction t S) :
    L.Descends U i ψ a ↔
      J.Expresses (fun z hz m => L.integral z hz m U i ψ - L.value z hz m (J.meanTest U i ψ))
        a :=
  Iff.rfl

/-- The family of corrections obtained by listing finitely many families one
after the other. -/
def concat {m : ℕ} {n : Fin m → ℕ} (a : ∀ f, Fin (n f) → Correction t S) :
    Fin (∑ f, n f) → Correction t S :=
  fun j => a (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

omit [Finite k] in
theorem forall_concat {m : ℕ} {n : Fin m → ℕ} (a : ∀ f, Fin (n f) → Correction t S)
    (p : Correction t S → Prop) : (∀ j, p (concat a j)) ↔ ∀ f j, p (a f j) := by
  constructor
  · intro h f j
    have := h (finSigmaFinEquiv ⟨f, j⟩)
    unfold concat at this
    rwa [Equiv.symm_apply_apply] at this
  · intro h j
    exact h _ _

theorem Expresses.congr {G G' : ∀ z : RationalLie.Space Y.M.G,
      J.centralizer z ≤ (rationalPoints.map J.j).range → OrbitMeasure J.model (J.point z) → ℂ}
    {n : ℕ} {a : Fin n → Correction t S} (h : J.Expresses G a)
    (e : ∀ z, Y.M.RegularIn R z → ∀ hz m, G z hz m = G' z hz m) : J.Expresses G' a := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E, fun z hr hz m => ?_⟩
  obtain ⟨h, m', he⟩ := hE z hr hz m
  exact ⟨h, m', (e z hr hz m).symm.trans he⟩

theorem Expresses.zero (J : Y.Parabolic T q) :
    J.Expresses (fun _ _ _ => 0) (Fin.elim0 : Fin 0 → Correction t S) :=
  ⟨fun j => j.elim0, fun _ _ _ _ => ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩⟩

/-- Finitely many expressed functions add up to an expressed function, for the
concatenated corrections. -/
theorem Expresses.sum {m : ℕ} {n : Fin m → ℕ}
    {G : Fin m → ∀ z : RationalLie.Space Y.M.G,
      J.centralizer z ≤ (rationalPoints.map J.j).range → OrbitMeasure J.model (J.point z) → ℂ}
    {a : ∀ f, Fin (n f) → Correction t S} (h : ∀ f, J.Expresses (G f) (a f)) :
    J.Expresses (fun z hz m₀ => ∑ f, G f z hz m₀) (concat a) := by
  choose E hE using h
  refine ⟨fun j => E (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2,
    fun z hr hz m₀ => ?_⟩
  choose h m' he using fun f => hE f z hr hz m₀
  refine ⟨fun j => h _ _, fun j => m' _ _, ?_⟩
  simp only [he]
  exact (Fintype.sum_sigma (fun x : (f : Fin m) × Fin (n f) => (a x.1 x.2).coefficient *
      (E x.1 x.2).value z (h x.1 x.2) (m' x.1 x.2))).symm.trans
    (Fintype.sum_equiv finSigmaFinEquiv.symm _ _ (fun _ => rfl)).symm

/-- The corrections contributed by one cell: the top correction of a slice
`L₂` of a parabolic of the Levi `L`, at the test `φ` with coefficient `κ`,
followed by the lower corrections `b` of `L₂` scaled by `κ`, all lifted from
the transport of `L` to that of the ambient group. -/
def Slice.cellCorrections (L : J.Slice s v d) {T' : Set D.I} {s₂ : Transport T' k}
    {v' : ToralPoint D ℚ} (h : T' ⊂ T) (hs : s.Restricts s₂ h.le) (hv : s.Position v')
    (hd : Finite (s₂.grade v' d)) (hm : S ⊆ T') (φ : s₂.grade v' d → ℂ) (κ : ℂ)
    {n : ℕ} (b : Fin n → Correction s S) : Fin (n + 1) → Correction t S :=
  Fin.cons ((Slice.correction h hs hv hd hm φ κ).lift L.restriction)
    (fun j => ((b j).smul κ).lift L.restriction)

/-- A function of regular orbits and of auxiliary data `X z` is a combination,
with the coefficients of the given corrections, of the values of lower data
chosen before the orbit. -/
def _root_.Langlands.Endoscopy.Weighted.Facet.Inherited.Combines
    (Y : Inherited t S W v₀ e P) {X : RationalLie.Space Y.M.G → Sort*}
    (H : ∀ z, X z → ℂ) {n : ℕ} (a : Fin n → Correction t S) : Prop :=
  ∃ E : ∀ j, Y.Lower (a j),
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z → ∀ x : X z,
    ∃ (h : ∀ j, stabilizer (rationalPoints (E j).L.G) (Lie.targetMapLinear (E j).j F z) ≤
        (rationalPoints.map (E j).j).range)
      (m' : ∀ j, OrbitMeasure (E j).base.model (Lie.targetMapLinear (E j).j F z)),
    H z x = ∑ j, (a j).coefficient * (E j).value z (h j) (m' j)

/-- If a function of the orbits of `J` is, orbit by orbit, a finite sum of
combined functions evaluated at suitable auxiliary data, it is expressed by the
concatenated corrections. -/
theorem Expresses.of_sum {m : ℕ} {n : Fin m → ℕ} {a : ∀ c, Fin (n c) → Correction t S}
    {X : Fin m → RationalLie.Space Y.M.G → Sort*} {H : ∀ c z, X c z → ℂ}
    (hH : ∀ c, Y.Combines (H c) (a c))
    {G : ∀ z : RationalLie.Space Y.M.G,
      J.centralizer z ≤ (rationalPoints.map J.j).range → OrbitMeasure J.model (J.point z) → ℂ}
    (hG : ∀ z, Y.M.RegularIn R z → ∀ hz m₀, ∃ x : ∀ c, X c z, G z hz m₀ = ∑ c, H c z (x c)) :
    J.Expresses G (concat a) := by
  choose E hE using hH
  refine ⟨fun j => E (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2,
    fun z hr hz m₀ => ?_⟩
  obtain ⟨x, hx⟩ := hG z hr hz m₀
  choose h m' he using fun c => hE c z hr (x c)
  refine ⟨fun j => h _ _, fun j => m' _ _, ?_⟩
  rw [hx]
  simp only [he]
  exact (Fintype.sum_sigma (fun x : (f : Fin m) × Fin (n f) => (a x.1 x.2).coefficient *
      (E x.1 x.2).value z (h x.1 x.2) (m' x.1 x.2))).symm.trans
    (Fintype.sum_equiv finSigmaFinEquiv.symm _ _ (fun _ => rfl)).symm

/-- One cell of a lower face: if a slice `L₂` of a parabolic of the Levi `L`
descends with corrections `b`, then `κ` times its normalized integral, for
the refined averaging group of the Levi, combines the cell's corrections. -/
theorem Slice.cell_combines (L : J.Slice s v d) (hl : Slice.LeviLifts J)
    {T' q₂ : Set D.I} {s₂ : Transport T' k} {v' : ToralPoint D ℚ}
    {J₂ : L.inherited.Parabolic T' q₂} (L₂ : J₂.Slice s₂ v' d) (h : T' ⊂ T)
    (hv : s.Position v') (hd : Finite (s₂.grade v' d))
    {Z₂ : Residual s v'} (U₂ : L.inherited.At Z₂)
    {Z₀₂ : Residual t₀ v'} {U₀₂ : Y₀.At Z₀₂} (i₂ : U₂.Inclusion U₀₂)
    (ψ₂ : s.flat e T' → Equiv.Perm (t₀.grade v' d) → s₂.grade v' d → ℂ)
    {n : ℕ} {b : Fin n → Correction s S}
    (hD : L₂.Descends U₂ i₂ ψ₂ b) (κ : ℂ) :
    Y.Combines (X := fun z => PProd (J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
        (OrbitMeasure J₂.model (J₂.point z)))
      (fun z x => κ * L₂.integral z x.1 x.2 U₂ i₂ ψ₂)
      (L.cellCorrections h L₂.restriction hv hd J₂.contains
        (J₂.meanTest U₂ i₂ ψ₂) κ b) := by
  obtain ⟨E, hE⟩ := hD
  refine ⟨Fin.cons (L.liftLower hl (L₂.lower h hv hd (J₂.meanTest U₂ i₂ ψ₂) κ))
    (fun j => L.liftLower hl ((E j).smul κ)), fun z hr x => ?_⟩
  obtain ⟨h', m', he⟩ := hE z (Chart.RegularIn.mono hr J.sub) x.1 x.2
  refine ⟨Fin.cons x.1 h', Fin.cons x.2 m', ?_⟩
  rw [Fin.sum_univ_succ]
  change _ = κ * (L.liftLower hl (L₂.lower h hv hd
      (J₂.meanTest U₂ i₂ ψ₂) κ)).value z x.1 x.2 +
    ∑ j : Fin n, (κ * (b j).coefficient) * (L.liftLower hl ((E j).smul κ)).value z (h' j) (m' j)
  simp only [Slice.liftLower_value, Lower.smul_value, Slice.lower_value]
  rw [← sub_eq_iff_eq_add', ← mul_sub, he, Finset.mul_sum]
  simp only [mul_assoc]

/-- The inner term of one face, decomposed into cells. If, orbit by orbit, the
inner term of the face `j` is a combination with coefficients `κ` of normalized
integrals of slices `L₂ c` of parabolics of the Levi `L`, and each `L₂ c`
descends, then the inner term is expressed by the concatenated corrections of
the cells. The tests `φ c` are the mean tests of the slices. -/
theorem Slice.innerTerm_expresses (L : J.Slice s v d) (hl : Slice.LeviLifts J)
    {b : ℕ} {a : Fin b → InnerFace S T q} (Q : ∀ j, Y.Parabolic (a j).levi (a j).roots)
    (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b)
    {m : ℕ} {q₂ : Fin m → Set D.I} {v' : Fin m → ToralPoint D ℚ} {s₂ : Fin m → Transport (a j).levi k}
    {Z₂ : ∀ c, Residual s (v' c)}
    (ψ₂ : ∀ c, s.flat e (a j).levi → Equiv.Perm (t₀.grade (v' c) d) → (s₂ c).grade (v' c) d → ℂ)
    (κ : Fin m → ℂ) (hv : ∀ c, s.Position (v' c)) (hd : ∀ c, Finite ((s₂ c).grade (v' c) d))
    {J₂ : ∀ c, L.inherited.Parabolic (a j).levi (q₂ c)} (L₂ : ∀ c, (J₂ c).Slice (s₂ c) (v' c) d)
    (U₂ : ∀ c, L.inherited.At (Z₂ c)) {Z₀₂ : ∀ c, Residual t₀ (v' c)}
    {U₀₂ : ∀ c, Y₀.At (Z₀₂ c)} (i₂ : ∀ c, (U₂ c).Inclusion (U₀₂ c))
    (hcell : ∀ z, Y.M.RegularIn R z → ∀ hz m₀, ∃ (hz₂ : ∀ c, (J₂ c).centralizer z ≤
        (rationalPoints.map (J₂ c).j).range) (m₂ : ∀ c, OrbitMeasure (J₂ c).model ((J₂ c).point z)),
      L.innerTerm z hz m₀ Q U i ψ j =
        ∑ c, κ c * (L₂ c).integral z (hz₂ c) (m₂ c) (U₂ c) (i₂ c) (ψ₂ c))
    {n : Fin m → ℕ} {bb : ∀ c, Fin (n c) → Correction s S}
    (hD : ∀ c, (L₂ c).Descends (U₂ c) (i₂ c) (ψ₂ c) (bb c))
    (φ : ∀ c, (s₂ c).grade (v' c) d → ℂ)
    (hφ : ∀ c, (J₂ c).meanTest (U₂ c) (i₂ c) (ψ₂ c) = φ c) :
    J.Expresses (fun z hz m₀ => L.innerTerm z hz m₀ Q U i ψ j)
      (concat fun c => L.cellCorrections (a j).proper (L₂ c).restriction (hv c) (hd c)
        (a j).contains (φ c) (κ c) (bb c)) := by
  refine Expresses.of_sum (J := J) (G := fun z hz m₀ => L.innerTerm z hz m₀ Q U i ψ j)
    (a := fun c => L.cellCorrections (a j).proper (L₂ c).restriction (hv c) (hd c)
        (a j).contains (φ c) (κ c) (bb c))
    (X := fun c z => PProd ((J₂ c).centralizer z ≤
      (rationalPoints.map (J₂ c).j).range) (OrbitMeasure (J₂ c).model ((J₂ c).point z)))
    (H := fun c z x => κ c * (L₂ c).integral z x.1 x.2 (U₂ c) (i₂ c) (ψ₂ c))
    (fun c => ?_) (fun z hr hz m₀ => ?_)
  · have h := L.cell_combines hl (L₂ c) (a j).proper (hv c) (hd c) (U₂ c) (i₂ c) (ψ₂ c) (hD c) (κ c)
    rw [hφ c] at h
    exact h
  · obtain ⟨hz₂, m₂, he⟩ := hcell z hr hz m₀
    exact ⟨fun c => ⟨hz₂ c, m₂ c⟩, he⟩

section Closed

attribute [local instance] lieSpaceTop

omit [FiniteDimensional ℝ V] in
/-- The orbit of a regular point under the Levi of a parabolic is closed: the
point is toral for a conjugate chart, hence semisimple. -/
theorem closed_orbit_of_regularIn (J : Y.Parabolic T q) {z : RationalLie.Space Y.M.G}
    (hr : Y.M.RegularIn R z) : IsClosed (orbit (rationalPoints J.L.G) (J.point z)) := by
  obtain ⟨X, g, -, hg⟩ := hr
  have h : (Y.M.rechart g⁻¹).IsToralVector z := by
    refine ⟨X, ?_⟩
    rw [Chart.rechart_expand, ← hg]
    change _ = (adjoint Y.M.G _ g⁻¹ * adjoint Y.M.G _ g) _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  exact RationalLie.closed_orbit_semisimple_local _ (h.semisimple.map J.j)

end Closed

end Inherited.Parabolic

/-- `FaceAverageStatement` for parabolics with the Levi roots `T`, the rest of
the data except the transports, positions and parabolic roots being fixed. -/
private def FaceAverageFor {D : BasedDatum.{i,x,y}} (I S : Set D.I) (k : Type r) [Field k]
    [Finite k]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (F' : Type u') [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    (A : FieldFrame k F) (B : TameFrame A) (P : TameGrading B)
    (A' : FieldFrame k F') (B' : TameFrame A') (P' : TameGrading B')
    (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (W : Words I) (v₀ : ToralPoint D ℚ) (d : ℚ) (N : ℕ)
    (T : Set D.I) : Prop :=
  ∀ {R R₀ q : Set D.I} {t₀ : Transport R₀ k} {t : Transport R k} {s : Transport T k}
    {v : ToralPoint D ℚ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v → Finite (t₀.grade v d) →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    Finite (s.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      {J : Y.Parabolic T q} {J' : Y'.Parabolic T q}
      (L : J.Slice s v d) (L' : J'.Slice s v d)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀')
      (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ),
    J.meanTest U i ψ = J'.meanTest U' i' ψ ∧
    ∃ (n : ℕ) (a : Fin n → Correction t S),
      (∀ j, (a j).roots ⊂ T) ∧ L.Descends U i ψ a ∧ L'.Descends U' i' ψ a ∧
      (t.Admissible v₀ 0 → t.Admissible v d →
        ∀ j, (a j).transport.Admissible (a j).position (a j).depth)

/-- The induction on the Levi roots: the descent for the Levi roots `T` follows
from the descent for the Levi roots of the faces, applied to the cells of the
inner face terms inside the Levi of the slice. -/
private theorem faceAverageFor (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hS : FaceSplittingStatement.{i,x,y,r,u,u',w}) (hL : FaceLeviStatement.{i,x,y,r,u,w})
    (hL' : FaceLeviStatement.{i,x,y,r,u',w}) (hC : FaceCellsOuterStatement.{i,x,y,r,u,u',w})
    {D : BasedDatum.{i,x,y}} (I S : Set D.I) (k : Type r) [Field k] [Finite k]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (F' : Type u') [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    (A : FieldFrame k F) (B : TameFrame A) (P : TameGrading B)
    (A' : FieldFrame k F') (B' : TameFrame A') (P' : TameGrading B')
    (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (W : Words I) (v₀ : ToralPoint D ℚ) (d : ℚ) (N : ℕ)
    (T : Set D.I) : FaceAverageFor I S k F F' A B P A' B' P' V e W v₀ d N T := by
  refine WellFoundedLT.induction (motive := fun T => FaceAverageFor I S k F F' A B P A' B' P' V e W v₀
    d N T) T ?_
  intro T IH R R₀ q t₀ t s v hN hX h₀e h₀v₀ h₀v h₀d he hv₀ hv hd hsd Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' J J'
    L L' U U' i i' ψ
  refine ⟨Inherited.Parabolic.meanTest_eq_of_heightLaw hH hN hX h₀e h₀v₀ h₀v h₀d he hv₀ hv hd
    J J' U U' i i' ψ, ?_⟩
  obtain ⟨b, a, -, ⟨Q, hQ⟩, ⟨Q', hQ'⟩⟩ := hS hN hX he hv₀ J J'
  obtain ⟨hL1, -, hL3⟩ := hL hN hX he hv₀ L
  obtain ⟨hL1', -, hL3'⟩ := hL' hN hX he hv₀ L'
  choose m q₂ v' s₂ Z₂ Z₀₂ ψ₂ κ hpos hfin hfin₂ hpos₀ hfin₀ hadm hcF hcF' using
    fun j => hC hN hX h₀e h₀v₀ h₀v h₀d he hv₀ hv hd hsd L L' U U' i i' ψ Q Q' hQ hQ' j
  choose J₂ L₂ U₂ U₀₂ i₂ hcell using hcF
  choose J₂' L₂' U₂' U₀₂' i₂' hcell' using hcF'
  have hse : s.Invariant e := L.restriction.invariant he
  have hsv₀ : s.Position v₀ := L.restriction.position hv₀
  choose hmean nb bb hroots hD hD' hadmb using fun j c =>
    IH (a j).levi (a j).proper hN hX h₀e h₀v₀ (hpos₀ j c) (hfin₀ j c) hse hsv₀ (hpos j c)
      (hfin j c) (hfin₂ j c) (L₂ j c) (L₂' j c) (U₂ j c) (U₂' j c) (i₂ j c) (i₂' j c) (ψ₂ j c)
  let φ : ∀ j c, (s₂ j c).grade (v' j c) d → ℂ := fun j c =>
    (J₂ j c).meanTest (U₂ j c) (i₂ j c) (ψ₂ j c)
  refine ⟨_, Inherited.Parabolic.concat fun j => Inherited.Parabolic.concat fun c =>
    L.cellCorrections (a j).proper (L₂ j c).restriction (hpos j c) (hfin₂ j c) (a j).contains
      (φ j c) (κ j c) (bb j c), ?_, ?_, ?_, ?_⟩
  · refine (Inherited.Parabolic.forall_concat _ (fun c => c.roots ⊂ T)).mpr fun j =>
      (Inherited.Parabolic.forall_concat _ (fun c => c.roots ⊂ T)).mpr fun c k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Inherited.Parabolic.Slice.cellCorrections, Fin.cons_zero]
      exact (a j).proper
    · simp only [Inherited.Parabolic.Slice.cellCorrections, Fin.cons_succ]
      exact (hroots j c k).trans (a j).proper
  · refine (Inherited.Parabolic.Slice.descends_iff L U i ψ _).mpr
      (Inherited.Parabolic.Expresses.congr (Inherited.Parabolic.Expresses.sum fun j =>
        L.innerTerm_expresses hL3 Q U i ψ j (ψ₂ j) (κ j) (hpos j) (hfin₂ j) (L₂ j) (U₂ j)
          (i₂ j) (hcell j) (hD j) (φ j) (fun c => rfl)) fun z hr hz m₀ => ?_)
    exact (eq_sub_of_add_eq' (L.integral_eq_value_add z hz m₀ Q hsd
      (Inherited.Parabolic.closed_orbit_of_regularIn J hr) hQ hL1 U i ψ).symm)
  · refine (Inherited.Parabolic.Slice.descends_iff L' U' i' ψ _).mpr
      (Inherited.Parabolic.Expresses.congr (Inherited.Parabolic.Expresses.sum fun j =>
        L'.innerTerm_expresses hL3' Q' U' i' ψ j (ψ₂ j) (κ j) (hpos j) (hfin₂ j) (L₂' j)
          (U₂' j) (i₂' j) (hcell' j) (hD' j) (φ j) (fun c => (hmean j c).symm)) fun z hr hz m₀ => ?_)
    exact (eq_sub_of_add_eq' (L'.integral_eq_value_add z hz m₀ Q' hsd
      (Inherited.Parabolic.closed_orbit_of_regularIn J' hr) hQ' hL1' U' i' ψ).symm)
  · intro h₀ hvd
    refine (Inherited.Parabolic.forall_concat _
      (fun c => c.transport.Admissible c.position c.depth)).mpr fun j =>
      (Inherited.Parabolic.forall_concat _
        (fun c => c.transport.Admissible c.position c.depth)).mpr fun c k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Inherited.Parabolic.Slice.cellCorrections, Fin.cons_zero]
      exact (L₂ j c).restriction.admissible (hadm j hvd c)
    · simp only [Inherited.Parabolic.Slice.cellCorrections, Fin.cons_succ]
      exact hadmb j c (L.restriction.admissible h₀) (hadm j hvd c) k

/-- `FaceAverageStatement` follows from the comparison of height masses, the
splitting of the face weights, the description of the Levi of a slice and the
cell decomposition of the inner face terms. -/
theorem faceAverage_of_cells (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hS : FaceSplittingStatement.{i,x,y,r,u,u',w}) (hL : FaceLeviStatement.{i,x,y,r,u,w})
    (hL' : FaceLeviStatement.{i,x,y,r,u',w}) (hC : FaceCellsOuterStatement.{i,x,y,r,u,u',w}) :
    FaceAverageStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t s v₀ v d N
  exact faceAverageFor hH hS hL hL' hC I S k F F' A B P A' B' P' V e W v₀ d N T

/-- `FaceAverageStatement` follows from the input statements of `faceAverage_of_cells` and of
`faceCells_of`: the cell decomposition `FaceCellsOuterStatement` is supplied by
`faceCells_of`, which shares `HeightLawStatement` and `FaceLeviStatement` with
`faceAverage_of_cells`. -/
theorem faceAverage_of_inputs (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hS : FaceSplittingStatement.{i,x,y,r,u,u',w})
    (hFL : FaceLeviStatement.{i,x,y,r,u,w}) (hFL' : FaceLeviStatement.{i,x,y,r,u',w})
    (hD : DoubleCosetsStatement.{i,x,y,r,u,u',w})
    (hTL : TranslatedLawStatement.{i,x,y,r,u,u',w})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w})
    (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hRM : RadicalMeasureStatement.{i,x,y,r,u,u',w})
    (hLM : LeviMassStatement.{i,x,y,r,u,u',w})
    (hN : NestedParabolicStatement.{i,x,y,r,u,w}) (hN' : NestedParabolicStatement.{i,x,y,r,u',w})
    (hP : LeviParabolicsStatement.{i,x,y,r,u,w}) (hP' : LeviParabolicsStatement.{i,x,y,r,u',w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hB' : LeviBaseStatement.{i,x,y,r,u'})
    (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hT' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u})
    (hL' : SubsystemLatticeStatement.{i,x,y,r,u'}) :
    FaceAverageStatement.{i,x,y,r,u,u',w} :=
  faceAverage_of_cells hH hS hFL hFL'
    (faceCells_of hD hTL hF hF' hFL hFL' hM hRM hLM hH hN hN' hP hP' hB hB' hT hT' hL hL')

end Langlands.Endoscopy.Weighted.Facet
