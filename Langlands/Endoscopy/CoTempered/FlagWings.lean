import Langlands.Endoscopy.CoTempered.FlagRefinement

/-! # The maximal and bottom flags in the same ordered basis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
open SelfDualBlocks GenericIntertwining

universe g u
variable {n : ℕ} (b : Fin n → ℝ) (a : Fin n → ℤ)

theorem bottom_refines (i j : Fin n) (h : a i < a j) :
    bottom b a i < bottom b a j := (bottom_lt b a i j).mpr (.inl h)

theorem bottom_tie (i j : Fin n) (h : bottom b a i = bottom b a j) : a i = a j :=
  le_antisymm (le_of_not_gt fun e => (bottom_refines b a j i e).ne h.symm)
    (le_of_not_gt fun e => (bottom_refines b a i j e).ne h)

variable {F : Type u} [Field F]

/-- Entries away from the identity belong only to strictly increasing blocks. -/
def strict (s : Fin n → ℤ) (X : GeneralLinear n F) : Prop :=
  ∀ i j, X.val i j ≠ (1 : Matrix (Fin n) (Fin n) F) i j → s i < s j

theorem strict_iff (s : Fin n → ℤ) (X : GeneralLinear n F) :
    strict s X ↔ IsUpper s X.val ∧ IsUnitDiagonal s X.val := by
  constructor
  · intro h
    constructor
    · intro i j hij
      have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
      by_contra he
      exact hij.not_ge (h i j (by simpa only [Matrix.one_apply_ne hn] using he)).le
    · intro i j hij
      exact of_not_not fun he => (h i j he).ne hij
  · rintro ⟨hu,hd⟩ i j hij
    rcases lt_trichotomy (s i) (s j) with h|h|h
    · exact h
    · exact (hij (hd i j h)).elim
    · have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ h
      exact (hij ((hu i j h).trans (Matrix.one_apply_ne hn).symm)).elim

variable {G : Type g} [Group G] [TopologicalSpace G]
  (ρ : G →* GeneralLinear n F) (D E : Parabolic G)

/-- The subgroup tests in a common basis. Equality of ranks allows
all matrix entries within the same block. -/
structure Blocks (s : Fin n → ℤ) : Prop where
  flag : ∀ x, x ∈ D.P ↔ IsUpper s (ρ x).val
  levi : ∀ x, x ∈ D.M ↔ ∀ i j, (ρ x).val i j ≠ 0 → s i = s j
  radical : ∀ x, x ∈ D.N ↔ IsUpper s (ρ x).val ∧ IsUnitDiagonal s (ρ x).val

variable {b a ρ D E}

theorem Blocks.rad (h : Blocks ρ D a) (x : G) : x ∈ D.N ↔ strict a (ρ x) :=
  (h.radical x).trans (strict_iff _ _).symm

theorem Blocks.nested (h : Blocks ρ D a) (k : Blocks ρ E (bottom b a)) :
    D.N ≤ E.N ∧ E.P ≤ D.P ∧ E.M ≤ D.M := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (k.rad x).mpr fun i j e => bottom_refines b a i j ((h.rad x).mp hx i j e)
  · intro x hx
    exact (h.flag x).mpr fun i j e => (k.flag x).mp hx i j (bottom_refines b a j i e)
  · intro x hx
    exact (h.levi x).mpr fun i j e => bottom_tie b a i j ((k.levi x).mp hx i j e)

theorem Blocks.moved (k : Blocks ρ E (bottom b a)) {w : G}
    (hw : Matches (bottom b a) (bottom b (-a)) (ρ w))
    (hi : Matches (bottom b (-a)) (bottom b a) (ρ w)⁻¹) (x : G) :
    x ∈ movedRadical E.N w ↔ strict (bottom b (-a)) (ρ x) := by
  change w⁻¹ * x * (w⁻¹)⁻¹ ∈ E.N ↔ _
  rw [k.radical,strict_iff]
  simp only [map_mul,map_inv]
  exact transport_iff hi (by rw [inv_inv]; exact hw) (ρ x)

theorem Blocks.position (h : Blocks ρ D a) (k : Blocks ρ E (bottom b a))
    (faithful : Function.Injective ρ) {w : G}
    (hw : Matches (bottom b a) (bottom b (-a)) (ρ w))
    (hi : Matches (bottom b (-a)) (bottom b a) (ρ w)⁻¹) :
    D.M ⊓ E.N ≤ movedRadical E.N w ∧ Disjoint D.N (movedRadical E.N w) := by
  constructor
  · intro x hx
    apply (k.moved hw hi x).mpr
    intro i j hij
    have hlt := (k.rad x).mp hx.2 i j hij
    have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    have ht := (h.levi x).mp hx.1 i j (by simpa only [Matrix.one_apply_ne hn] using hij)
    have hb := (bottom_lt b a i j).mp hlt
    exact (bottom_lt b (-a) i j).mpr (.inr ⟨congrArg Neg.neg ht,
      (hb.resolve_left ht.not_lt).2⟩)
  · apply Subgroup.disjoint_def.mpr
    intro x hx hy
    apply faithful
    rw [map_one]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (ρ x).val i j = (1 : Matrix (Fin n) (Fin n) F) i j
    by_contra he
    have ha := (h.rad x).mp hx i j he
    have ht := (k.moved hw hi x).mp hy i j he
    exact ht.not_ge (bottom_refines b (-a) j i (neg_lt_neg ha)).le

theorem matches_bottom {A : GeneralLinear n F}
    (ha : Matches a (-a) A) (hb : ∀ i j, A.val i j ≠ 0 → b i = b j) :
    Matches (bottom b a) (bottom b (-a)) A := by
  intro i j hij
  simp only [bottom,coarse,ha i j hij,hb i j hij]

theorem matches_bottom_inv {A : GeneralLinear n F}
    (ha : Matches (-a) a A) (hb : ∀ i j, A.val i j ≠ 0 → b i = b j) :
    Matches (bottom b (-a)) (bottom b a) A := by
  intro i j hij
  simp only [bottom,coarse,ha i j hij,hb i j hij]

theorem diagonal_product {X Z : GeneralLinear n F}
    (hx : ∀ i j, X.val i j ≠ 0 → a i = a j) (hz : IsUnitDiagonal (-a) Z.val)
    (i j : Fin n) (hij : a i = a j) :
    (X * Z).val i j = X.val i j := by
  have he : (X.val * Z.val) i j =
      (X.val * (1 : Matrix (Fin n) (Fin n) F)) i j := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : X.val i l = 0
    · rw [hl,zero_mul,zero_mul]
    · rw [hz l j (congrArg Neg.neg ((hx i l hl).symm.trans hij))]
  rw [Matrix.mul_one] at he
  exact he

/-- Extract the diagonal blocks after conjugating into the opposite
parabolic. The lift need not preserve the lattice. -/
theorem Blocks.project (h : Blocks ρ D a) {w : G}
    (hw : Matches a (-a) (ρ w)) (hi : Matches (-a) a (ρ w)⁻¹)
    (carry : ∀ x : G, x ∈ D.M ↔ w * x * w⁻¹ ∈ D.M)
    (p : D.P) (i j : Fin n) :
    (ρ (w⁻¹ * (D.split.projection p : G) * w)).val i j = 0 ∨
    (ρ (w⁻¹ * (D.split.projection p : G) * w)).val i j =
      (ρ (w⁻¹ * (p : G) * w)).val i j := by
  let m := D.split.projection p
  let y := w⁻¹ * (m : G) * w
  let z := w⁻¹ * ((m : G)⁻¹ * (p : G)) * w
  have hm : y ∈ D.M := by
    rw [carry y, show w * y * w⁻¹ = m.val by unfold y; group]
    exact m.property
  have hz : IsUnitDiagonal (-a) (ρ z).val := by
    have hr := (h.radical _).mp (D.split.projection_inv_mul_mem p)
    have ht := transport (s := a) (t := -a) (A := (ρ w)⁻¹)
      (by intro l k he; exact (congrArg Neg.neg (hi l k he)).trans (neg_neg _)) (by
        rw [inv_inv]
        intro l k he
        exact (neg_eq_iff_eq_neg.mp (hw l k he))) hr
    unfold z
    rw [map_mul,map_mul ρ w⁻¹,map_inv]
    simpa only [inv_inv] using ht.2
  have hd := (h.levi y).mp hm
  by_cases hxy : (ρ y).val i j = 0
  · exact Or.inl hxy
  right
  have he : w⁻¹ * (p : G) * w = y * z := by unfold y z; group
  rw [he,map_mul ρ y z]
  exact (diagonal_product hd hz i j (hd i j hxy)).symm

def integralEntries (R : Subring F) (X : GeneralLinear n F) : Prop :=
  ∀ i j, X.val i j ∈ R

/-- A lattice stabilizer imposes the entry conditions on a matrix
and its inverse. This property survives the outer Levi projection
in target coordinates. -/
theorem Blocks.compact (h : Blocks ρ D a) {w : G}
    (hw : Matches a (-a) (ρ w)) (hi : Matches (-a) a (ρ w)⁻¹)
    (carry : ∀ x : G, x ∈ D.M ↔ w * x * w⁻¹ ∈ D.M)
    {K : OpenSubgroup G} (R : Subring F)
    (hk : ∀ x, x ∈ K ↔ integralEntries R (ρ x) ∧ integralEntries R (ρ x⁻¹))
    (p : D.P) (hp : w⁻¹ * (p : G) * w ∈ K) :
    w⁻¹ * (D.split.projection p : G) * w ∈ K := by
  have ht (q : D.P) (hq : w⁻¹ * (q : G) * w ∈ K) :
      integralEntries R (ρ (w⁻¹ * (D.split.projection q : G) * w)) := by
    intro i j
    rcases h.project hw hi carry q i j with e|e
    · rw [e]; exact R.zero_mem
    · rw [e]; exact ((hk _).mp hq).1 i j
  refine (hk _).mpr ⟨ht p hp,?_⟩
  have hq : w⁻¹ * ((p⁻¹ : D.P) : G) * w ∈ K := by
    rw [Subgroup.coe_inv, show w⁻¹ * (p : G)⁻¹ * w = (w⁻¹ * (p : G) * w)⁻¹ by group]
    exact K.inv_mem hp
  have hi' := ht _ hq
  rw [map_inv, Subgroup.coe_inv] at hi'
  rw [show (w⁻¹ * (D.split.projection p : G) * w)⁻¹ =
    w⁻¹ * (D.split.projection p : G)⁻¹ * w by group]
  exact hi'

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders

open CategoryTheory AlgebraicGeometry MeasureTheory Filter _root_.Topology
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (J : H.diagram.upper.Images e)
  [MeasurableSpace J.I.D.N] [BorelSpace J.I.D.N]
  (ν : Measure J.I.D.N) [ν.IsHaarMeasure]
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram
local notation "x₀" => exponent labels e
local notation "a₀" => wings labels

/-- Matrix form of the normalization comparison. Read both flags in
one faithful representation, with a lattice stabilizer as compact open. -/
def blockComparison
    (r : rationalPoints G →* GeneralLinear N F) (faithful : Function.Injective r)
    (maximal : BlockOrders.Blocks r J.I.D (a₀))
    (lower : BlockOrders.Blocks r (Y).P₀.D (BlockOrders.bottom x₀ a₀))
    (hw : J.w.rep = D.g)
    (ha : Matches (a₀) (-(a₀)) (r D.g)) (ha' : Matches (-(a₀)) (a₀) (r D.g)⁻¹)
    (he : ∀ i j, (r D.g).val i j ≠ 0 → (x₀) i = (x₀) j)
    (he' : ∀ i j, ((r D.g)⁻¹).val i j ≠ 0 → (x₀) i = (x₀) j)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔ integralEntries R (r x) ∧ integralEntries R (r x⁻¹))
    (hb : ν {u : J.I.D.N | D.g⁻¹ * (u : rationalPoints G) * D.g ∈ C.K} = H.base.mass)
    (same : ∀ v, J.left.value v = J.right.value v)
    (clear : J.I.ClearedValues (J.I.translate J.w) J.maximal)
    (reg : J.I.RegularMap (J.I.translate J.w) J.maximal) (x : ℂ)
    (initial : ∀ᶠ s in 𝓝 x,
      let α := X.maximalMultiplier ψ τ (inv D.g) s
      let β := X.refinedMultiplier ψ τ (inv D.g) s
      let z := (Y).P₀.χ (exponents X.b e s)
      α ≠ 0 → β ≠ 0 → z ∈ (Y).bottom.Ω ∧ H.base.num.val z / H.base.den.val z = β ∧
        ∃ I : StandardIntegral J.w (J.I.twisted s), I.OrbitMass C.K H.base.mass ∧
          ∀ f, (J.maximal s f).1.1 1 = α • (I.weyl f).1.1 1) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X J := by
  obtain ⟨hU,hP,hM⟩ := maximal.nested lower
  obtain ⟨hp,ho⟩ := maximal.position lower faithful (matches_bottom ha he)
    (matches_bottom_inv ha' he')
  refine H.nestedComparison J ν ψ τ inv hU hP hM hw hp ho ?_ hb same clear reg x initial
  have carry : ∀ x, x ∈ J.I.D.M ↔ D.g * x * D.g⁻¹ ∈ J.I.D.M := by
    rw [← hw]
    exact J.w.carries
  intro y hy
  exact maximal.compact ha ha' carry R hK
    (Subgroup.inclusion ((Y).P₀.D.split.unipotent_le.trans hP) y) hy

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
