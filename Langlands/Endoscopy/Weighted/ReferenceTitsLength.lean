import Langlands.Endoscopy.Weighted.ReferenceSinglePinning
import Langlands.Endoscopy.TransferFactor.CanonicalTitsProductProof
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-! # Absolute lengths from the pinned Tits sections -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Group.RootBase TransferFactor
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace AbsoluteWord
variable {Λ J : Type} [Group Λ] [Group J] [MulDistribMulAction Λ J]
  {I : Type} [Fintype I] {n : Λ → J} (u : AbsoluteWord I n)
  {I₀ X Y : Type} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing I₀ ℤ X Y} {b : P.Base}

/-- Identify the absolute roots and write the action as a Weyl element
after a permutation preserving the positive system. -/
structure Chamber (b : P.Base) where
  e : I ≃ I₀
  positive : ∀ i, i ∈ u.o.pos ↔ b.IsPos (e i)
  w : u.L → P.weylGroup
  star : u.L → Equiv.Perm I₀
  based : ∀ k i, b.IsPos (star k i) ↔ b.IsPos i
  action : ∀ k i, e (u.o.act k i) = P.weylGroupToPerm (w k) (star k (e i))

namespace Chamber
variable {u} (c : u.Chamber b)

omit [Fintype I] in
theorem back (k : u.L) (i : I) : u.o.act k⁻¹ i ∈ u.o.pos ↔
    b.IsPos (P.weylGroupToPerm (c.w k)⁻¹ (c.e i)) := by
  have he : c.star k (c.e (u.o.act k⁻¹ i)) = P.weylGroupToPerm (c.w k)⁻¹ (c.e i) := by
    apply (P.weylGroupToPerm (c.w k)).injective
    rw [← c.action,u.o.act_cancel,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [c.positive,← c.based k,he]

variable [Finite I₀] [P.IsReduced]

theorem count (k : u.L) :
    (Finset.univ.filter (fun i : u.o.pos => u.o.signs.neg k i = true)).card = len b (c.w k) := by
  obtain ⟨_,cs,_,_,hl⟩ := exists_coxeterSystem b
  have hi : len b (c.w k) = len b (c.w k)⁻¹ := by rw [← hl,← hl,cs.length_inv]
  rw [hi,len,Set.ncard_eq_toFinset_card]
  refine Finset.card_bij (fun i _ => c.e i.val) ?_ ?_ ?_
  · intro i h
    rw [Finset.mem_filter,u.o.neg,c.back] at h
    rw [Set.Finite.mem_toFinset]
    exact ⟨(c.positive i).mp i.property,h.2⟩
  · exact fun _ _ _ _ h => Subtype.ext (c.e.injective h)
  · intro j hj
    rw [Set.Finite.mem_toFinset] at hj
    have h : b.IsPos j ∧ ¬b.IsPos (P.weylGroupToPerm (c.w k)⁻¹ j) := hj
    refine ⟨⟨c.e.symm j,(c.positive _).mpr (by simpa using h.1)⟩,?_,c.e.apply_symm_apply _⟩
    rw [Finset.mem_filter,u.o.neg,c.back]
    exact ⟨Finset.mem_univ _,by simpa using h.2⟩

end Chamber

/-- A section evaluated in the same simple lifts in every reduced expression
of the Weyl part. No count of inversions of the absolute action is included. -/
structure TitsData where
  I₀ : Type
  X : Type
  Y : Type
  [a : AddCommGroup X]
  [d : AddCommGroup Y]
  [fin : Finite I₀]
  P : RootPairing I₀ ℤ X Y
  [red : P.IsReduced]
  b : P.Base
  chamber : u.Chamber b
  letter : b.support → u.G
  section_eq : ∀ k (l : List b.support), (l.map (simple b)).prod = chamber.w k →
    (∀ l' : List b.support, (l'.map (simple b)).prod = (l.map (simple b)).prod →
      l.length ≤ l'.length) → u.word k = (l.map letter).prod

namespace TitsData
attribute [local instance] a d fin red
variable {u} (t : u.TitsData)

include t in
theorem length : u.InversionLength := by
  let s : I → u.G := fun i => if h : t.chamber.e i ∈ t.b.support then t.letter ⟨_,h⟩ else 1
  let j : t.b.support → I := fun i => t.chamber.e.symm i.val
  have hs : s ∘ j = t.letter := by funext i; simp [s,j]
  refine ⟨s,fun k => ?_⟩
  obtain ⟨l,hl,he⟩ := exists_list_length_eq t.b (t.chamber.w k)
  refine ⟨l.map j,?_,by rw [List.length_map,he,t.chamber.count]⟩
  rw [List.map_map,hs]
  exact t.section_eq k l hl ((minimal_iff t.b l).mpr (by rw [hl,he]))

variable [Finite I₀] [P.IsReduced]

def ofReduced (c : u.Chamber b) (s : b.support → u.G)
    (h : ∀ k (l : List b.support), (l.map (simple b)).prod = c.w k →
      l.length = len b (l.map (simple b)).prod → u.word k = (l.map s).prod) : u.TitsData where
  I₀ := I₀
  X := X
  Y := Y
  P := P
  b := b
  chamber := c
  letter := s
  section_eq k l h₁ h₂ := h k l h₁ ((minimal_iff b l).mp h₂)

section Geometric
variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The canonical section in the normalizer of a split pinning. -/
def geometric (c : u.Chamber p.base) (m : normalizerPoints p.inclusion →* u.G)
    (v : p.rootDatum.weylGroup → normalizerPoints p.inclusion) (hv : IsCanonicalTitsSection p v)
    (h : ∀ k, u.word k = m (v (c.w k))) : u.TitsData := by
  let : p.rootDatum.IsReduced := p.isReduced
  refine ofReduced c (m ∘ p.titsNormalizerPoint) ?_
  intro k l hl he
  rw [h,← hl]
  have hv' : v (l.map (simple p.base)).prod = (l.map p.titsNormalizerPoint).prod :=
    hv.2.1 l ((minimal_iff p.base l).mpr he)
  rw [hv',map_list_prod,List.map_map]

/-- Fix the section supplied by the canonical Tits product theorem. -/
def canonical (c : u.Chamber p.base) (m : normalizerPoints p.inclusion →* u.G)
    (h : ∀ k, u.word k = m ((canonicalTitsProduct K G p).choose (c.w k))) : u.TitsData :=
  geometric p c m _ (canonicalTitsProduct K G p).choose_spec h
end Geometric

section Dual
open Parameter DualTits
variable {W : Type} [Group W] {r : ℕ} {grp : Subgroup (ComplexGL r × W)}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL r} {x : I₀ → Multiplicative ℂ →* ComplexGL r}

/-- Dual Tits representatives can be read inside any subgroup containing
the simple lifts, without extending its homomorphism to the full matrix group. -/
def dual (c : u.Chamber b) (s : SimpleLifts grp b j x) {H : Subgroup (ComplexGL r)}
    (hs : ∀ i, simpleTits s i ∈ H) (m : H →* u.G)
    (h : ∀ k, ∃ a : H, a.val = tits s (c.w k) ∧ u.word k = m a) : u.TitsData := by
  let letter : b.support → H := fun i => ⟨_,hs i⟩
  refine ofReduced c (m ∘ letter) ?_
  intro k l hl he
  obtain ⟨a,ha,hk⟩ := h k
  have ha' : a = (l.map letter).prod := by
    apply Subtype.ext
    change a.val = H.subtype (l.map letter).prod
    rw [ha,← hl,tits_eq s he,map_list_prod,List.map_map]
    rfl
  rw [hk,ha',map_list_prod,List.map_map]
end Dual
end TitsData
end AbsoluteWord

namespace CoveringLevi.MatchedPinning.ArithmeticPinning
open WeylCup WeylCup.AbsoluteTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  {E : MatchedPinning R} [MulDistribMulAction E.W (SeparableClosure F)ˣ]
  (D : E.ArithmeticPinning)
attribute [local instance] ArithmeticPinning.grp ArithmeticPinning.gM ArithmeticPinning.gN
  ArithmeticPinning.gM' ArithmeticPinning.gN' ArithmeticPinning.gA ArithmeticPinning.gB
  ArithmeticPinning.gF ArithmeticPinning.coeff ArithmeticPinning.g₁ ArithmeticPinning.g₂
  ArithmeticPinning.g₃ ArithmeticPinning.g₄ ArithmeticPinning.act₁ ArithmeticPinning.act₃
  ArithmeticPinning.finite

theorem Lengths.ofTits (g : D.geom.outer.TitsData) (g' : D.geom.inner.TitsData)
    (d : D.dual.outer.TitsData) (d' : D.dual.inner.TitsData) : D.Lengths :=
  ⟨g.length,g'.length,d.length,d'.length⟩

/-- Build the direct integral reference using the four absolute sections. -/
def SingleModel.ofTits (g : D.geom.outer.TitsData) (g' : D.geom.inner.TitsData)
    (d : D.dual.outer.TitsData) (d' : D.dual.inner.TitsData)
    (coord : PhaseCoordinates D.w₂) (unit : D.tori.χ₀ coord.period = MonoidHom.id (SeparableClosure F)ˣ)
    (pin : WordPair.PinnedAction D.p D.periods R.D.base)
    (model : WordPair.IntegralChart.BasedModel D.p D.periods R.D.base pin.geo) : D.SingleModel :=
  ⟨coord,unit,Lengths.ofTits D g g' d d',pin,model⟩

end CoveringLevi.MatchedPinning.ArithmeticPinning
end Langlands.Endoscopy.Weighted
