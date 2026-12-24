import Langlands.Endoscopy.Weighted.DiagramSignedModel
import Langlands.Endoscopy.Weighted.DiagramPinnedArgument

/-! # Transporting the geometric inversion product to the common roots -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits


namespace PinnedArgument

/-- Numerical data at a positive root, prior to evaluating the semisimple point. -/
structure Row where
  multiple : Prop
  scale : ℕ
  scale_pos : 0 < scale
  adjustment : ℕ
  adjustment_pos : 0 < adjustment

namespace Row
variable {E : Type*} [Field E] [CharZero E] (e : Row) (z : Eˣ)

theorem ne_zero : parameter e.multiple (z : E) e.scale e.adjustment ≠ 0 := by
  have hl : (e.scale : E) ≠ 0 := by exact_mod_cast e.scale_pos.ne'
  have hc : (e.adjustment : E) ≠ 0 := by exact_mod_cast e.adjustment_pos.ne'
  unfold parameter
  split
  · apply mul_ne_zero (pow_ne_zero _ hc)
    split
    · exact div_ne_zero (pow_ne_zero _ hl) two_ne_zero
    · rename_i hp
      split
      · exact neg_ne_zero.mpr hl
      · rename_i hn
        exact div_ne_zero (pow_ne_zero _ (difference_ne _ z.ne_zero (not_or.mpr ⟨hp,hn⟩)))
          (fun he => hn (eq_neg_of_add_eq_zero_left he))
  · split
    · exact hl
    · exact sub_ne_zero.mpr (by assumption)

/-- The common coroot carries the exponent already, so adjust its argument
by the same sign to recover the original norm coroot. -/
def argument : Eˣ :=
  Units.mk0 _ (e.ne_zero z) ^ exponent e.multiple

theorem argument_pow : (e.argument z ^ exponent e.multiple : Eˣ) = Units.mk0 _ (e.ne_zero z) := by
  by_cases h : e.multiple <;> simp [argument,exponent,h]

end Row
end PinnedArgument

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

theorem product_selected {T₀ : Type*} [CommMonoid T₀] (hi : q.Isolated b) (f : R.Place Ω → T₀)
    (σ : Gal(Ω/F)) : (∏ k ∈ b.inversions σ, f k) =
      ∏ i : q.Selected b, if b.Inverts σ (q.allPlace b i.val) then f (q.allPlace b i.val) else 1 := by
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun i _ => q.allPlace b i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Subtype.ext (q.allPlace_injective b h)
  · intro k hk
    have he := (Finset.mem_filter.mp hk).2
    have hg : q.InGauge b k := by
      intro h
      unfold DiagramRootChart.CorootSystem.Inverts at he
      rw [dite_eq_left h] at he
      exact he.1
    obtain ⟨i,rfl⟩ := q.exists_allPlace b hg
    exact ⟨⟨i,q.retained_of_inverts b hi he⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

theorem onCopy_coroot (k : R.Place Ω) (v : Ωˣ) :
    q.onCopy b k (q.rawCoroot b k v) = b.coroot k v := by
  simp only [onCopy,copy,rawCoroot,DiagramRootChart.CorootSystem.coroot]
  split
  · rfl
  · rename_i h
    by_cases he : k.2 ∈ b.positive k.1 h <;> simp [he]

open PinnedArgument

def numericalRow (ε : rationalPoints S.toGrp) (i : R.Index) : Row where
  multiple := (R.orbit i).Multipliable
  scale := (R.orbit i).scale (R.value ε i)
  scale_pos := (R.orbit i).scale_pos _
  adjustment := q.adjustment i
  adjustment_pos := by unfold adjustment; split <;> decide

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}

namespace Placement
variable {q b n r u} (Dg : q.Placement b n r u (L := L) (c := c) (c' := c'))

abbrev idx := q.rootIndex b a Dg.ha Dg.hb

theorem map_product (t : a.Pos → Ωˣ) (x : R.Place Ω → Ωˣ)
    (hx : ∀ i : q.Selected b, t (Dg.idx i) ^ n (q.allPlace b i.val).1 = x (q.allPlace b i.val))
    (w : W) : Dg.g.f₀ (b.product x (p w)) = c.coordinates.inversion (Dg.i w) t := by
  rw [DiagramRootChart.CorootSystem.product,map_prod,q.product_selected b Dg.hi]
  change _ = ∏ i : a.Pos, if a.orientation.signs.neg (Dg.i w) i then c.coordinates.coroot i (t i) else 1
  rw [← Equiv.prod_comp Dg.idx]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [show a.orientation.signs.neg (Dg.i w) (Dg.idx i) = true ↔ _ from
    q.rootIndex_neg b a Dg.ha Dg.hb _ _ (Dg.act w) i]
  split
  · have he : Dg.g.f₀ ((q.allGeom b n r).coroot i.val (t (Dg.idx i))) =
        c.coordinates.coroot (Dg.idx i) (t (Dg.idx i)) := Dg.forward.coroot i _
    rw [← he,q.geom_coroot_apply,← map_zpow,hx,q.onCopy_coroot]
  · rfl

variable (ε : rationalPoints S.toGrp)

def rows (j : a.Pos) := q.numericalRow ε (q.allPlace b (Dg.idx.symm j).val).1

theorem positive_value (v : V) (hv : r.HasValues ε v) (i : q.Selected b) :
    c.coordinates.root (Dg.idx i) (Dg.g.f₁ v) = q.positiveNorm b ε (q.allPlace b i.val) := by
  have he : (q.allGeom b n r).root i.val v = c.coordinates.root (Dg.idx i) (Dg.g.f₁ v) :=
    Dg.forward.root i v
  rw [← he,q.geom_root_apply]
  have h : r.eval (q.allPlace b i.val) v = Units.map (q.allPlace b i.val).2.toMonoidHom
      (normUnit R ε (q.allPlace b i.val).1) := Units.ext (hv _)
  rw [h]
  rfl

variable [CharZero K] [CharZero Ω]
  (D₀ : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))

/-- A fixed vector of common root arguments for a semisimple point. -/
def arguments (c : a.orientation.Evaluation δ Z) (e : a.Pos → Row) (v : N) (i : a.Pos) :=
  (e i).argument (c.coordinates.root i v)

theorem map_combined (ha : q.AdaptedData ε) (v : V) (hv : r.HasValues ε v) (w : W) :
    D₀.g.f₀ (b.product (q.combinedData b ε) (p w)) =
      c.coordinates.inversion (D₀.i w) (arguments c (D₀.rows ε) (D₀.g.f₁ v)) := by
  apply D₀.map_product
  intro i
  rw [arguments,D₀.positive_value ε v hv,rows,Equiv.symm_apply_apply]
  let k := q.allPlace b i.val
  change (q.numericalRow ε k.1).argument (q.positiveNorm b ε k) ^
    exponent (q.numericalRow ε k.1).multiple = q.combinedData b ε k
  rw [Row.argument_pow]
  apply Units.ext
  exact (q.combinedData_val b ε ha k).symm

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
