import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPositions
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphDensity

/-! # Comparison by graded character positions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean RealSwapGamma Filter
open scoped _root_.Topology NNReal

namespace Wall

/-- An affine argument, with either a real sign or an absolute angular weight. -/
structure Position where
  type : Fin 2 ⊕ ℕ
  slope : ℂ
  offset : ℂ

namespace Position

def value (p : Position) (z : ℂ) : ℂ :=
  match p.type with
  | .inl e => realPair e (p.slope * z + p.offset)
  | .inr k => inducedPair k (p.slope * z + p.offset)

def product (xs : List Position) (z : ℂ) : ℂ := (xs.map fun p => p.value z).prod

theorem product_append (xs ys : List Position) (z : ℂ) :
    product (xs ++ ys) z = product xs z * product ys z := by simp [product]

def sign (a s : ℂ) (x : Fin 2 × ℂ) : Position := ⟨.inl x.1, a, s + x.2⟩

def angular (a s : ℂ) (d : ComplexCharacterData) : Position :=
  ⟨.inr d.weight.natAbs, a, s + d.exponent⟩

def direct (a s : ℂ) : RealBlock → Position
  | .character d => sign a s (d.parity, d.exponent)
  | .induced d => angular a s d

private theorem product_sign (a s z : ℂ) (xs : List (Fin 2 × ℂ)) :
    product (xs.map (sign a s)) z = positionDensity xs (a * z + s) := by
  simp [product, sign, value, positionDensity, Function.comp_def, add_assoc]

private theorem product_direct (a s z : ℂ) (X : RealBlocks) :
    product (X.blocks.map (direct a s)) z = X.density 1 (a * z + s) := by
  simp only [product, List.map_map, RealBlocks.density]
  simp only [Units.val_one, abs_one, Complex.ofReal_one, inv_one, one_pow, one_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro b _
  cases b <;> simp [direct, value, sign, angular, realBlockDensity, add_assoc]

private theorem product_angular (a s z : ℂ) (X : ComplexBlocks) :
    product (X.blocks.map (angular a s)) z = X.density 1 (a * z + s) := by
  simp [product, value, angular, ComplexBlocks.density, Function.comp_def, add_assoc]

/-- Expansion of one graded term at the standard character. Real induced blocks may
be kept as angular factors, split into two signs, or treated through a tensor presentation. -/
inductive Term (a s : ℂ) : WallBlock → List Position → Prop where
  | direct (X : RealBlocks) {c : ℝ≥0} {hc : 0 < c} :
      Term a s (.real 1 c hc X) (X.blocks.map (Position.direct a s))
  | complex (X : ComplexBlocks) {c : ℝ≥0} {hc : 0 < c} :
      Term a s (.complex 1 c hc X) (X.blocks.map (angular a s))
  | split {X : RealBlocks} {xs} {c : ℝ≥0} {hc : 0 < c} (h : RealPositionList X.blocks xs) :
      Term a s (.real 1 c hc X) (xs.map (sign a s))
  | tensor {X Y : RealBlocks} {xs ys} {c : ℝ≥0} {hc : 0 < c}
      (hx : RealPositionList X.blocks xs) (hy : RealPositionList Y.blocks ys) :
      Term a s (.real 1 c hc (X.pair Y)) ((positionPairs xs ys).map (sign a s))

theorem Term.density {a s : ℂ} {b : WallBlock} {ps} (h : Term a s b ps) (ha : a ≠ 0) (t : ℂ) :
    product ps =ᶠ[𝓝[≠] t] fun z => b.density (a * z + s) := by
  cases h with
  | direct X => exact Eventually.of_forall fun z => product_direct a s z X
  | complex X => exact Eventually.of_forall fun z => product_angular a s z X
  | split hx =>
    filter_upwards [(shift_punctured a s ha t).eventually (hx.density _)] with z hz
    rw [product_sign, hz]
    simp [blockDensity, WallBlock.density, RealBlocks.density]
  | tensor hx hy =>
    filter_upwards [(shift_punctured a s ha t).eventually (hx.tensor hy _)] with z hz
    rw [product_sign, hz]
    simp [blockDensity, WallBlock.density, RealBlocks.density, RealBlocks.pair]

/-- An expansion on the affine line `a * z + s`, allowing arbitrary order. -/
inductive Expansion (a s : ℂ) : WallSpectrum → List Position → Prop where
  | nil : Expansion a s ⟨[]⟩ []
  | cons {b ps D qs} (n : ℕ+) (h : Term (n.val * a) (n.val * s) b ps)
      (hs : Expansion a s D qs) : Expansion a s ⟨(n,b) :: D.terms⟩ (ps ++ qs)
  | perm {D ps qs} (h : Expansion a s D ps) (he : ps.Perm qs) : Expansion a s D qs

theorem Expansion.density {a s : ℂ} {D : WallSpectrum} {ps} (h : Expansion a s D ps)
    (ha : a ≠ 0) (t : ℂ) : product ps =ᶠ[𝓝[≠] t] fun z => D.density (a * z + s) := by
  induction h with
  | nil => exact EventuallyEq.rfl
  | cons n h _ ih =>
    filter_upwards [h.density (mul_ne_zero (Nat.cast_ne_zero.mpr n.pos.ne') ha) t, ih] with z hz he
    rw [product_append, hz, he, WallSpectrum.density_cons, mul_add, mul_assoc]
  | perm _ he ih =>
    filter_upwards [ih] with z hz
    exact (List.Perm.prod_eq (he.map (fun p : Position => p.value z))).symm.trans hz

theorem product_flatMap {ι : Type*} (s : Finset ι) (ps : ι → List Position) (z : ℂ) :
    product (s.toList.flatMap ps) z = ∏ i ∈ s, product (ps i) z := by
  rw [← Finset.prod_map_toList]
  induction s.toList with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, product_append, ih, List.map_cons, List.prod_cons]

end Position
end Wall

open Wall WeylLift WeylLift.CompactLabel Module Langlands.LinearLieGroup _root_.MeasureTheory

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q} {A : ParabolicPair P.zeroLevi}
  {E : RootSpectrum (P.refinement A)} {x : A.ComplexDual} {H : P.splitPart} {D : WallSpectrum}

/-- Match the fine root characters after restriction to the wall with the expanded
graded characters of `D`, keeping multiplicities. -/
def RootSpectrum.MatchesPositions (E : RootSpectrum (P.refinement A)) (w : WeylLift P Q)
    (x : A.ComplexDual) (H : P.splitPart) (D : WallSpectrum) : Prop :=
  ∃ ps : Dual ℝ (P.refinement A).splitPart → List Position,
    (∀ γ ∈ w.refinedDirections A, ∃ a : ℝ, a ≠ 0 ∧ ∃ X : A.splitPart,
      E.axis γ = P.refinementSplitEquiv A (X, a • H) ∧
      Position.Expansion a (x X) (E.blocks γ) (ps γ)) ∧
    Position.Expansion 1 0 D ((w.refinedDirections A).toList.flatMap ps)

theorem RootSpectrum.MatchesPositions.density (h : E.MatchesPositions w x H D) (hH : H ≠ 0) :
    E.relativeDensity w x H =ᶠ[𝓝[≠] 0] D.density := by
  obtain ⟨ps, hs, hD⟩ := h
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ γ ∈ w.refinedDirections A,
      (E.blocks γ).density (P.parabolicRefinementParameter A x (P.wallLine H 0 z) (E.axis γ)) =
        Position.product (ps γ) z := by
    apply (eventually_all_finset _).mpr
    intro γ hγ
    obtain ⟨a, ha, X, he, hx⟩ := hs γ hγ
    filter_upwards [hx.density (Complex.ofReal_ne_zero.mpr ha) 0] with z hz
    have hline : P.wallLine H 0 z H = z := P.wallLine_rightInverse hH 0 z
    rw [he, P.parabolicRefinementParameter_apply, map_smul, hline, Complex.real_smul, add_comm, hz]
  filter_upwards [hall, hD.density one_ne_zero 0] with z hz he
  rw [one_mul, add_zero, Position.product_flatMap] at he
  rw [relativeDensity, Finset.prod_apply, ← he]
  exact Finset.prod_congr rfl hz

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {M : RootBases (P.refinement A)} {k : ℝ≥0} {α : Dual ℝ P.splitPart}

theorem PrincipalGraph.normalize_of_positions
    (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ x))
    (hw : w.rep = 1) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (htu : τ.IsUnitary) (hti : τ.IsIrreducible)
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty)
    (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) (hk : k ≠ 0) (hc : M.CartanPaired)
    (ht : E.TraceAxes) (tests : E.WallTests M k (P.refinementCoefficient A τ))
    (h : E.MatchesPositions w x H D) :
    HasNormalization w σ (M.outer.rootVolume k w w) (M.outer.rootVolume k (unitLift P) w.inverseLift) D H hu := by
  have hH : H ≠ 0 := by
    intro he
    apply hα.1.1
    ext Y
    rw [← hd Y, he, Submodule.coe_zero]
    simp [traceForm]
  exact a.normalize hw hu hi htu hti hα hd hn hl hk hc ht tests (h.density hH)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
