import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetSplitCharacter
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof

/-! # A rational solution to the affine transport equations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {W : Words U} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "Ω" => AlgebraicClosure k
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

attribute [local instance] splitAffineBaseChange affineBaseChange rootsFinite

namespace AffinePosition

private theorem cast_injective {q q' : ℚ}
    (h : ((q : ℝ) : WithTop ℝ) = ((q' : ℝ) : WithTop ℝ)) : q = q' := by
  exact_mod_cast (WithTop.coe_injective h : (q : ℝ) = (q' : ℝ))

private theorem ne_zero {z : K} {q : ℚ} (hz : ν z = ((q : ℝ) : WithTop ℝ)) : z ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at hz
  exact WithTop.coe_ne_top hz.symm

/-- There are finitely many displacement vectors. A Galois element's action
on the finite tuple of root vectors determines its displacement. -/
theorem finite_shift (ht : C.Realizes t) : Finite (Set.range t.shift) := by
  classical
  let S := Set.range t.shift
  have pre : ∀ s : S, ∃ τ : TameOperator k, t.shift τ = s.val := fun s => s.property
  choose τ hτ using pre
  choose σ hσ using fun s => WeightImage.exists_realizer B (τ s)
  have finiteOrbit (a : R) : Finite (MulAction.orbit Gal(K/F) (C.root a)) := by
    have := Subgroup.quotient_finite_of_isOpen _ (isOpen_stabilizer C.G (C.root a))
    exact Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Gal(K/F) (C.root a)).symm
  let image (s : S) (a : R) : MulAction.orbit Gal(K/F) (C.root a) :=
    ⟨σ s • C.root a, σ s, rfl⟩
  apply Finite.of_injective image
  intro s s' h
  apply Subtype.ext
  rw [← hτ, ← hτ]
  funext a
  have he : σ s • C.root a = σ s' • C.root a := congrArg Subtype.val (congrFun h a)
  obtain ⟨x, hx, hx'⟩ := ht.root_multiplier (hσ s) a
  obtain ⟨y, hy, hy'⟩ := ht.root_multiplier (hσ s') a
  rw [hx', hy'] at he
  have hxy := (TransportGeneration.root_smul_eq C (ne_zero hx) he).2
  apply cast_injective
  rw [← hx, ← hy, hxy]

/-- Right translation of a Galois lift acts on displacements by the
permutation of the roots followed by addition of the translating displacement. -/
theorem shift_mul (ht : C.Realizes t) (τ ρ : TameOperator k) :
    (fun a => t.shift ρ (t.index τ a) + t.shift τ a) ∈ Set.range t.shift := by
  obtain ⟨g, hg⟩ := WeightImage.exists_realizer B τ
  obtain ⟨h, hh⟩ := WeightImage.exists_realizer B ρ
  obtain ⟨π, hπ⟩ := WeightImage.exists_realizedBy B (h * g)
  refine ⟨π, funext fun a => ?_⟩
  obtain ⟨x, hx, ex⟩ := ht.root_multiplier hg a
  obtain ⟨y, hy, ey⟩ := ht.root_multiplier hh (t.index τ a)
  obtain ⟨z, hz, ez⟩ := ht.root_multiplier hπ a
  have e : z • C.root (t.index π a) = (h x * y) • C.root (t.index ρ (t.index τ a)) := by
    rw [← ez, mul_smul, ex, coefficient_smul_smul, ey, smul_smul]
  have hxy := (TransportGeneration.root_smul_eq C (ne_zero hz) e).2
  apply cast_injective
  rw [← hz, hxy, AddValuation.map_mul, LocalField.algebraicExtensionAddValuation_invariant,
    hx, hy, Rat.cast_add, WithTop.coe_add, add_comm]

/-- Pull back a displacement along the affine root action of `τ`. -/
def shiftPerm (ht : C.Realizes t) (τ : TameOperator k) : Equiv.Perm (Set.range t.shift) := by
  let S := Set.range t.shift
  have : Finite S := finite_shift ht
  let move (s : S) : S := ⟨fun b => s.val (t.index τ b) + t.shift τ b, by
    obtain ⟨ρ, hρ⟩ := s.property
    rw [← hρ]
    exact shift_mul ht τ ρ⟩
  have hinj : Function.Injective move := by
    intro s s' h
    apply Subtype.ext
    funext b
    obtain ⟨c, rfl⟩ := (t.index τ).surjective b
    exact add_right_cancel (congrFun (congrArg Subtype.val h) c)
  exact Equiv.ofBijective move ⟨hinj, Finite.surjective_of_injective hinj⟩

theorem shiftPerm_apply (ht : C.Realizes t) (τ : TameOperator k)
    (s : Set.range t.shift) (a : R) :
    (shiftPerm ht τ s).val a = s.val (t.index τ a) + t.shift τ a := rfl

/-- Average the distinct displacements. The affine transformations permute the
summands and therefore fix the average. -/
theorem exists_position_of_linear (ht : C.Realizes t)
    (hlin : ∀ τ, ∃ v : ToralPoint D ℚ, ∀ a : R, v (D.datum.root a) = t.shift τ a) :
    ∃ v : ToralPoint D ℚ, t.Position v := by
  classical
  let S := Set.range t.shift
  have : Finite S := finite_shift ht
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨τ₀, -⟩ := WeightImage.exists_realizedBy B 1
  have : Nonempty S := ⟨⟨t.shift τ₀, τ₀, rfl⟩⟩
  have hn : (Fintype.card S : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have pre : ∀ s : S, ∃ v : ToralPoint D ℚ, ∀ a : R, v (D.datum.root a) = s.val a := by
    rintro ⟨_, ρ, rfl⟩
    exact hlin ρ
  choose v hv using pre
  refine ⟨(Fintype.card S : ℚ)⁻¹ • ∑ s, v s, fun τ a => ?_⟩
  have hsum : (∑ s : S, (s.val (t.index τ a) + t.shift τ a)) = ∑ s : S, s.val a :=
    Fintype.sum_equiv (shiftPerm ht τ) _ _ fun s => (shiftPerm_apply ht τ s a).symm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, hv, smul_eq_mul]
  rw [← hsum, mul_add, inv_mul_cancel_left₀ hn]

private theorem int_unit (P : TameGrading B) {n : ℤ} (hn : (n : Ω) ≠ 0) : ν (n : K) = 0 := by
  let x : P.graded.piece 0 := n • ⟨1, LiftGrade.one_mem_piece P⟩
  have hx : P.graded.reduce 0 x ≠ 0 := by
    rw [show x = n • (⟨1, LiftGrade.one_mem_piece P⟩ : P.graded.piece 0) from rfl,
      map_zsmul, LiftGrade.reduce_one, zsmul_eq_mul, mul_one]
    exact hn
  have he := FixesRational.addValuation_eq_zero_of_reduce (P := P) hx
  simpa [x, AddSubgroup.coe_zsmul, zsmul_eq_mul] using he

/-- The integral bracket coefficient has nonzero residue, by the comparison
with the bracket of a chart in the residue characteristic. -/
private theorem root_bracket {S : SplitChart R k} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (hs : S.NormalizedBy W)
    {a b d : R} (hd : D.datum.root d = D.datum.root a + D.datum.root b) :
    ∃ n : ℤ, (n : Ω) ≠ 0 ∧ ⁅C.root a, C.root b⁆ = n • C.root d := by
  obtain ⟨n, h, h'⟩ := exists_bracket_normalized hp hr hw hs hd
  refine ⟨n, ?_, h⟩
  intro hn
  apply S.raw_lie_ne_zero (five_le_of_good hp hr hd) _ hd
  · apply S.lie_raw_of_root
    rw [h', ← Int.cast_smul_eq_zsmul Ω, hn, zero_smul, map_zero]
  · intro a' b' hb
    obtain ⟨q, -, hq, -, ht⟩ := exists_bracket_normalized_opposite hp hr hw hs hb
    refine ⟨q, hq, S.lie_raw_of_root ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
    exact ht

/-- For a bracket given by a unit times a vector in both charts of the
Galois action, the valuation of that vector's multiplier is the sum of the
valuations on the inputs. -/
private theorem bracket_val (ht : C.Realizes t) {τ : TameOperator k} {σ : Gal(K/F)}
    (hσ : τ.RealizedBy B σ) {a b : R} {X Y : Additive (lieKernel C.G K)} (hY : Y ≠ 0)
    {n n' : ℤ} (hn : (n : Ω) ≠ 0) (hn' : (n' : Ω) ≠ 0)
    (h : ⁅C.root a, C.root b⁆ = n • X)
    (h' : ⁅C.root (t.index τ a), C.root (t.index τ b)⁆ = n' • Y)
    {z : K} (hz : σ • X = z • Y) :
    ν z = (((t.shift τ a + t.shift τ b : ℚ) : ℝ) : WithTop ℝ) := by
  obtain ⟨x, hx, ex⟩ := ht.root_multiplier hσ a
  obtain ⟨y, hy, ey⟩ := ht.root_multiplier hσ b
  have he : ((n : K) * z) • Y = (x * y * n') • Y := by
    have h1 : σ • ⁅C.root a, C.root b⁆ = ⁅σ • C.root a, σ • C.root b⁆ :=
      Lie.lieKernelMapLinear_lie _ _ _
    have h2 : σ • (n • X) = n • σ • X := map_zsmul (lieKernelMapLinear C.G σ.toAlgHom) n _
    rw [h, ex, ey, smul_lie, lie_smul, h', h2, hz] at h1
    rw [mul_smul, mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact h1
  have hh := congrArg ν (smul_left_injective K hY he)
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul,
    int_unit P hn, int_unit P hn', zero_add, add_zero, hx, hy] at hh
  rw [hh, Rat.cast_add, WithTop.coe_add]

/-- Root sums and opposite roots give all the required relations for extension
from the roots of the chart to the full character lattice. -/
theorem linear_shift (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) (τ : TameOperator k) :
    ∃ v : ToralPoint D ℚ, ∀ a : R, v (D.datum.root a) = t.shift τ a := by
  obtain ⟨S, hs, -, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hw
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  have hneg (a b : R) (hb : D.datum.root b = -D.datum.root a) :
      t.shift τ b = -t.shift τ a := by
    have hb' : D.datum.root (t.index τ b) = -D.datum.root (t.index τ a) := by
      rw [← t.root, ← t.root, hb, map_neg]
    obtain ⟨n, -, hn, h, -⟩ := exists_bracket_normalized_opposite hp hr hw hs hb
    obtain ⟨n', -, hn', h', -⟩ := exists_bracket_normalized_opposite hp hr hw hs hb'
    have he : σ • C.expand (toralCoroot K a, 0) =
        (1 : K) • C.expand (toralCoroot K (t.index τ a), 0) := by
      rw [one_smul, ht.tangent τ σ hσ, ht.changePoint_toralCoroot τ σ a]
    have hv := bracket_val ht hσ (C.expand_toralCoroot_ne_zero (two_ne_zero_sep A hp hr a) _)
      hn hn' h h' he
    have h0 : 0 = t.shift τ a + t.shift τ b := by
      apply cast_injective
      rw [← hv, AddValuation.map_one, Rat.cast_zero, WithTop.coe_zero]
    linarith
  have hadd (a b d : R) (hd : D.datum.root d = D.datum.root a + D.datum.root b) :
      t.shift τ d = t.shift τ a + t.shift τ b := by
    have hd' : D.datum.root (t.index τ d) =
        D.datum.root (t.index τ a) + D.datum.root (t.index τ b) := by
      rw [← t.root, ← t.root, ← t.root, hd, map_add]
    obtain ⟨n, hn, h⟩ := root_bracket hp hr hw hs hd
    obtain ⟨n', hn', h'⟩ := root_bracket hp hr hw hs hd'
    obtain ⟨z, hz, ez⟩ := ht.root_multiplier hσ d
    exact cast_injective (hz.symm.trans (bracket_val ht hσ (C.root_ne_zero _) hn hn' h h' ez))
  let p := C.p.toSplitPinning
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_root_eq p.rootDatum p.base
    (fun j => t.shift τ (C.L.index j))
    (fun j => by
      apply hneg
      apply C.L.weight.injective
      rw [map_neg, C.L.root, C.L.root, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self])
    (fun i j l hl => by
      apply hadd
      apply C.L.weight.injective
      rw [map_add, C.L.root, C.L.root, C.L.root]
      exact hl)
  refine ⟨ψ.toIntLinearMap.comp C.L.weight.toLinearMap, fun a => ?_⟩
  obtain ⟨j, rfl⟩ := C.L.index.surjective a
  change ψ (C.L.weight (D.datum.root (C.L.index j))) = _
  rw [C.L.root]
  exact hψ j

end AffinePosition

/-- A normalized chart realizing a transport supplies a rational point fixed
by its affine root equations. Maximality of the split apartment is unnecessary. -/
theorem Chart.Realizes.exists_position (ht : C.Realizes t)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) : ∃ v : ToralPoint D ℚ, t.Position v :=
  AffinePosition.exists_position_of_linear ht (AffinePosition.linear_shift hp hr hw ht)

end Langlands.Endoscopy.Weighted.Facet
