import Langlands.Endoscopy.Weighted.FacetGradeKernelVolumeReduction
import Langlands.Endoscopy.Weighted.FacetFixerSteps
import Langlands.Endoscopy.Weighted.FacetPullbackProof
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof
import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # Constancy of the product of the two depth-zero lattice masses -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

namespace LatticeMass

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v x y : ToralPoint D ℚ}

local notation "Ω" => AlgebraicClosure k

/-- The root part of the grade at `v` supported where the cut increases from `x` to `y`. -/
def rising (t : Transport R k) (v x y : ToralPoint D ℚ) : AddSubgroup (t.grade v 0) where
  carrier := {z | z.val.1 = 0 ∧ ∀ a : R, rootDepth y 0 a ≤ rootDepth x 0 a → z.val.2 a = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    exact ⟨show z.val.1 + w.val.1 = 0 by rw [hz, hw, add_zero], fun a ha =>
      show z.val.2 a + w.val.2 a = 0 by rw [hz' a ha, hw' a ha, add_zero]⟩
  neg_mem' := by
    rintro z ⟨hz, hz'⟩
    exact ⟨show -z.val.1 = 0 by rw [hz, neg_zero], fun a ha =>
      show -z.val.2 a = 0 by rw [hz' a ha, neg_zero]⟩

/-- Projection onto increasing cuts. The two position equations make the support stable. -/
def project (hx : t.Position x) (hy : t.Position y) (v : ToralPoint D ℚ) :
    t.grade v 0 →+ rising t v x y where
  toFun z := ⟨⟨(0, fun a => if rootDepth x 0 a < rootDepth y 0 a then z.val.2 a else 0), by
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
    · intro a ha
      simp [z.property.2.1 a ha]
    · intro τ χ
      simp
    · intro τ a
      simp only [hx.rootDepth_index 0 τ a, hy.rootDepth_index 0 τ a, add_lt_add_iff_right]
      split
      · exact z.property.2.2.2 τ a
      · simp⟩, ⟨rfl, fun a ha => ite_eq_right (not_lt.mpr ha)⟩⟩
  map_zero' := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun a => ?_)))
    simp
  map_add' z w := by
    refine Subtype.ext (Subtype.ext (Prod.ext (zero_add _).symm (funext fun a => ?_)))
    change (if rootDepth x 0 a < rootDepth y 0 a then z.val.2 a + w.val.2 a else 0) =
      (if rootDepth x 0 a < rootDepth y 0 a then z.val.2 a else 0) +
      (if rootDepth x 0 a < rootDepth y 0 a then w.val.2 a else 0)
    split <;> simp

variable (hx : t.Position x) (hy : t.Position y)

theorem project_surjective : Function.Surjective (project hx hy v) := by
  intro z
  refine ⟨z.val, Subtype.ext (Subtype.ext (Prod.ext z.property.1.symm (funext fun a => ?_)))⟩
  change (if rootDepth x 0 a < rootDepth y 0 a then z.val.val.2 a else 0) = z.val.val.2 a
  split
  · rfl
  · next h => exact (z.property.2 a (le_of_not_gt h)).symm

theorem project_eq_zero (z : t.grade v 0) : project hx hy v z = 0 ↔
    ∀ a : R, rootDepth x 0 a < rootDepth y 0 a → z.val.2 a = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, Prod.ext_iff, funext_iff]
  refine (and_iff_right ?_).trans ?_
  · rfl
  apply forall_congr'
  intro a
  change (if rootDepth x 0 a < rootDepth y 0 a then z.val.2 a else 0) = 0 ↔ _
  by_cases h : rootDepth x 0 a < rootDepth y 0 a <;> simp [h]

variable [Finite k]

private theorem multiplier_neg (τ : TameOperator k) (d : ℚ) :
    τ.multiplier d * τ.multiplier (-d) = 1 := by
  by_cases h : ringChar k ∣ d.den
  · simp [TameOperator.multiplier, h]
  · have h' : ¬ ringChar k ∣ (-d).den := by rwa [Rat.neg_den]
    rw [← TransportGeneration.multiplier_add τ h h', add_neg_cancel,
      TameOperator.multiplier_zero']

/-- Inversion intertwines the two scalar actions, including at a zero coordinate. -/
private theorem reciprocal (τ : TameOperator k) (d : ℚ) (p q : Ωˣ) (n m : ℤ)
    (h : (n : Ω) = (p : Ω) * q * m) (z : Ω) :
    ((m : Ω) * ((q : Ω) * τ.onGrade (-d) z))⁻¹ =
      (p : Ω) * τ.onGrade d ((n : Ω) * z)⁻¹ := by
  change ((m : Ω) * ((q : Ω) * (τ.multiplier (-d) * τ.gamma z)))⁻¹ =
    (p : Ω) * (τ.multiplier d * τ.gamma ((n : Ω) * z)⁻¹)
  have he : (n : Ω) * τ.gamma z = ((p : Ω) * τ.multiplier d) *
      ((m : Ω) * ((q : Ω) * (τ.multiplier (-d) * τ.gamma z))) := by
    rw [h]
    linear_combination -((p : Ω) * q * m * τ.gamma z) * multiplier_neg τ d
  have hp := mul_ne_zero (Units.ne_zero p) (TameOperator.multiplier_ne_zero' τ d)
  rw [map_inv₀, map_mul, map_intCast, he, ← mul_assoc (p : Ω),
    mul_inv ((p : Ω) * τ.multiplier d), ← mul_assoc ((p : Ω) * τ.multiplier d),
    mul_inv_cancel₀ hp, one_mul]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {w : Words W} {N e : ℕ}

/-- The structure constants of opposite pairs give an injection of the increasing part
into the decreasing part by taking reciprocals on opposite root lines. -/
theorem card_rising_le (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (ht : C.Realizes t) (hv : t.Position v) (x y : ToralPoint D ℚ) :
    Nat.card (rising t v x y) ≤ Nat.card (rising t v y x) := by
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hw
  choose b hb using C.exists_neg_root
  have hbb (a : R) : b (b a) = a := by
    apply Subtype.ext
    apply D.datum.root.injective
    rw [hb, hb, neg_neg]
  have hi (τ : TameOperator k) (a : R) : b (t.index τ a) = t.index τ (b a) := by
    apply Subtype.ext
    apply D.datum.root.injective
    rw [hb, ← t.root, ← t.root, hb, map_neg]
  have hd (u : ToralPoint D ℚ) (a : R) : rootDepth u 0 (b a) = -rootDepth u 0 a := by
    simp [rootDepth, hb]
  choose n _hnK hn hbr _hbrS using fun a => exists_bracket_normalized_opposite hp hr hw hS (hb a)
  have hc (τ : TameOperator k) (a : R) :
      (n a : Ω) = (t.residue τ a : Ω) * t.residue τ (b a) * n (t.index τ a) := by
    apply ht.residue_opposite hv τ (hb a) (two_ne_zero_sep A hp hr a) (hbr a)
    simpa only [hi] using hbr (t.index τ a)
  let φ : rising t v x y → rising t v y x := fun z =>
    ⟨⟨(0, fun a => ((n a : Ω) * z.val.val.2 (b a))⁻¹), by
      refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
      · intro a ha
        have hba : ringChar k ∣ (rootDepth v 0 (b a)).den := by rwa [hd, Rat.neg_den]
        simp [z.val.property.2.1 (b a) hba]
      · intro τ χ
        simp
      · intro τ a
        simp only [hi, z.val.property.2.2.2 τ (b a), hd]
        exact reciprocal τ _ _ _ _ _ (hc τ a) _⟩, by
      refine ⟨rfl, fun a ha => ?_⟩
      have hba : rootDepth y 0 (b a) ≤ rootDepth x 0 (b a) := by
        rw [hd, hd, neg_le_neg_iff]
        exact ha
      simp [z.property.2 (b a) hba]⟩
  have : Finite (t.grade v 0) := finiteGrade t v 0
  apply Nat.card_le_card_of_injective φ
  intro z z' h
  refine Subtype.ext (Subtype.ext (Prod.ext (z.property.1.trans z'.property.1.symm) ?_))
  funext a
  have he := congrArg (fun w : rising t v y x => w.val.val.2 (b a)) h
  change ((n (b a) : Ω) * z.val.val.2 (b (b a)))⁻¹ =
    ((n (b a) : Ω) * z'.val.val.2 (b (b a)))⁻¹ at he
  rw [hbb, inv_inj] at he
  exact mul_left_cancel₀ (hn (b a)) he

omit [Finite k] in
private theorem mem_reverse (hv : t.Position v) (hx : t.Position x) (z : t.grade v 0) :
    z ∈ rising t v x v ↔ z ∈ t.allowed x 0 v 0 ∧ t.project x 0 v 0 hx hv z = 0 := by
  have hz : t.project x 0 v 0 hx hv 0 = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · simp [Transport.project]
    · funext a
      simp [Transport.project]
  rw [← hz, Transport.project_eq_iff hx hv]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨fun _ => h, fun a ha => h' a ha.le⟩, fun _ => h, fun a ha => h' a ha.le⟩
  · rintro ⟨⟨-, hlt⟩, h, he⟩
    refine ⟨h rfl, fun a ha => ?_⟩
    rcases ha.eq_or_lt with heq | hlt'
    · exact he a heq
    · exact hlt a hlt'

/-- Restrict a surjection to the inverse image of a subgroup to compute a second index. -/
private theorem restricted_measure {V Q : Type*} [AddCommGroup V] [AddCommGroup Q]
    [Finite Q] [MeasurableSpace V] [MeasurableAdd V] (m : Measure V) [m.IsAddLeftInvariant]
    {L M S : AddSubgroup V} (hML : M ≤ L) (hSL : S ≤ L) (hS : MeasurableSet (S : Set V))
    (ρ : L →+ Q) (hρ : Function.Surjective ρ) (hker : ∀ X : L, ρ X = 0 ↔ X.val ∈ S)
    (H : AddSubgroup Q) (hH : ∀ X : L, ρ X ∈ H ↔ X.val ∈ M) :
    m (M : Set V) = Nat.card H * m (S : Set V) := by
  have hSM : S ≤ M := by
    intro X hX
    let Y : L := ⟨X, hSL hX⟩
    exact (hH Y).mp (by rw [(hker Y).mpr hX]; exact H.zero_mem)
  let j := AddSubgroup.inclusion hML
  let π : M →+ H := (ρ.comp j).codRestrict H fun X => (hH (j X)).mpr X.property
  apply measure_eq_card_mul_of_surjective m M S hSM hS π
  · intro z
    obtain ⟨X, hX⟩ := hρ z.val
    have hXM : X.val ∈ M := (hH X).mp (by rw [hX]; exact z.property)
    exact ⟨⟨X.val, hXM⟩, Subtype.ext hX⟩
  · intro X
    exact Subtype.ext_iff.trans (hker (j X))

/-- An endpoint `v` in the closure of the cell at `x` has the same mass product as `x`. -/
theorem product_of_closure (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy w) (ht : C.Realizes t)
    (hv : t.Position v) (hx : t.Position x) (f : C.Coordinates) (hg : f.Gridded e)
    (hc : CellClosure (cuts R) e (x, 0) (v, 0))
    (m : Measure (RationalLie.Space C.G)) [m.IsAddHaarMeasure] :
    m.real (f.lattice v 0 : Set (RationalLie.Space C.G)) *
        m.real (f.strict v 0 : Set (RationalLie.Space C.G)) =
      m.real (f.lattice x 0 : Set (RationalLie.Space C.G)) *
        m.real (f.strict x 0 : Set (RationalLie.Space C.G)) := by
  have : ContinuousAdd (RationalLie.Space C.G) := ModuleTopology.continuousAdd F _
  have : BorelSpace (RationalLie.Space C.G) := ⟨rfl⟩
  have : Finite (t.grade v 0) := finiteGrade t v 0
  have hv' := ht.leading_range 0 hv f
  have hx' := ht.leading_range 0 hx f
  let ρ := f.reduce v 0 t hv'.le
  obtain ⟨hle, hmem, hproj⟩ := hg.closureAt hx hv hx'.le hv'.le hc
  have hL := measure_eq_card_mul_of_surjective m (f.lattice v 0) (f.lattice x 0) hle
    (latticeTopology f x 0).1.measurableSet ((project hv hx v).comp ρ)
    ((project_surjective hv hx).comp (f.reduce_surjective v 0 t hv')) (by
      intro X
      rw [AddMonoidHom.comp_apply, project_eq_zero, ← hmem X]
      exact (and_iff_right (fun h => (lt_irrefl (0 : ℚ) h).elim)).symm)
  have hS := restricted_measure m ((f.strict_le x 0).trans hle) (f.strict_le v 0)
    (latticeTopology f v 0).2.2.1.measurableSet ρ (f.reduce_surjective v 0 t hv')
    (f.reduce_zero_iff v 0 t hv'.le) (rising t v x v) (by
      intro X
      rw [mem_reverse hv hx]
      constructor
      · rintro ⟨hm, hz⟩
        let Y : f.lattice x 0 := ⟨X.val, (hmem X).mp hm⟩
        exact (f.reduce_zero_iff x 0 t hx'.le Y).mp ((hproj Y).symm.trans hz)
      · intro hs
        let Y : f.lattice x 0 := ⟨X.val, f.strict_le x 0 hs⟩
        exact ⟨(hmem X).mpr Y.property, (hproj Y).trans ((f.reduce_zero_iff x 0 t hx'.le Y).mpr hs)⟩)
  have hcard := le_antisymm (card_rising_le hp hr hw ht hv v x) (card_rising_le hp hr hw ht hv x v)
  simp only [Measure.real, hL, hS, hcard, ENNReal.toReal_mul]
  rw [mul_assoc, mul_left_comm]

/-- No comparison with the zero wall changes strict sign inside the step. -/
private theorem midpoint_closure (h : NoCrossing R e x y) :
    CellClosure (cuts R) e (((1 / 2 : ℚ) • (x + y)), 0) (x, 0) := by
  have hz : OnGrid e 0 := ⟨0, by simp⟩
  rintro (_ | a)
  · exact CutClosure.refl _ _
  intro q hq
  simp only [cuts_some, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  constructor
  · intro hq'
    by_contra! hh
    have hxy := h none (some a) 0 q hz hq (by simp only [coordShift]; linarith)
    simp only [coordShift] at hxy
    linarith
  · intro hq'
    by_contra! hh
    have hxy := h (some a) none q 0 hq hz (by simp only [coordShift]; linarith)
    simp only [coordShift] at hxy
    linarith

omit [Finite k] in
private theorem midpoint_position (hx : t.Position x) (hy : t.Position y) :
    t.Position ((1 / 2 : ℚ) • (x + y)) := by
  intro τ a
  simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  linarith [hx τ a, hy τ a]

end LatticeMass

open LatticeMass in
/-- The product of the weak and strict depth-zero lattice masses is position independent. -/
theorem latticeMassProduct : LatticeMassProductStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t z z' N hp hr hw ht hz hz' f m _
  obtain ⟨e, he, -, -, hg⟩ := denominatorStatement ht f
  obtain ⟨n, p, h₀, h₁, hpos, hstep⟩ := NoCrossing.subdivide he hz hz'
  let mass (v : ToralPoint D ℚ) := m.real (f.lattice v 0 : Set (RationalLie.Space C.G)) *
    m.real (f.strict v 0 : Set (RationalLie.Space C.G))
  have h (l : ℕ) : mass z = mass (p l) := by
    induction l with
    | zero => rw [h₀]
    | succ l ih =>
      have hmid := midpoint_position (hpos l) (hpos (l+1))
      have hc := midpoint_closure (hstep l).symm
      rw [add_comm (p (l+1)) (p l)] at hc
      exact ih.trans ((product_of_closure hp hr hw ht (hpos l) hmid f hg
        (midpoint_closure (hstep l)) m).trans
          (product_of_closure hp hr hw ht (hpos (l+1)) hmid f hg hc m).symm)
  have hfinal := h n
  rw [h₁] at hfinal
  exact hfinal

end Langlands.Endoscopy.Weighted.Facet
