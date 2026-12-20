import Langlands.Endoscopy.Tempered.SplitExponentialStatement
import Langlands.Endoscopy.Tempered.ExponentialProductProof
import Langlands.Endoscopy.Classical.SplitBCParabolic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Restricting the matrix exponential to the split form groups -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise _root_.Matrix
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace Tempered HarmonicAnalysis.UnitConjugation

namespace ExpChart

private theorem lift_chart {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [Nonempty X] [Nonempty Y]
    {i : X → A} {j : Y → A} (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j)
    (e : OpenPartialHomeomorph A A)
    (h : ∀ z ∈ e.source, e z ∈ Set.range j ↔ z ∈ Set.range i) :
    ∃ f : OpenPartialHomeomorph X Y, f.source = i ⁻¹' e.source ∧
      ∀ x ∈ f.source, j (f x) = e (i x) := by
  let f (x : X) := Function.invFun j (e (i x))
  let g (y : Y) := Function.invFun i (e.symm (j y))
  have hf (x : X) (hx : i x ∈ e.source) : j (f x) = e (i x) :=
    Function.invFun_eq ((h _ hx).mpr (Set.mem_range_self x))
  have hg (y : Y) (hy : j y ∈ e.target) : i (g y) = e.symm (j y) := by
    apply Function.invFun_eq
    apply (h _ (e.map_target hy)).mp
    rw [e.right_inv hy]
    exact Set.mem_range_self y
  have hfs (x : X) (hx : i x ∈ e.source) : j (f x) ∈ e.target :=
    (hf x hx).symm ▸ e.map_source hx
  have hgs (y : Y) (hy : j y ∈ e.target) : i (g y) ∈ e.source :=
    (hg y hy).symm ▸ e.map_target hy
  let E : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := i ⁻¹' e.source
    target := j ⁻¹' e.target
    map_source' := fun {x} hx => hfs x hx
    map_target' := fun {y} hy => hgs y hy
    left_inv' := by
      intro x hx
      apply hi.injective
      rw [hg _ (hfs x hx), hf x hx, e.left_inv hx]
    right_inv' := by
      intro y hy
      apply hj.injective
      rw [hf _ (hgs y hy), hg y hy, e.right_inv hy]
    continuousOn_toFun := hj.continuousOn_iff.mpr
      ((e.continuousOn.comp hi.continuous.continuousOn (fun _ hx => hx)).congr hf)
    continuousOn_invFun := hi.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp hj.continuous.continuousOn (fun _ hy => hy)).congr hg)
    open_source := e.open_source.preimage hi.continuous
    open_target := e.open_target.preimage hj.continuous }
  exact ⟨E, rfl, hf⟩

variable {F : Type} [NontriviallyNormedField F] [CharZero F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

section Matrix

variable [IsUltrametricDist F]

attribute [local instance] UltrametricMatrix.isUltrametricDist

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c X => (norm_smul c X).le }

variable [CompleteSpace F]

private local instance supComplete : @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))

private theorem exp_conj (Q : (Matrix ι ι F)ˣ) (z : Matrix ι ι F) :
    exp ((Q⁻¹).val * zᵀ * Q.val) = (Q⁻¹).val * (exp z)ᵀ * Q.val := by
  let a : Matrix ι ι F ≃ₐ[F] Matrix ι ι F :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct Q⁻¹)
  have ha (x : Matrix ι ι F) : a x = (Q⁻¹).val * x * Q.val := by
    change (Q⁻¹).val * x * ((Q⁻¹)⁻¹).val = _
    rw [inv_inv]
  have ht := congrArg (· + (1 : Matrix ι ι F)) (map_exp_sub_one a zᵀ)
  simp only [map_sub, map_one, sub_add_cancel] at ht
  rw [← ha]
  refine ht.symm.trans ?_
  rw [ha]
  exact congrArg (fun X => (Q⁻¹).val * X * Q.val) (Matrix.exp_transpose z)

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] in
private theorem gram_rel (Q : (Matrix ι ι F)ˣ) (x y : Matrix ι ι F) :
    x * Q.val = Q.val * y ↔ (Q⁻¹).val * x * Q.val = y := by
  rw [mul_assoc]
  constructor
  · intro h
    rw [h, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    rw [← h, ← mul_assoc, Units.mul_inv, one_mul]

private theorem exp_preserves_iff (Q : (Matrix ι ι F)ˣ)
    (e : OpenPartialHomeomorph (Matrix ι ι F) (Matrix ι ι F))
    (he : ∀ z, e z = exp z - 1) (z : Matrix ι ι F)
    (hn : -z ∈ e.source) (ha : (Q⁻¹).val * zᵀ * Q.val ∈ e.source)
    (hinv : exp z * exp (-z) = 1) (hinv' : exp (-z) * exp z = 1) :
    (exp z)ᵀ * Q.val * exp z = Q.val ↔ zᵀ * Q.val + Q.val * z = 0 := by
  have hiff : (exp z)ᵀ * Q.val * exp z = Q.val ↔
      (exp z)ᵀ * Q.val = Q.val * exp (-z) := by
    constructor
    · intro h
      have ht := congrArg (· * exp (-z)) h
      rwa [mul_assoc _ (exp z), hinv, mul_one] at ht
    · intro h
      rw [h, mul_assoc, hinv', mul_one]
  rw [hiff, gram_rel, ← exp_conj, add_eq_zero_iff_eq_neg, ← mul_neg, gram_rel]
  exact ⟨fun h => e.injOn ha hn (by rw [he, he, h]), fun h => congrArg exp h⟩

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] in
private theorem det_one (Q : (Matrix ι ι F)ˣ) (u : Matrix ι ι F)
    (hd : u.det ≠ -1) (hu : uᵀ * Q.val * u = Q.val) : u.det = 1 := by
  have hQ : Q.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit).ne_zero
  have hm := congrArg Matrix.det hu
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hm
  have hs : u.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hQ
    rw [one_mul, sq, mul_assoc, mul_comm u.det Q.val.det, ← mul_assoc]
    exact hm
  exact (sq_eq_one_iff.mp hs).resolve_right hd

variable (b : Family) (n : ℕ)

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] in
private theorem point_iff (u : GeneralLinear (size b n) F)
    (hd : (u : Mat b n F).det ≠ -1) :
    u ∈ points b n F ↔
      (u : Mat b n F)ᵀ * gram b n F * (u : Mat b n F) = gram b n F := by
  rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]
  refine ⟨And.left, fun hu => ⟨hu, ?_⟩⟩
  split
  · apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact det_one (gramUnit b n F) (u : Mat b n F) hd (by
      change (u : Mat b n F)ᵀ * (gramUnit b n F : Mat b n F) * _ = _
      rw [coe_gramUnit]
      exact hu)
  · exact Subgroup.mem_top _

private theorem exists_chart :
    ∃ f : OpenPartialHomeomorph (lieSpace b n F) (points b n F),
      0 ∈ f.source ∧ ∀ x ∈ f.source, ((f x).val : Mat b n F) = exp x.val := by
  obtain ⟨e, he0, _, _, hdom, he⟩ :=
    exponentialChart (F := F) (A := Mat b n F) Set.univ isOpen_univ (Set.mem_univ _)
  let Q : (Mat b n F)ˣ := gramUnit b n F
  let σ (z : Mat b n F) := (Q⁻¹).val * zᵀ * Q.val
  have hσ : Continuous σ :=
    (continuous_const.mul continuous_id.matrix_transpose).mul continuous_const
  have h_exp : ContinuousAt (exp : Mat b n F → Mat b n F) 0 := by
    have h := (e.continuousAt he0).add (continuousAt_const (y := (1 : Mat b n F)))
    have he' : (exp : Mat b n F → Mat b n F) = ⇑e + fun _ => (1 : Mat b n F) := by
      funext z
      change exp z = e z + 1
      rw [he, sub_add_cancel]
      rfl
    rw [he']
    exact h
  have hdet : ContinuousAt (fun z : Mat b n F => (exp z).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp (f := exp) h_exp
  have hd : ∀ᶠ z : Mat b n F in 𝓝 0, (exp z).det ≠ -1 :=
    hdet.eventually (eventually_ne_nhds (by norm_num))
  have hn : ∀ᶠ z : Mat b n F in 𝓝 0, -z ∈ e.source :=
    continuous_neg.continuousAt (e.open_source.mem_nhds (by simpa using he0))
  have ha : ∀ᶠ z : Mat b n F in 𝓝 0, σ z ∈ e.source :=
    hσ.continuousAt (e.open_source.mem_nhds (by simpa [σ] using he0))
  obtain ⟨V, hV, ho, h0⟩ := mem_nhds_iff.mp (hd.and (hn.and ha))
  let E := e.restrOpen V ho
  let i : lieSpace b n F → Mat b n F := Subtype.val
  let j (g : points b n F) := (g.val : Mat b n F) - 1
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hj : Topology.IsEmbedding j :=
    (Homeomorph.subRight (1 : Mat b n F)).isEmbedding.comp
      (Units.isOpenEmbedding_val.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hr (z : Mat b n F) (hz : z ∈ E.source) : E z ∈ Set.range j ↔ z ∈ Set.range i := by
    obtain ⟨hz, hV'⟩ := (show z ∈ e.source ∩ V from hz)
    obtain ⟨hd', hn', ha'⟩ := hV hV'
    have hinv : exp z * exp (-z) = 1 := by
      refine (exp_add_of_commute_of_mem_ball (Commute.refl z).neg_right
        (hdom hz) (hdom hn')).symm.trans ?_
      simp
    have hinv' : exp (-z) * exp z = 1 := by
      refine (exp_add_of_commute_of_mem_ball (Commute.refl z).neg_left
        (hdom hn') (hdom hz)).symm.trans ?_
      simp
    let u : GeneralLinear (size b n) F := ⟨exp z, exp (-z), hinv, hinv'⟩
    have hQ : Q.val = gram b n F := coe_gramUnit
    have hiff := exp_preserves_iff Q e he z hn' ha' hinv hinv'
    rw [hQ] at hiff
    have hu : u ∈ points b n F ↔ z ∈ lieSpace b n F := (point_iff b n u hd').trans hiff
    change e z ∈ Set.range j ↔ _
    rw [he]
    constructor
    · rintro ⟨g, hg⟩
      have heq : g.val = u := Units.ext (sub_left_inj.mp
        (show (g.val : Mat b n F) - 1 = exp z - 1 from hg))
      exact ⟨⟨z, hu.mp (heq ▸ g.property)⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨u, hu.mpr x.property⟩, rfl⟩
  obtain ⟨f, hf, hf'⟩ := lift_chart hi hj E hr
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    exact ⟨he0, h0⟩
  · intro x hx
    have ht : ((f x).val : Mat b n F) - 1 = e x.val := hf' x hx
    rw [he] at ht
    exact sub_left_inj.mp ht

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] in
private theorem lie_mul (x y : lieSpace b n F) :
    (x.val * y.val)ᵀ * gram b n F = gram b n F * (y.val * x.val) := by
  have hx : x.valᵀ * gram b n F = -(gram b n F * x.val) :=
    eq_neg_of_add_eq_zero_left x.property
  have hy : y.valᵀ * gram b n F = -(gram b n F * y.val) :=
    eq_neg_of_add_eq_zero_left y.property
  rw [Matrix.transpose_mul, mul_assoc, hx, mul_neg, ← mul_assoc, hy, neg_mul, neg_neg,
    mul_assoc]

private def half (x y : lieSpace b n F) : lieSpace b n F :=
  ⟨(2 : F)⁻¹ • (x.val * y.val - y.val * x.val), by
    apply (lieSpace b n F).smul_mem
    change (x.val * y.val - y.val * x.val)ᵀ * gram b n F +
      gram b n F * (x.val * y.val - y.val * x.val) = 0
    rw [Matrix.transpose_sub, sub_mul, mul_sub, lie_mul, lie_mul]
    abel⟩

private def bracket : lieSpace b n F →+ lieSpace b n F →+ lieSpace b n F :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (half b n x) (by
    intro y z
    apply Subtype.ext
    simp only [half, Submodule.coe_add, mul_add, add_mul, smul_sub, smul_add]
    abel)) (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      apply Subtype.ext
      change (half b n (x + y) z).val = (half b n x z).val + (half b n y z).val
      simp only [half, Submodule.coe_add, mul_add, add_mul, smul_sub, smul_add]
      abel)

private theorem product (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
    (he0 : 0 ∈ e.source)
    (he : ∀ x ∈ e.source, ((e x).val : Mat b n F) = exp x.val) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      QuadraticChart e (lieBall b n F r) (lieBall b n F (D * r ^ 2))
        (lieBall b n F (D ^ 2 * r ^ 3)) (bracket b n) := by
  let i := (lieSpace b n F).subtype.toAddMonoidHom
  let ρ : points b n F →* Mat b n F := (Units.coeHom _).comp (points b n F).subtype
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  exact exponentialProduct F i ρ e (bracket b n) hi hρ he0 he (fun _ _ => rfl)

end Matrix
end ExpChart

/-- The local field norm gives the matrix exponential chart on the actual
form groups, including the determinant cut in odd orthogonal type. -/
theorem splitExponential : SplitExponentialStatement := by
  intro b n F _ _ _ _ _
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  obtain ⟨e, h0, he⟩ := ExpChart.exists_chart (F := F) b n
  refine ⟨e, ExpChart.bracket b n, h0, ?_, he, fun _ _ => rfl,
    ExpChart.product b n e h0 he⟩
  apply Subtype.ext
  apply Units.ext
  exact (he 0 h0).trans (by simp)

end Langlands.Endoscopy.SplitBC
