import Langlands.Endoscopy.Tempered.InducedWhittakerStatement
import Langlands.Endoscopy.Tempered.TwoPieceInductionProof
import Langlands.Endoscopy.GenericIntertwining.ComponentWhittaker
import Langlands.Representation.Whittaker.BruhatHeredityProof

/-! # Counting Whittaker functionals by restricting to one Levi factor -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction Whittaker GenericIntertwining
open scoped Classical TensorProduct

universe u v w i g r o a y z

namespace InducedWhittaker

/-- Evaluating at a vector where the first Whittaker functional has
value one identifies the product space with the second factor. -/
theorem slice {G H : Type g} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} {α : A →* ℂˣ} {β : B →* ℂˣ}
    {V : Type y} {W : Type z} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} (ρ : Representation ℂ H W)
    (h : Module.finrank ℂ (functionals A α π) = 1) :
    Nonempty (functionals (A.prod B) (character α β) (BinaryTensor.external π ρ) ≃ₗ[ℂ]
      functionals B β ρ) := by
  obtain ⟨ω, hn, hspan⟩ := finrank_eq_one_iff'.mp h
  obtain ⟨v, hv⟩ : ∃ v, ω.val v ≠ 0 := by
    by_contra! h0
    exact hn (Subtype.ext (LinearMap.ext h0))
  let x := (ω.val v)⁻¹ • v
  have hx : ω.val x = 1 := by simp [x, hv]
  let L := functionals (A.prod B) (character α β) (BinaryTensor.external π ρ)
  have right (f : L) : f.val.comp (TensorProduct.mk ℂ V W x) ∈ functionals B β ρ := by
    intro b w
    have hf := f.property ((A.prodEquiv B).symm (1, b)) (x ⊗ₜ[ℂ] w)
    change f.val (π 1 x ⊗ₜ[ℂ] ρ b w) =
      ((α 1 * β b : ℂˣ) : ℂ) * f.val (x ⊗ₜ[ℂ] w) at hf
    rw [map_one, map_one, one_mul] at hf
    exact hf
  let cut : L →ₗ[ℂ] functionals B β ρ :=
    { toFun := fun f => ⟨_, right f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective cut ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v w
    let left := f.val.comp ((TensorProduct.mk ℂ V W).flip w)
    have hl : left ∈ functionals A α π := by
      intro a y
      have he := f.property ((A.prodEquiv B).symm (a, 1)) (y ⊗ₜ[ℂ] w)
      change f.val (π a y ⊗ₜ[ℂ] ρ 1 w) =
        ((α a * β 1 : ℂˣ) : ℂ) * f.val (y ⊗ₜ[ℂ] w) at he
      rw [map_one, map_one, mul_one] at he
      exact he
    obtain ⟨c, hc⟩ := hspan ⟨left, hl⟩
    have hm : c • ω.val = left := congrArg Subtype.val hc
    have hz : left x = 0 := LinearMap.congr_fun (congrArg Subtype.val hf) w
    rw [← hm, LinearMap.smul_apply, smul_eq_mul, hx, mul_one] at hz
    change left v = 0
    rw [← hm, hz, zero_smul, LinearMap.zero_apply]
  · intro ℓ
    let f : Module.Dual ℂ (V ⊗[ℂ] W) := TensorProduct.lift (ω.val.smulRight ℓ.val)
    have he (v : V) (w : W) : f (v ⊗ₜ[ℂ] w) = ω.val v * ℓ.val w := rfl
    have hf : f ∈ L := by
      intro p t
      induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, mul_add]
      | tmul v w =>
        let a := ((A.prodEquiv B) p).1
        let b := ((A.prodEquiv B) p).2
        change f (π a v ⊗ₜ[ℂ] ρ b w) = ((α a * β b : ℂˣ) : ℂ) * f (v ⊗ₜ[ℂ] w)
        rw [he, he, ω.property, ℓ.property, Units.val_mul, mul_mul_mul_comm]
    refine ⟨⟨f, hf⟩, Subtype.ext (LinearMap.ext fun w => ?_)⟩
    change f (x ⊗ₜ[ℂ] w) = ℓ.val w
    rw [he, hx, one_mul]

private theorem dimensions {V : Type y} [AddCommGroup V] [Module ℂ V]
    (h : Subsingleton V ∨ Module.finrank ℂ V = 1) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V = if Nontrivial V then 1 else 0 := by
  rcases h with h | h
  · rw [ite_eq_right (not_nontrivial V), Module.finrank_eq_zero_of_subsingleton]
    exact ⟨inferInstance, rfl⟩
  · rw [ite_eq_left (Module.nontrivial_of_finrank_eq_succ h)]
    exact ⟨Module.finite_of_finrank_eq_succ h, h⟩

/-- Whittaker heredity under the hypotheses bundled in `Cells`: the
`(U, χ)`-functionals on the normalized induction from the parabolic are
linearly equivalent to the `(N, ψ)`-functionals on the Levi representation. -/
theorem heredity {G M : Type g} [Group G] [TopologicalSpace G] [Group M]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
    {P : Subgroup G} {q : P →* M} {δ : SmoothCharacter ℂ P}
    {U : Subgroup G} {χ : U →* ℂˣ} {N : Subgroup M} {ψ : N →* ℂˣ}
    (cells : Cells P q δ U χ N ψ) {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (hs : IsSmooth (π.comp q)) :
    Nonempty (functionals U χ (normalizedSmoothInduced P δ (π.comp q)) ≃ₗ[ℂ]
      functionals N ψ π) := by
  obtain ⟨hp, hu, hc, hl, hχ, hg⟩ := cells
  obtain ⟨e⟩ := bruhatHeredity P U q δ χ N ψ π hp hu hc hl hχ hg hs
  exact ⟨e.symm⟩

/-- For a parabolic inside an open subgroup `H` of index two with an
involutive coset representative `ε` preserving `(U, χ)`, the
`(U, χ)`-functionals on the induction to the full group are linearly
equivalent to two copies of the `(U, χ)`-component space of the induction
to `H`. -/
theorem pieces {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (H : OpenSubgroup G) (ε : G)
    (hp : P ≤ H.toSubgroup) (hout : ε ∉ H) (hsq : ε * ε = 1)
    (hcov : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    {U : Subgroup G} {χ : U →* ℂˣ} (hu : U ≤ H.toSubgroup) (hχ : Outer.Preserves ε U χ)
    {V : Type y} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V) :
    let L := componentSpace hu χ (smoothInduced (P.comap H.toSubgroup.subtype)
      (openSubgroupInducingRepresentation P H σ))
    Nonempty (functionals U χ (smoothInduced P σ) ≃ₗ[ℂ] L × L) := by
  obtain ⟨j, _, h⟩ := twoPieceInduction P H ε hp hout hsq hcov σ
  have hj : ConjugatePieces H.toSubgroup ε (smoothInduced P σ) _ j :=
    ⟨h.1.injective, h.2.surjective⟩
  exact ⟨Component.equiv hu hχ hsq hj⟩

private theorem countTwo {I : Type*} [Fintype I] (p : I → Prop)
    (h : ∃ a b, a ≠ b ∧ ∀ d, p d ↔ d = a ∨ d = b) :
    (∑ d, if p d then 1 else 0 : ℕ) = 2 := by
  obtain ⟨a,b,hne,h⟩ := h
  calc
    _ = ∑ d, ((if d = a then 1 else 0) + (if d = b then 1 else 0) : ℕ) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases ha : d = a
      · subst d
        simp [h, hne]
      · simp [h, ha]
    _ = 2 := by rw [Finset.sum_add_distrib]; simp

private theorem countOne {I : Type*} [Fintype I] (p : I → Prop) (h : ∃! i, p i) :
    (∑ d, if p d then 1 else 0 : ℕ) = 1 := by
  obtain ⟨a,ha,hu⟩ := h
  have h (d) : p d ↔ d = a := ⟨hu d, by rintro rfl; exact ha⟩
  simp [h]

private theorem rankOfEquiv {V : Type y} {W : Type z}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) {n : ℕ} (h : FiniteDimensional ℂ W ∧ Module.finrank ℂ W = n) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V = n := by
  have := h.1
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans h.2⟩

private theorem rankOfPair {V : Type y} {W : Type z}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W × W) {n : ℕ} (h : FiniteDimensional ℂ W ∧ Module.finrank ℂ W = n) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V = 2 * n := by
  have := h.1
  exact rankOfEquiv e ⟨inferInstance, by rw [Module.finrank_prod, h.2, two_mul]⟩

private theorem once {q : Prop} (hq : ¬q) (p : Prop) :
    (if p then 1 else 0 : ℕ) ≤ if q then 2 else 1 := by
  rw [ite_eq_right hq]
  split <;> simp

private theorem twice {q : Prop} (hq : q) (p : Prop) :
    2 * (if p then 1 else 0 : ℕ) ≤ if q then 2 else 1 := by
  rw [ite_eq_left hq]
  split <;> simp

private theorem doubled {I : Type*} [Fintype I] {v : I → ℕ}
    (p : I → Prop) (h : ∃! i, p i)
    (hv : ∀ i, v i = 2 * (if p i then 1 else 0)) : ∑ i, v i = 2 := by
  refine (Finset.sum_congr rfl (fun b _ => hv b)).trans ?_
  rw [← Finset.mul_sum, countOne p h, mul_one]

open FiniteLocal

variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    {U : Subgroup (P.B.group P.x).X} {χ : U →* ℂˣ}
    {A : Subgroup (linearGroup P)} {α : A →* ℂˣ}
    {B : Subgroup (P.B.group P.p.residual).X} {β : B →* ℂˣ}

private theorem onLevi (hl : Module.finrank ℂ (functionals A α (linearPart P)) = 1)
    (hr : ∀ b, Outer.AtMostOne B β (residualPart P b)) (b : P.residualOcc) :
    let L := functionals (A.prod B) (character α β) (P.inducingAt b)
    FiniteDimensional ℂ L ∧ Module.finrank ℂ L =
      if Nontrivial (functionals B β (residualPart P b)) then 1 else 0 := by
  obtain ⟨e⟩ := slice (β := β) (residualPart P b) hl
  obtain ⟨hf, he⟩ := dimensions (hr b)
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans he⟩

abbrev ambient (P : TablePlace.{u,v,w,i,g,r,o,a})
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (b : P.residualOcc) :=
  functionals U χ (P.R.ind P.p ((P.B.packet P.p.residual).toSupport b))

set_option maxHeartbeats 1600000 in
/-- With the cells on the full group, the Whittaker space of the induction
of a residual occurrence is finite dimensional, of dimension one if the
occurrence is generic for `(B, β)` and zero otherwise. -/
theorem fullDim [NonarchimedeanGroup (P.B.group P.x).X]
    (hl : Module.finrank ℂ (functionals A α (linearPart P)) = 1)
    (hr : ∀ b, Outer.AtMostOne B β (residualPart P b))
    (hc : Cells P.parabolic (model P).project (model P).half U χ (A.prod B) (character α β))
    (b : P.residualOcc) (hs : IsSmooth ((P.inducingAt b).comp (model P).project)) :
    FiniteDimensional ℂ (ambient P U χ b) ∧ Module.finrank ℂ (ambient P U χ b) =
      if Nontrivial (functionals B β (residualPart P b)) then 1 else 0 := by
  let e := (heredity (G := (P.B.group P.x).X)
    (M := P.R.linear.Levi P.p) (P := P.parabolic) (q := (model P).project)
    (δ := (model P).half) (U := U) (χ := χ) (N := A.prod B) (ψ := character α β)
    hc (P.inducingAt b) hs).some
  exact rankOfEquiv e (onLevi (P := P) (A := A) (α := α) (B := B) (β := β) hl hr b)

set_option maxHeartbeats 2100000 in
/-- With the parabolic inside the identity subgroup and the cells on that
subgroup, the Whittaker space of the induction of a residual occurrence is
finite dimensional, of dimension two if the occurrence is generic for
`(B, β)` and zero otherwise. -/
theorem innerDim [NonarchimedeanGroup P.H]
    (hl : Module.finrank ℂ (functionals A α (linearPart P)) = 1)
    (hr : ∀ b, Outer.AtMostOne B β (residualPart P b)) (hp : P.parabolic ≤ P.H)
    (ε : (P.B.group P.x).X) (hu : U ≤ P.H) (hout : ε ∉ P.H) (hsq : ε * ε = 1)
    (hcov : ∀ x : (P.B.group P.x).X, x ∈ P.H ∨ ∃ h : P.H, x = ε * h)
    (hχ : Outer.Preserves ε U χ)
    (hc : Cells (intersection P) (project P) (half P) (U.subgroupOf P.H)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom) (A.prod B) (character α β))
    (b : P.residualOcc) (hs : IsSmooth ((P.inducingAt b).comp (project P))) :
    FiniteDimensional ℂ (ambient P U χ b) ∧ Module.finrank ℂ (ambient P U χ b) =
      2 * (if Nontrivial (functionals B β (residualPart P b)) then 1 else 0) := by
  let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
  let e := (heredity (G := P.H) (M := P.R.linear.Levi P.p)
    (P := intersection P) (q := project P) (δ := half P) (U := U.subgroupOf P.H)
    (χ := χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom)
    (N := A.prod B) (ψ := character α β) hc (P.inducingAt b) hs).some
  let d := (pieces P.parabolic (P.B.group P.x).identity ε hp hout hsq hcov
    hu hχ (P.twistAt b)).some
  have hv := onLevi (P := P) (A := A) (α := α) (B := B) (β := β) hl hr b
  exact rankOfPair d (rankOfEquiv e hv)

private theorem allClasses (n : ℕ) (h : ∀ j : P.residualOcc,
    let c := (P.B.packet P.p.residual).toSupport j
    FiniteDimensional ℂ (functionals U χ (P.R.ind P.p c)) ∧
      Module.finrank ℂ (functionals U χ (P.R.ind P.p c)) ≤ n) :
    ∀ c : P.p.Class, FiniteDimensional ℂ (functionals U χ (P.R.ind P.p c)) ∧
      Module.finrank ℂ (functionals U χ (P.R.ind P.p c)) ≤ n := by
  rintro ⟨_, j, rfl⟩
  exact h j

end InducedWhittaker

open InducedWhittaker FiniteLocal

set_option maxHeartbeats 3500000 in
/-- Heredity transports the Levi dimensions once or twice according to
the position of the parabolic with respect to the identity subgroup. -/
theorem inducedWhittaker : InducedWhittakerStatement.{u,v,w,i,g,r,o,a} := by
  intro P _ _ U χ A α B β hl hr h
  let p (b : P.residualOcc) := Nontrivial (functionals B β (residualPart P b))
  rcases h with h | h
  · have hdim (b : P.residualOcc) := fullDim (P := P) (U := U) (χ := χ)
      (A := A) (α := α) (B := B) (β := β) hl hr h.2.1 b (h.2.2.1 b)
    refine ⟨allClasses (P := P) (U := U) (χ := χ) (if P.parabolic ≤ P.H then 2 else 1) ?_, ?_⟩
    · intro b
      exact ⟨(hdim b).1, (hdim b).2.le.trans (once h.1 (p b))⟩
    · exact (Finset.sum_congr rfl (fun b _ => (hdim b).2)).trans (countTwo p h.2.2.2)
  · let ε := h.2.choose
    have hu := h.2.choose_spec.choose
    have hε := h.2.choose_spec.choose_spec
    have hdim (b : P.residualOcc) := innerDim (P := P) (U := U) (χ := χ)
      (A := A) (α := α) (B := B) (β := β) hl hr h.1 ε hu hε.1 hε.2.1
      hε.2.2.1 hε.2.2.2.1 hε.2.2.2.2.1 b (hε.2.2.2.2.2.1 b)
    refine ⟨allClasses (P := P) (U := U) (χ := χ) (if P.parabolic ≤ P.H then 2 else 1) ?_, ?_⟩
    · intro b
      exact ⟨(hdim b).1, (hdim b).2.le.trans (twice h.1 (p b))⟩
    · exact doubled (v := fun b => Module.finrank ℂ (ambient P U χ b)) p
        hε.2.2.2.2.2.2 fun b => (hdim b).2

end Langlands.Endoscopy.Tempered
