import Langlands.GroupScheme.KottwitzTracePeriods

/-! # Adding squares on the period subspaces of a trace decomposition -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
open Module

variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {ι κ : Type u}

/-- Linear coordinates whose restrictions identify the period subspace with
all tuples on the specified index set. -/
def PeriodCoordinates (f : V → F) (p : V →ₗ[F] (ι → F)) : Prop :=
  ∀ a, ∃! x, x ∈ periods f ∧ p x = a

private theorem exists_coordinates [FiniteDimensional F V] (f : V → F) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : V →ₗ[F] (ι → F)), PeriodCoordinates f p := by
  let R := periods f
  let b := Basis.ofVectorSpace F R
  obtain ⟨s, hs⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let e := b.equivFun
  have h (z : R) : s z = z := LinearMap.congr_fun hs z
  refine ⟨_, inferInstance, e.toLinearMap.comp s, fun a => ⟨(e.symm a).val, ⟨(e.symm a).property, ?_⟩, ?_⟩⟩
  · exact (congrArg e (h _)).trans (e.apply_symm_apply _)
  · rintro x ⟨hx, ha⟩
    have he : e (s x) = a := ha
    rw [h ⟨x, hx⟩] at he
    exact congrArg Subtype.val (e.eq_symm_apply.mpr he)

variable {f : V → F} {g : W → F} {p : V →ₗ[F] (ι → F)} {q : W →ₗ[F] (κ → F)}

theorem PeriodCoordinates.change (h : PeriodCoordinates f p) (e : W ≃ₗ[F] V) :
    PeriodCoordinates (f ∘ e) (p.comp e.toLinearMap) := by
  have mem (x : W) : x ∈ periods (f ∘ e) ↔ e x ∈ periods f := by
    constructor
    · intro hx y c
      simpa using hx (e.symm y) c
    · intro hx y c
      simpa using hx (e y) c
  intro a
  obtain ⟨x, ⟨hx, ha⟩, hu⟩ := h a
  refine ⟨e.symm x, ⟨(mem _).mpr (by simpa using hx), by simpa using ha⟩, ?_⟩
  exact fun y hy => e.eq_symm_apply.mpr (hu _ ⟨(mem _).mp hy.1, hy.2⟩)

private def pairCoordinates (p : V →ₗ[F] (ι → F)) (q : W →ₗ[F] (κ → F)) :
    V × W →ₗ[F] (ι ⊕ κ → F) :=
  (LinearEquiv.sumArrowLequivProdArrow ι κ F F).symm.toLinearMap.comp (p.prodMap q)

private lemma periods_pair [CharZero F] (hf : ∀ x, f (-x) = f x) (hg : ∀ y, g (-y) = g y)
    (z : V × W) : z ∈ periods (fun t : V × W => f t.1 + g t.2) ↔
      z.1 ∈ periods f ∧ z.2 ∈ periods g := by
  have aux {M : Type u} [AddCommGroup M] [Module F M] (x : M) (c : F) :
      -(c / 2) • x + c • x = -(-(c / 2) • x) := by
    rw [← add_smul, ← neg_smul]
    congr 1
    ring
  constructor
  · intro hz
    constructor
    · intro x c
      have h := hz (x, -(c / 2) • z.2) c
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, aux, hg] at h
      exact add_right_cancel h
    · intro y c
      have h := hz (-(c / 2) • z.1, y) c
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, aux, hf] at h
      exact add_left_cancel h
  · rintro ⟨hx, hy⟩ t c
    exact congrArg₂ (· + ·) (hx t.1 c) (hy t.2 c)

private theorem PeriodCoordinates.pair [CharZero F] (hp : PeriodCoordinates f p)
    (hq : PeriodCoordinates g q) (hf : ∀ x, f (-x) = f x) (hg : ∀ y, g (-y) = g y) :
    PeriodCoordinates (fun z : V × W => f z.1 + g z.2) (pairCoordinates p q) := by
  intro a
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ F F
  obtain ⟨x, ⟨hx, hx'⟩, ux⟩ := hp (e a).1
  obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := hq (e a).2
  have he (z : V × W) : pairCoordinates p q z = a ↔ (p z.1, q z.2) = e a :=
    e.symm_apply_eq
  refine ⟨(x,y), ⟨(periods_pair hf hg _).mpr ⟨hx,hy⟩, (he _).mpr (Prod.ext hx' hy')⟩, ?_⟩
  rintro z ⟨hz, ha⟩
  obtain ⟨h₁, h₂⟩ := (periods_pair hf hg _).mp hz
  exact Prod.ext (ux _ ⟨h₁, congrArg Prod.fst ((he z).mp ha)⟩)
    (uy _ ⟨h₂, congrArg Prod.snd ((he z).mp ha)⟩)

/-- Add the squares of the chosen coordinates to the negative of the function. -/
def fillPeriods [Fintype ι] (f : V → F) (p : V →ₗ[F] (ι → F)) (x : V) : F :=
  (∑ i, (p x i) ^ 2) - f x

private theorem fillPeriods_pair [Fintype ι] [Fintype κ] :
    fillPeriods (fun z : V × W => f z.1 + g z.2) (pairCoordinates p q) =
      fun z => fillPeriods f p z.1 + fillPeriods g q z.2 := by
  funext z
  simp [fillPeriods, pairCoordinates, Fintype.sum_sum_type]
  ring


private theorem no_periods {f : V → F} (h : ∀ x ∈ periods f, x = 0) :
    PeriodCoordinates f (0 : V →ₗ[F] (PEmpty.{u+1} → F)) := by
  intro a
  exact ⟨0, ⟨(periods f).zero_mem, Subsingleton.elim _ _⟩, fun x hx => h x hx.1⟩

variable {K : Type u} [Field K]

private theorem restrict_eq [Algebra F K] {X : Type u} [AddCommGroup X] [Module K X]
    (m : Module F X) [IsScalarTower F K X] : m = Module.restrictScalars F K X :=
  Module.ext' _ _ fun c x => (IsScalarTower.algebraMap_smul K c x).symm

set_option maxHeartbeats 1200000 in
/-- After any scalar transfer to `F`, the two even functions have simultaneous
coordinates on their periods. Negating each function and adding squares of those
coordinates preserves the trace decomposition. -/
theorem TraceDecomposition.fill [CharZero F] {X Y : Type u}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {r : ℕ} {a : X → K} {b : Y → K} (h : TraceDecomposition r a b) :
    ∀ [Algebra F K] [FiniteDimensional F K] [Module F X] [IsScalarTower F K X]
      [Module F Y] [IsScalarTower F K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
      (l : K →ₗ[F] F), Function.Surjective l →
      (∀ x, l (a (-x)) = l (a x)) → (∀ y, l (b (-y)) = l (b y)) →
      finrank F X = finrank F Y ∧
      ∃ (ι : Type u) (_ : Fintype ι) (p : X →ₗ[F] (ι → F)) (q : Y →ₗ[F] (ι → F)),
        PeriodCoordinates (l ∘ a) p ∧ PeriodCoordinates (l ∘ b) q ∧
        TraceDecomposition r (fillPeriods (l ∘ a) p) (fillPeriods (l ∘ b) q) := by
  induction h with
  | @same K X _ _ _ a =>
    intro _ _ m h₁ n h₂ _ _ l hl ha _
    have hm : m = n := (restrict_eq (K := K) m).trans (restrict_eq (K := K) n).symm
    subst n
    have : FiniteDimensional F X := Module.Finite.trans K X
    obtain ⟨ι, hi, p, hp⟩ := exists_coordinates (l ∘ a)
    exact ⟨rfl, ι, hi, p, p, hp, hp, .same _⟩
  | @change K V W X Y _ _ _ _ _ _ _ _ _ r f g h a b ih =>
    intro _ _ _ _ _ _ _ _ l hl hf hg
    let := Module.restrictScalars F K V
    let := Module.restrictScalars F K W
    have := IsScalarTower.restrictScalars F K V
    have := IsScalarTower.restrictScalars F K W
    have : FiniteDimensional K V := FiniteDimensional.of_injective a.symm.toLinearMap a.symm.injective
    have : FiniteDimensional K W := FiniteDimensional.of_injective b.symm.toLinearMap b.symm.injective
    obtain ⟨dim, ι, hi, p, q, hp, hq, H⟩ := ih l hl
      (fun x => by simpa using hf (a.symm x)) (fun y => by simpa using hg (b.symm y))
    let A := a.restrictScalars F
    let B := b.restrictScalars F
    exact ⟨A.finrank_eq.trans (dim.trans B.finrank_eq.symm), ι, hi, _, _, hp.change A, hq.change B,
      H.change A B⟩
  | @sum K V W X Y _ _ _ _ _ _ _ _ _ r s f g a b h h' ih ih' =>
    intro _ _ m hm n hn _ _ l hl hf hg
    let := Module.restrictScalars F K V
    let := Module.restrictScalars F K W
    let := Module.restrictScalars F K X
    let := Module.restrictScalars F K Y
    have := IsScalarTower.restrictScalars F K V
    have := IsScalarTower.restrictScalars F K W
    have := IsScalarTower.restrictScalars F K X
    have := IsScalarTower.restrictScalars F K Y
    have em : m = Module.restrictScalars F K (V × X) :=
      restrict_eq (K := K) m
    have en : n = Module.restrictScalars F K (W × Y) :=
      restrict_eq (K := K) n
    subst m
    subst n
    have : FiniteDimensional K V := FiniteDimensional.of_injective
      (LinearMap.inl K V X) LinearMap.inl_injective
    have : FiniteDimensional K W := FiniteDimensional.of_injective
      (LinearMap.inl K W Y) LinearMap.inl_injective
    have : FiniteDimensional K X := FiniteDimensional.of_injective
      (LinearMap.inr K V X) LinearMap.inr_injective
    have : FiniteDimensional K Y := FiniteDimensional.of_injective
      (LinearMap.inr K W Y) LinearMap.inr_injective
    have : FiniteDimensional F V := Module.Finite.trans K V
    have : FiniteDimensional F W := Module.Finite.trans K W
    have : FiniteDimensional F X := Module.Finite.trans K X
    have : FiniteDimensional F Y := Module.Finite.trans K Y
    have h₁ (x) : l (f (-x)) = l (f x) := by simpa using hf (x, 0)
    have h₂ (x) : l (g (-x)) = l (g x) := by simpa using hg (x, 0)
    have h₃ (x) : l (a (-x)) = l (a x) := by simpa using hf (0, x)
    have h₄ (x) : l (b (-x)) = l (b x) := by simpa using hg (0, x)
    obtain ⟨d, ι, hi, p, q, hp, hq, H⟩ := ih l hl h₁ h₂
    obtain ⟨d', κ, hj, p', q', hp', hq', H'⟩ := ih' l hl h₃ h₄
    have ea : l ∘ (fun z : V × X => f z.1 + a z.2) = fun z => (l ∘ f) z.1 + (l ∘ a) z.2 :=
      funext fun _ => map_add l _ _
    have eb : l ∘ (fun z : W × Y => g z.1 + b z.2) = fun z => (l ∘ g) z.1 + (l ∘ b) z.2 :=
      funext fun _ => map_add l _ _
    rw [ea, eb]
    refine ⟨?_, ι ⊕ κ, inferInstance, _, _, hp.pair hp' h₁ h₃, hq.pair hq' h₂ h₄, ?_⟩
    · rw [finrank_prod, finrank_prod, d, d']
    · rw [fillPeriods_pair, fillPeriods_pair]
      exact H.sum H'
  | @transfer K L V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a ha ih =>
    intro _ _ _ _ _ _ _ _ l hl hf hg
    let : Algebra F L := Algebra.compHom L (algebraMap F K)
    have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq' rfl
    have : FiniteDimensional F L := Module.Finite.trans K L
    have : IsScalarTower F L V := IsScalarTower.to₁₃₄ F K L V
    have : IsScalarTower F L W := IsScalarTower.to₁₃₄ F K L W
    have : FiniteDimensional L V := Module.Finite.of_restrictScalars_finite K L V
    have : FiniteDimensional L W := Module.Finite.of_restrictScalars_finite K L W
    exact ih (l.comp (a.restrictScalars F)) (hl.comp ha) hf hg
  | @division K D V _ _ _ _ _ _ _ _ hd =>
    intro _ _ _ _ _ _ _ _ l hl _ _
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨d, hf, hg⟩ := division_periods hd l.toAddMonoidHom hl
    refine ⟨?_, PEmpty.{u+1}, inferInstance, 0, 0, no_periods hf, no_periods hg, ?_⟩
    · rw [← finrank_mul_finrank F K, ← finrank_mul_finrank F K (A := ↥(LinearMap.ker
        (CentralSimple.reducedTraceLinear K D))), d]
    · have hs : Function.Surjective (-l) := LinearMap.surjective_iff_ne_zero.mpr
        (neg_ne_zero.mpr (LinearMap.surjective_iff_ne_zero.mp hl))
      unfold fillPeriods
      simpa [Function.comp_def] using
        (TraceDecomposition.division K D V hd).transfer (-l) hs

end Langlands.GroupScheme.KottwitzHilbert
