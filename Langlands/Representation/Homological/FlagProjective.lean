import Langlands.Representation.Homological.FlagContraction
import Langlands.Representation.CompactCoefficient.AllProjectiveLifting
import Langlands.Representation.CompactCoefficient.AmbientProjector
import Langlands.Representation.Category.Subquotients

/-! # Projectivity of smooth chains with compact open vertex stabilizers -/

noncomputable section

open CategoryTheory Finsupp MulAction
namespace Langlands.SmoothRep.Flag

universe u v
variable {G α : Type u} [Group G] [TopologicalSpace G] [MulAction G α]

/-- An equivariant relation and compact open vertex stabilizers. -/
structure Action (G : Type u) [Group G] [TopologicalSpace G] {α : Type u} [MulAction G α]
    (R : α → α → Prop) : Prop where
  stable : ∀ (g : G) x y, R x y → R (g • x) (g • y)
  opened : ∀ x : α, IsOpen (stabilizer G x : Set G)
  compact : ∀ x : α, IsCompact (stabilizer G x : Set G)

section Lift
variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {X Y : SmoothRep.{0,u,v} ℂ G} (q : X ⟶ Y) [Epi q]

private theorem section_exists (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ s : Y →ₗ[ℂ] X, (∀ y, hom q (s y) = y) ∧
      ∀ g ∈ K, ∀ y, s (Y.representation g y) = X.representation g (s y) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q' : restrictSubgroup K X ⟶ restrictSubgroup K Y := ofHom (restrictSubgroupMap K (hom q))
  let : Epi q' := (epi_iff_surjective _).mpr ((epi_iff_surjective q).mp inferInstance)
  let := CompactCoefficient.projective_of_compactCoefficients (restrictSubgroup K Y)
    (fun _ _ _ => HasCompactSupport.of_compactSpace _)
  let s := Projective.factorThru (𝟙 (restrictSubgroup K Y)) q'
  exact ⟨(hom s).toLinearMap, fun y => congrArg (fun f : restrictSubgroup K Y ⟶ restrictSubgroup K Y => hom f y)
    (Projective.factorThru_comp (𝟙 (restrictSubgroup K Y)) q'),
    fun g hg y => Representation.IntertwiningMap.isIntertwining _ _ (hom s) (⟨g, hg⟩ : K) y⟩

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem action_mul (A : SmoothRep.{0,u,v} ℂ G) (g h : G) (v : A) :
    A.representation g (A.representation h v) = A.representation (g * h) v := by
  rw [map_mul]; rfl

/-- Equivariant family of linear sections indexed by vertices. -/
theorem vertex_sections (hK : ∀ x : α, IsCompact (stabilizer G x : Set G)) :
    ∃ S : α → Y →ₗ[ℂ] X, (∀ x y, hom q (S x y) = y) ∧
      ∀ (g : G) x y, S (g • x) (Y.representation g y) = X.representation g (S x y) := by
  classical
  choose s hs es using fun x => section_exists q (stabilizer G x) (hK x)
  let r (x : α) := (Quotient.mk (orbitRel G α) x).out
  have hr (x : α) : ∃ g : G, g • r x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G α) x)).symm
  choose t ht using hr
  refine ⟨fun x => (X.representation (t x)).comp
    ((s (r x)).comp (Y.representation (t x)⁻¹)), ?_, ?_⟩
  · intro x y
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.isIntertwining,
      hs, action_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · intro g x y
    have he : r (g • x) = r x := congrArg Quotient.out (Quotient.sound
      (show orbitRel G α (g • x) x from ⟨g, rfl⟩))
    have hm : (t (g • x))⁻¹ * g * t x ∈ stabilizer G (r x) := by
      rw [mem_stabilizer_iff, mul_smul, ht, mul_smul, inv_smul_eq_iff, ← he, ht]
    have E := es _ _ hm (Y.representation (t x)⁻¹ y)
    rw [action_mul, mul_assoc, mul_inv_cancel, mul_one] at E
    simp only [LinearMap.comp_apply, he, action_mul, E]
    rw [mul_assoc (t (g • x))⁻¹, mul_inv_cancel_left]

end Lift

variable {R : α → α → Prop} (A : SmoothRep.{0,u,max u v} ℂ G)

/-- Simultaneous translation of every vertex and action on coefficients. -/
def diagonal (α : Type u) [MulAction G α] : Representation ℂ G (Chain α A) where
  toFun g := push (List.map (g • ·)) (A.representation g)
  map_one' := by
    apply LinearMap.ext
    intro c
    induction c using induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add, h, k]
    | single _ _ => simp
  map_mul' g h := by
    apply LinearMap.ext
    intro c
    rw [Module.End.mul_apply]
    induction c using induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add, h, k]
    | single _ _ => simp [List.map_map, Function.comp_def, mul_smul]

variable (H : Action G R)

include H in
theorem smooth_diagonal : IsSmooth (diagonal A α) := by
  intro c
  induction c using induction_linear with
  | zero => exact isSmoothVector_zero
  | add _ _ h k => exact isSmoothVector_add h k
  | single l v =>
    have fix (m : List α) : ∃ K : OpenSubgroup G, ∀ g ∈ K, m.map (g • ·) = m := by
      induction m with
      | nil => exact ⟨⊤, fun _ _ => rfl⟩
      | cons x m ih =>
        obtain ⟨K, h⟩ := ih
        refine ⟨⟨stabilizer G x, H.opened x⟩ ⊓ K, fun g hg => ?_⟩
        rw [List.map_cons, h g hg.2, mem_stabilizer_iff.mp hg.1]
    obtain ⟨K, hK⟩ := fix l
    obtain ⟨U, hU⟩ := A.isSmooth v
    refine ⟨K ⊓ U, (mem_fixedVectors_iff _ _).mpr fun g => ?_⟩
    change push (List.map (g.val • ·)) (A.representation g.val) (single l v) = _
    rw [push_single, hK _ g.2.1, (mem_fixedVectors_iff _ _).mp hU ⟨g.val, g.2.2⟩]

abbrev ambient := of (diagonal A α) (smooth_diagonal A H)

include H in
theorem strict_smul (g : G) {l : List α} {n : ℕ} (hl : Strict R n l) :
    Strict R n (l.map (g • ·)) :=
  ⟨⟨List.pairwise_map.mpr (hl.1.1.imp (fun h => H.stable g _ _ h)),
    by rw [List.length_map, hl.1.2]⟩, hl.2.map (MulAction.injective g)⟩

def level (n : ℕ) : Subrepresentation (ambient A H).representation where
  toSubmodule := supported A ℂ {l | Strict R n l}
  apply_mem_toSubmodule g := by
    intro c hc
    exact On.push (P := Strict R n) (Q := Strict R n) (f := List.map (g • ·))
      (a := A.representation g) hc (fun _ h => strict_smul H g h)

/-- The smooth representation of chains on strict flags with `n` vertices. -/
abbrev term (n : ℕ) := subrepresentation (ambient A H) (level A H n)

variable {n : ℕ}

def put {l : List α} (hl : Strict R n l) : A →ₗ[ℂ] term.{u,v} A H n :=
  (lsingle l : A →ₗ[ℂ] Chain α A).codRestrict (level A H n).toSubmodule
    (fun v => on_single hl v)

theorem put_smul (g : G) {l : List α} (hl : Strict R n l) (v : A) :
    (term.{u,v} A H n).representation g (put A H hl v) =
      put A H (strict_smul H g hl) (A.representation g v) :=
  Subtype.ext (push_single _ _ _ _)

theorem term_induction {motive : term.{u,v} A H n → Prop} (z : term.{u,v} A H n) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (one : ∀ l (hl : Strict R n l) v, motive (put A H hl v)) : motive z := by
  have h : On (Strict R n) (z.val : Chain α A) := z.property
  obtain ⟨_, proof⟩ := h.induction (motive := fun c => ∃ hc : On (Strict R n) c, motive ⟨c, hc⟩)
    ⟨on_zero, zero⟩ (fun _ _ ⟨hx, px⟩ ⟨hy, py⟩ => ⟨hx.add hy, add _ _ px py⟩)
    (fun l hl v => ⟨on_single hl v, one l hl v⟩)
  exact proof

/-- Projectivity in positive length, by applying a section at the initial vertex
of each flag. -/
theorem projective_term [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (n : ℕ) : Projective (term.{u,v} A H (n + 1)) := by
  classical
  refine ⟨fun {X Y} f q hq => ?_⟩
  obtain ⟨s, hs, es⟩ := vertex_sections q H.compact
  let pieces (l : List α) : A →ₗ[ℂ] X :=
    if hl : Strict R (n + 1) l then
      (s (l.head (by intro e; have := hl.1.2; simp [e] at this))).comp
        ((hom f).toLinearMap.comp (put A H hl))
    else 0
  let L : term.{u,v} A H (n + 1) →ₗ[ℂ] X := (lsum ℂ pieces).comp (level A H (n + 1)).toSubmodule.subtype
  have act (x : α) (l : List α) (hl : Strict R (n + 1) (x :: l)) (v : A) :
      L (put A H hl v) = s x (hom f (put A H hl v)) := by
    change lsum ℂ pieces (single (x :: l) v) = _
    rw [lsum_single]
    dsimp only [pieces]
    rw [dite_eq_left hl]; rfl
  have comm (g : G) (z : term.{u,v} A H (n + 1)) :
      L ((term.{u,v} A H (n + 1)).representation g z) = X.representation g (L z) := by
    refine term_induction A H (motive := fun z => L ((term.{u,v} A H (n + 1)).representation g z) =
      X.representation g (L z)) z (by simp) ?_ ?_
    · intro x y hx hy; simp only [map_add, hx, hy]
    · rintro (_ | ⟨x,l⟩) hl v
      · exact False.elim (Nat.succ_ne_zero _ hl.1.2.symm)
      · rw [act x l hl v, ← es, ← Representation.IntertwiningMap.isIntertwining, put_smul, act]
  let lift : term.{u,v} A H (n + 1) ⟶ X := ofHom ⟨L, fun g => LinearMap.ext (comm g)⟩
  refine ⟨lift, ?_⟩
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change hom q (L z) = hom f z
  refine term_induction A H (motive := fun z => hom q (L z) = hom f z) z (by simp) ?_ ?_
  · intro x y hx hy; simp only [map_add, hx, hy]
  · rintro (_ | ⟨x,l⟩) hl v
    · exact False.elim (Nat.succ_ne_zero _ hl.1.2.symm)
    · rw [act, hs]

end Langlands.SmoothRep.Flag
