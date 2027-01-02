import Langlands.Representation.CuspidalInduction.LocalCenter.Center
import Langlands.Representation.CuspidalInduction.LocalCenter.Extension

/-! Restriction from the upper group induces a map on invariant centers. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact
universe uk u
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {H J L H' J' : Subgroup G} {g : G}

def ZMoves (c : MovesGroup g H H') (z : Z κ H) (w : Z κ H') : Prop :=
  ∀ {M : S κ H} {N : S κ H'} {a : M ≃ₗ[κ] N}, Conj c M N a →
    ∀ x : M, a (value z M x) = value w N (a x)

def fixedCenter (κ : Type uk) [Field κ] (H J : Subgroup G) : Subalgebra κ (Z κ H) where
  carrier := {z | ∀ g ∈ J, ∀ c : MovesGroup g H H, ZMoves c z z}
  add_mem' := by
    intro z w hz hw g j c M N a t x
    rw [value_add, value_add, map_add, hz g j c t, hw g j c t]
  mul_mem' := by
    intro z w hz hw g j c M N a t x
    rw [value_mul, value_mul, hz g j c t, hw g j c t]
  zero_mem' := fun _ _ _ {_ _ a} _ _ => map_zero a
  one_mem' := fun _ _ _ {_ _ _} _ _ => rfl
  algebraMap_mem' r := fun _ _ _ {_ _ a} _ x => map_smul a r x

theorem fixed_acts (h : H ≤ J) (n : J ≤ Subgroup.normalizer H) (z : fixedCenter κ H J)
    (N : S κ J) : CommutesWith N.representation (value z.val (restr h N)) := by
  intro j x
  have c : MovesGroup (j : G) H H := Subgroup.mem_normalizer_iff.mp (n j.property)
  exact (z.property j j.property c (translate_conj h N j c) x).symm

def compare (h : H ≤ J) (n : J ≤ Subgroup.normalizer H) : fixedCenter κ H J →ₐ[κ] Z κ J where
  toFun z := .of {
    app N := Components.arrow (fixed_acts h n z N)
    naturality := fun _ _ f => Langlands.Parahoric.Coefficients.hom_ext fun x =>
      (natural z.val (restrMap h f) x).symm }
  map_one' := center_ext fun _ _ => rfl
  map_mul' _ _ := center_ext fun _ _ => rfl
  map_zero' := center_ext fun _ _ => rfl
  map_add' _ _ := center_ext fun _ _ => rfl
  commutes' _ := center_ext fun _ _ => rfl

theorem value_compare (h : H ≤ J) (n : J ≤ Subgroup.normalizer H) (z : fixedCenter κ H J)
    (N : S κ J) : value (compare h n z) N = value z.val (restr h N) := rfl

theorem compare_trans (h : H ≤ J) (k : J ≤ L) (n : J ≤ Subgroup.normalizer H)
    (p : L ≤ Subgroup.normalizer J) (q : L ≤ Subgroup.normalizer H)
    (z : fixedCenter κ H L) :
    let a : fixedCenter κ H J := ⟨z.val,fun g j => z.property g (k j)⟩
    ∃ b : fixedCenter κ J L, b.val = compare h n a ∧
      compare k p b = compare (h.trans k) q z := by
  intro a
  have hb : compare h n a ∈ fixedCenter κ J L := by
    intro g l c M N f t x
    have d : MovesGroup g H H := Subgroup.mem_normalizer_iff.mp (q l)
    exact z.property g l d (t.restr h h) x
  exact ⟨⟨_,hb⟩,rfl,center_ext fun _ _ => rfl⟩

theorem ZMoves.compare {c : MovesGroup g H H'} {d : MovesGroup g J J'}
    (h : H ≤ J) (k : H' ≤ J') (n : J ≤ Subgroup.normalizer H) (p : J' ≤ Subgroup.normalizer H')
    {z : fixedCenter κ H J} {w : fixedCenter κ H' J'} (m : ZMoves c z.val w.val) :
    ZMoves d (compare h n z) (compare k p w) := fun t => m (t.restr h k)

theorem Sel.Invariant.normalizes {e : Sel κ H} (v : e.Invariant J) : J ≤ Subgroup.normalizer H :=
  fun g j => Subgroup.mem_normalizer_iff.mpr (v g j).choose

variable [IsTopologicalGroup G]
/-- Pull back a central element along transport of objects. -/
def pullCenter (c : MovesGroup g H H') : Z κ H' →ₐ[κ] Z κ H where
  toFun z := .of {
    app M := Components.arrow (P := value z (shift c M)) (fun i x => by
      have e := (hom (z.app (shift c M))).isIntertwining _ _ (conjHom c i) x
      change value z (shift c M) (M.representation (conjHom c.inv (conjHom c i)) x) =
        M.representation (conjHom c.inv (conjHom c i)) (value z (shift c M) x) at e
      rw [conjHom_inv] at e
      exact e)
    naturality := fun _ M f => Langlands.Parahoric.Coefficients.hom_ext fun x =>
      (natural z ((shift_conj c M).arrow f) x).symm }
  map_one' := center_ext fun _ _ => rfl
  map_mul' _ _ := center_ext fun _ _ => rfl
  map_zero' := center_ext fun _ _ => rfl
  map_add' _ _ := center_ext fun _ _ => rfl
  commutes' _ := center_ext fun _ _ => rfl

theorem pull_moves (c : MovesGroup g H H') (w : Z κ H') : ZMoves c (pullCenter c w) w := by
  intro M N a t x
  exact natural w (t.arrow (𝟙 M)) x

theorem ZMoves.iff_pull (c : MovesGroup g H H') (z : Z κ H) (w : Z κ H') :
    ZMoves c z w ↔ z = pullCenter c w := by
  refine ⟨fun m => center_ext (fun M x => m (shift_conj c M) x),?_⟩
  rintro rfl
  exact pull_moves c w

theorem pull_fixed {c : MovesGroup g H H'} (d : MovesGroup g J J') (w : fixedCenter κ H' J') :
    pullCenter c w.val ∈ fixedCenter κ H J := by
  intro j hj b M N a t x
  let k := g * j * g⁻¹
  have ck : MovesGroup k H' H' := (c.mul b).mul c.inv
  have r : Conj ck (shift c M) (shift c N) a := by
    intro i y
    have eq : conjHom c.inv (conjHom ck i) = conjHom b (conjHom c.inv i) := by
      apply Subtype.ext
      change g⁻¹ * (k * (i : G) * k⁻¹) * g⁻¹⁻¹ = j * (g⁻¹ * (i : G) * g⁻¹⁻¹) * j⁻¹
      dsimp [k]
      group
    change a (M.representation (conjHom c.inv i) y) =
      N.representation (conjHom c.inv (conjHom ck i)) (a y)
    rw [eq]
    exact t _ _
  exact w.property k ((d _).mp hj) ck r x

theorem pull_compare (c : MovesGroup g H H') (d : MovesGroup g J J')
    (h : H ≤ J) (k : H' ≤ J') (n : J ≤ Subgroup.normalizer H) (p : J' ≤ Subgroup.normalizer H')
    (w : fixedCenter κ H' J') :
    compare h n ⟨pullCenter c w.val,pull_fixed d w⟩ = pullCenter d (compare k p w) :=
  (ZMoves.iff_pull d _ _).mp (ZMoves.compare (c := c) (d := d) (z := ⟨_,pull_fixed (c := c) d w⟩)
    (w := w) h k n p (pull_moves c w.val))


theorem compare_injective (h : H ≤ J) (n : J ≤ Subgroup.normalizer H) (op : IsOpen (H : Set G)) :
    Function.Injective (compare (κ := κ) h n) := by
  intro z w eq
  apply Subtype.ext
  apply center_ext
  intro M x
  obtain ⟨f,inj,_⟩ := induction_unit h op M
  apply inj
  refine (natural z.val f x).trans (Eq.trans ?_ (natural w.val f x).symm)
  exact congrArg (fun a => value a (induce h M) (hom f x)) eq


/-- Take the upper group itself as ambient, with no subgroup coercion in the codomain. -/
def compareNormal (H : Subgroup G) [H.Normal] : fixedCenter κ H ⊤ →ₐ[κ] Z κ G where
  toFun z := .of {
    app N := ofHom {
      toLinearMap := value z.val ((pull H.subtype continuous_subtype_val).obj N)
      isIntertwining' g := LinearMap.ext fun x =>
        fixed_acts (H := H) (J := ⊤) le_top (Subgroup.normalizer_eq_top H).ge z
          ((pull (⊤ : Subgroup G).subtype continuous_subtype_val).obj N) ⟨g,trivial⟩ x }
    naturality := fun _ _ f => Langlands.Parahoric.Coefficients.hom_ext fun x =>
      (natural z.val ((pull H.subtype continuous_subtype_val).map f) x).symm }
  map_one' := center_ext fun _ _ => rfl
  map_mul' _ _ := center_ext fun _ _ => rfl
  map_zero' := center_ext fun _ _ => rfl
  map_add' _ _ := center_ext fun _ _ => rfl
  commutes' _ := center_ext fun _ _ => rfl

theorem compareNormal_injective [H.Normal] (op : IsOpen (H : Set G)) :
    Function.Injective (compareNormal (κ := κ) H) := by
  intro z w eq
  apply compare_injective le_top (Subgroup.normalizer_eq_top H).ge op
  apply center_ext
  intro N x
  let i : G →* (⊤ : Subgroup G) := (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  let M : S κ G := (pull i (continuous_id.subtype_mk _)).obj N
  exact congrArg (fun a => value a M x) eq

omit [IsTopologicalGroup G] in
theorem value_compareNormal [H.Normal] (z : fixedCenter κ H ⊤) (N : S κ G) :
    value (compareNormal H z) N = value z.val ((pull H.subtype continuous_subtype_val).obj N) := rfl

omit [IsTopologicalGroup G] in
theorem ZMoves.selection {c : MovesGroup g H H'} {z : Z κ H} {w : Z κ H'}
    (m : ZMoves c z w) : Sel.Moves c (selectedBy z) (selectedBy w) := by
  intro M N a t
  constructor
  · rintro ⟨i,k⟩
    refine ⟨t.simple i,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [← m t, k]
  rintro ⟨i,k⟩
  exact ⟨t.symm.simple i,fun x => a.injective ((m t x).trans (k _))⟩

omit [IsTopologicalGroup G] in
theorem fixed_selection (n : J ≤ Subgroup.normalizer H) (z : fixedCenter κ H J) :
    (selectedBy z.val).Invariant J := by
  intro g j
  have c : MovesGroup g H H := Subgroup.mem_normalizer_iff.mp (n j)
  exact ⟨c,ZMoves.selection (z.property g j c)⟩
variable [CompactSpace H] [CompactSpace J] {e : Sel κ H}

theorem Sel.Moves.center {c : MovesGroup g H J} {f : Sel κ J} (m : Sel.Moves c e f)
    (uH : InvertibleProOrder κ H) (uJ : InvertibleProOrder κ J) :
    ZMoves c (e.center uH) (f.center uJ) := fun t => Sel.Moves.act m uH uJ t

def Sel.Invariant.fixed (v : e.Invariant J) (uH : InvertibleProOrder κ H) : fixedCenter κ H J :=
  ⟨e.center uH,fun g j _ => Sel.Moves.center (v g j).choose_spec uH uH⟩

theorem Sel.Invariant.compare_fixed (v : e.Invariant J) (h : H ≤ J)
    (uH : InvertibleProOrder κ H) (uJ : InvertibleProOrder κ J) :
    compare h v.normalizes (v.fixed uH) = (e.up h).center uJ :=
  center_ext fun N => LinearMap.congr_fun (Sel.act_up h uH uJ v N).symm

theorem selected_compare (h : H ≤ J) (n : J ≤ Subgroup.normalizer H)
    (uH : InvertibleProOrder κ H) (uJ : InvertibleProOrder κ J)
    (z : fixedCenter κ H J) (i : IsIdempotentElem z.val) :
    selectedBy (compare h n z) = (selectedBy z.val).up h := by
  have eq : (fixed_selection n z).fixed uH = z := Subtype.ext (center_selected uH i)
  rw [← Sel.selected_center uJ ((selectedBy z.val).up h),
    ← (fixed_selection n z).compare_fixed h uH uJ, eq]

theorem finite_compare (h : H ≤ J) (n : J ≤ Subgroup.normalizer H) (op : IsOpen (H : Set G))
    (uH : InvertibleProOrder κ H) (uJ : InvertibleProOrder κ J)
    (z : fixedCenter κ H J) (i : IsIdempotentElem z.val) (fin : (selectedBy z.val).Finite) :
    (selectedBy (compare h n z)).Finite := by
  rw [selected_compare h n uH uJ z i]
  exact fin.up h op uJ

end CuspidalInduction.LocalCenter
