import Langlands.Topology.SmallSimplices
import Langlands.Topology.ParacompactCompatibleNeighborhoods
import Langlands.Cohomology.QuasiIsoOfAcyclicKernel
import Langlands.Cohomology.SingularCochainSheaf.GlobalSectionsStatement

/-!
# Singular cochains compute the global sections of their sheafification

This file proves `Langlands.Cohomology.SingularCochainGlobalSectionsStatement`: on a paracompact
Hausdorff space `X`, the map `globalComparison R M X` from the singular cochains of `X` to the
global sections of their degreewise sheafification is a quasi-isomorphism
(Petersen, *A remark on singular cohomology and sheaf cohomology*, §1.4–1.5).

The proof has three steps.

* The kernel of the comparison map in each degree consists of the *locally zero* cochains: those
  `c` such that every point has an open neighbourhood `V` with `c` vanishing on all simplices
  lying in `V` (`globalComparison_f_eq_zero_iff`). This uses the local injectivity of
  `toSheafify` and the locality of the sheafification.
* The comparison map is surjective in each degree (`globalComparison_f_surjective`, Bredon,
  *Sheaf Theory*, Theorem I.6.2). A global section is locally the image of cochains on members
  of an open cover; extending these by zero and applying `exists_compatible_nbhds`
  produces neighbourhoods on which the chosen cochains agree pairwise, and a global cochain is
  obtained by evaluating a simplex with one of the cochains attached to a neighbourhood
  containing it.
* The complex of locally zero cochains is exact. In degree `0` it vanishes. In degree `k + 1`,
  a locally zero cocycle vanishes on the simplices that are small for the open cover on which it
  vanishes, so by the theorem of small simplices (`exists_cobd_eq`) it is the coboundary of a
  cochain vanishing on the same small simplices, which is locally zero.

The quasi-isomorphism follows from
`Langlands.Cohomology.AcyclicKernel.quasiIso_of_surjective`.

Singular cochains of a space `Y` are functions on the simplices of the simplicial set
`TopCat.toSSet.obj Y`; `valueOn c σ` evaluates a cochain `c` on a continuous map
`σ : C(simplex n, Y)` through `TopCat.toSSetObjEquiv`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Simplicial
open Langlands.Topology Langlands.Topology.SingularChain

universe u

namespace Langlands.Cohomology.SingularCochainSheaf

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}

/-! ### Values of singular cochains on continuous simplices -/

/-- The simplex of the simplicial set `TopCat.toSSet.obj Y` given by a continuous map from the
standard simplex. -/
abbrev sing (Y : TopCat.{u}) (n : ℕ) : C(simplex n, Y) ≃ (TopCat.toSSet.obj Y).obj (op ⦋n⦌) :=
  (Y.toSSetObjEquiv (op ⦋n⦌)).symm

/-- Evaluation of the degree `n` singular cochains of `Y` at a continuous map from the standard
simplex, as an additive map. -/
def evalAt {Y : TopCat.{u}} {n : ℕ} (σ : C(simplex n, Y)) :
    ((cosimplicial R M).obj (op Y)).obj ⦋n⦌ →+ M where
  toFun c := (show (TopCat.toSSet.obj Y).obj (op ⦋n⦌) → M from c) (sing Y n σ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of a singular cochain on a continuous map from the standard simplex. -/
def valueOn {Y : TopCat.{u}} {n : ℕ} (c : (complex R M Y).X n) (σ : C(simplex n, Y)) : M :=
  evalAt σ c

lemma valueOn_ext {Y : TopCat.{u}} {n : ℕ} {c c' : (complex R M Y).X n}
    (h : ∀ σ, valueOn c σ = valueOn c' σ) : c = c' := by
  funext s
  have := h (Y.toSSetObjEquiv _ s)
  simp only [valueOn, evalAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sing,
    Equiv.symm_apply_apply] at this
  exact this

/-- Every function on continuous simplices is the family of values of a singular cochain. -/
lemma exists_valueOn_eq {Y : TopCat.{u}} {n : ℕ} (g : C(simplex n, Y) → M) :
    ∃ c : (complex R M Y).X n, valueOn c = g := by
  refine ⟨(fun s => g (Y.toSSetObjEquiv (op ⦋n⦌) s) : (TopCat.toSSet.obj Y).obj (op ⦋n⦌) → M),
    funext fun σ => ?_⟩
  exact congrArg g ((Y.toSSetObjEquiv (op ⦋n⦌)).apply_symm_apply σ)

/-- The differential of singular cochains is the alternating sum of the values on the faces. -/
lemma valueOn_d {Y : TopCat.{u}} {n : ℕ} (c : (complex R M Y).X n) :
    valueOn ((complex R M Y).d n (n + 1) c) = cobd n (valueOn c) := by
  have h : (complex R M Y).d n (n + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD ((cosimplicial R M).obj (op Y)) n :=
    CochainComplex.of_d (fun n => ((cosimplicial R M).obj (op Y)).obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) n
  funext σ
  rw [h, cobd_apply]
  obtain ⟨c', rfl⟩ : ∃ c' : ((cosimplicial R M).obj (op Y)).obj ⦋n⦌, c' = c := ⟨c, rfl⟩
  change evalAt σ ((AlgebraicTopology.AlternatingCofaceMapComplex.objD
    ((cosimplicial R M).obj (op Y)) n).hom c') = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      evalAt (σ.comp (face i)) c'
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul]
  rfl

/-! ### Simplices lying in an open set -/

variable (X : TopCat.{u})

/-- A singular simplex of `X`, viewed as the open subspace `⊤`, lies in the subset `O`. -/
def LiesIn {n : ℕ} (O : Set X) (σ : C(simplex n, (Opens.toTopCat X).obj ⊤)) : Prop :=
  ∀ p, (σ p).1 ∈ O

variable {X}

lemma LiesIn.mono {n : ℕ} {O O' : Set X} {σ : C(simplex n, (Opens.toTopCat X).obj ⊤)}
    (h : LiesIn X O σ) (hO : O ⊆ O') : LiesIn X O' σ :=
  fun p => hO (h p)

/-- A simplex of `⊤` lying in the open set `V`, as a simplex of `V`. -/
def restrictSimplex {n : ℕ} (V : Opens X) (σ : C(simplex n, (Opens.toTopCat X).obj ⊤))
    (h : LiesIn X V σ) : C(simplex n, (Opens.toTopCat X).obj V) where
  toFun p := (⟨(σ p).1, h p⟩ : V)
  continuous_toFun := (continuous_subtype_val.comp σ.continuous).subtype_mk _

lemma liesIn_comp {n : ℕ} {V : Opens X} (i : V ⟶ ⊤)
    (τ : C(simplex n, (Opens.toTopCat X).obj V)) :
    LiesIn X V (((Opens.toTopCat X).map i).hom.comp τ) :=
  fun p => (τ p : V).2

/-! ### Restriction of global cochains -/

lemma map_map_apply {F : X.Presheaf (ModuleCat.{u} R)} {U V W : Opens X} (i : U ⟶ V)
    (j : V ⟶ W) (a : ToType (F.obj (op W))) :
    F.map i.op (F.map j.op a) = F.map (i ≫ j).op a := by
  rw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

lemma restrict_eq_restrict_iff {n : ℕ} {V : Opens X} (i : V ⟶ ⊤)
    (a b : ToType (((presheafComplex R M X).X n).obj (op ⊤))) :
    ((presheafComplex R M X).X n).map i.op a = ((presheafComplex R M X).X n).map i.op b ↔
      ∀ σ, LiesIn X V σ → valueOn (Y := (Opens.toTopCat X).obj ⊤) a σ =
        valueOn (Y := (Opens.toTopCat X).obj ⊤) b σ := by
  constructor
  · intro h σ hσ
    exact congrArg (fun c => valueOn (Y := (Opens.toTopCat X).obj V) c
      (restrictSimplex V σ hσ)) h
  · intro h
    apply valueOn_ext
    intro τ
    exact h _ (liesIn_comp i τ)

lemma restrict_eq_zero_iff {n : ℕ} {V : Opens X} (i : V ⟶ ⊤)
    (c : (complex R M ((Opens.toTopCat X).obj ⊤)).X n) :
    ((presheafComplex R M X).X n).map i.op c = 0 ↔ ∀ σ, LiesIn X V σ → valueOn c σ = 0 := by
  constructor
  · intro h σ hσ
    exact congrArg (fun c => valueOn (Y := (Opens.toTopCat X).obj V) c
      (restrictSimplex V σ hσ)) h
  · intro h
    apply valueOn_ext
    intro τ
    exact h _ (liesIn_comp i τ)

lemma toSheafify_restrict {n : ℕ} {V : Opens X} (i : V ⟶ ⊤)
    (c : (complex R M ((Opens.toTopCat X).obj ⊤)).X n) :
    (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)).app (op V)
        (((presheafComplex R M X).X n).map i.op c) =
      ((sheafComplex R M X).X n).1.map i.op ((globalComparison R M X).f n c) :=
  NatTrans.naturality_apply
    (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)) i.op c

/-! ### The kernel of the comparison map -/

/-- A global singular cochain maps to zero in the sheafification if and only if it is locally
zero. -/
theorem globalComparison_f_eq_zero_iff {n : ℕ}
    (c : (complex R M ((Opens.toTopCat X).obj ⊤)).X n) :
    (globalComparison R M X).f n c = 0 ↔
      ∀ x : X, ∃ V : Opens X, x ∈ V ∧ ∀ σ, LiesIn X V σ → valueOn c σ = 0 := by
  constructor
  · intro h x
    have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
      (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)) (X := op ⊤) c 0
      (h.trans (map_zero _).symm)
    obtain ⟨V, i, hi, hx⟩ := hmem x trivial
    exact ⟨V, hx, (restrict_eq_zero_iff i c).1 (hi.trans (map_zero _))⟩
  · intro h
    choose V hxV hV using h
    refine TopCat.Sheaf.eq_of_locally_eq' ((sheafComplex R M X).X n) V ⊤
      (fun _ => homOfLE le_top) (fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩) _ _ fun x => ?_
    rw [← toSheafify_restrict, (restrict_eq_zero_iff _ c).2 (hV x), map_zero]
    exact (map_zero _).symm

/-! ### Surjectivity of the comparison map -/

/-- On a paracompact Hausdorff space, every global section of the sheafified singular cochains
comes from a global singular cochain. -/
theorem globalComparison_f_surjective [T2Space X] [ParacompactSpace X] (n : ℕ) :
    Function.Surjective ((globalComparison R M X).f n) := by
  classical
  intro s
  -- local preimages of `s`
  have hloc : ∀ x : X, ∃ (V : Opens X) (i : V ⟶ ⊤)
      (t : ToType (((presheafComplex R M X).X n).obj (op V))), x ∈ V ∧
        (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)).app (op V) t =
          ((sheafComplex R M X).X n).1.map i.op s := by
    intro x
    obtain ⟨V, i, ⟨t, ht⟩, hx⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)) (U := op ⊤) s x
      trivial
    exact ⟨V, i, t, hx, ht⟩
  choose V i t hxV ht using hloc
  -- extension by zero of the local preimages
  have hext : ∀ x, ∃ a : ToType (((presheafComplex R M X).X n).obj (op ⊤)),
      valueOn (Y := (Opens.toTopCat X).obj ⊤) a =
      fun σ => if h : LiesIn X (V x) σ then
        valueOn (Y := (Opens.toTopCat X).obj (V x)) (t x) (restrictSimplex (V x) σ h) else 0 :=
    fun x => exists_valueOn_eq _
  choose a ha using hext
  have hat : ∀ x, ((presheafComplex R M X).X n).map (i x).op (a x) = t x := by
    intro x
    apply valueOn_ext
    intro τ
    change valueOn (Y := (Opens.toTopCat X).obj ⊤) (a x)
      (((Opens.toTopCat X).map (i x)).hom.comp τ) = _
    simp only [ha x]
    rw [dite_eq_left (liesIn_comp (i x) τ)]
    rfl
  have key : ∀ x (W : Opens X) (k : W ⟶ ⊤), W ≤ V x →
      (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)).app (op W)
        (((presheafComplex R M X).X n).map k.op (a x)) =
          ((sheafComplex R M X).X n).1.map k.op s := by
    intro x W k hW
    rw [show k = homOfLE hW ≫ i x from Subsingleton.elim _ _, ← map_map_apply, hat,
      NatTrans.naturality_apply, ht]
    exact map_map_apply (F := ((sheafComplex R M X).X n).1) (homOfLE hW) (i x) s
  -- agreement of the extended cochains
  let Agree : Set X → ToType (((presheafComplex R M X).X n).obj (op ⊤)) →
      ToType (((presheafComplex R M X).X n).obj (op ⊤)) → Prop :=
    fun O a b => ∀ σ, LiesIn X O σ → valueOn (Y := (Opens.toTopCat X).obj ⊤) a σ =
      valueOn (Y := (Opens.toTopCat X).obj ⊤) b σ
  have hanti : ∀ {O O' : Set X} {a b}, O' ⊆ O → Agree O a b → Agree O' a b :=
    fun hO h σ hσ => h σ (hσ.mono hO)
  have H : ∀ x x' y, y ∈ (V x : Set X) → y ∈ (V x' : Set X) →
      ∃ O, IsOpen O ∧ y ∈ O ∧ Agree O (a x) (a x') := by
    intro x x' y hy hy'
    have hW := (key x (V x ⊓ V x') (homOfLE le_top) inf_le_left).trans
      (key x' (V x ⊓ V x') (homOfLE le_top) inf_le_right).symm
    obtain ⟨O, j, hj, hyO⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
      (toSheafify (Opens.grothendieckTopology X) ((presheafComplex R M X).X n)) _ _ hW y
      ⟨hy, hy'⟩
    have hj' : ((presheafComplex R M X).X n).map (j ≫ (homOfLE le_top : V x ⊓ V x' ⟶ ⊤)).op (a x) =
        ((presheafComplex R M X).X n).map (j ≫ (homOfLE le_top : V x ⊓ V x' ⟶ ⊤)).op (a x') := by
      rw [← map_map_apply, ← map_map_apply]
      exact hj
    exact ⟨O, O.isOpen, hyO, (restrict_eq_restrict_iff _ _ _).1 hj'⟩
  obtain ⟨W, j, hWo, hyW, hWV, hcompat⟩ := exists_compatible_nbhds Agree hanti
    (fun x => (V x : Set X)) (fun x => (V x).isOpen) hxV a H
  -- the global cochain
  obtain ⟨c, hc⟩ := exists_valueOn_eq (R := R) (M := M) (Y := (Opens.toTopCat X).obj ⊤) (n := n)
    fun σ => if h : ∃ z, LiesIn X (W z) σ then
      valueOn (Y := (Opens.toTopCat X).obj ⊤) (a (j h.choose)) σ else 0
  have hcW : ∀ y, Agree (W y) c (a (j y)) := by
    intro y σ hσ
    have h : ∃ z, LiesIn X (W z) σ := ⟨y, hσ⟩
    simp only [hc]
    rw [dite_eq_left h]
    have hne : (W y ∩ W h.choose).Nonempty :=
      ⟨(σ (vert n 0)).1, hσ (vert n 0), h.choose_spec (vert n 0)⟩
    exact (hcompat y h.choose hne σ hσ).symm
  refine ⟨c, TopCat.Sheaf.eq_of_locally_eq' ((sheafComplex R M X).X n)
    (fun y => ⟨W y, hWo y⟩) ⊤ (fun _ => homOfLE le_top)
    (fun y _ => Opens.mem_iSup.2 ⟨y, hyW y⟩) _ _ fun y => ?_⟩
  rw [← toSheafify_restrict, (restrict_eq_restrict_iff _ c (a (j y))).2 (hcW y)]
  exact key (j y) _ _ (hWV y)

/-! ### Exactness of the locally zero cochains -/

/-- A locally zero cochain in degree `0` vanishes. -/
lemma eq_zero_of_globalComparison_f_eq_zero
    (x : (complex R M ((Opens.toTopCat X).obj ⊤)).X 0) (hx : (globalComparison R M X).f 0 x = 0) :
    x = 0 := by
  apply valueOn_ext
  intro σ
  obtain ⟨V, hV, hvan⟩ := (globalComparison_f_eq_zero_iff x).1 hx (σ (vert 0 0)).1
  have : Subsingleton (simplex 0) := inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
  exact hvan σ fun p => Subsingleton.elim (vert 0 0) p ▸ hV

/-- A locally zero cocycle of positive degree is the coboundary of a locally zero cochain. -/
lemma exists_d_eq_of_globalComparison_f_eq_zero {k : ℕ}
    (x : (complex R M ((Opens.toTopCat X).obj ⊤)).X (k + 1))
    (hx : (globalComparison R M X).f (k + 1) x = 0)
    (hdx : (complex R M ((Opens.toTopCat X).obj ⊤)).d (k + 1) (k + 1 + 1) x = 0) :
    ∃ y : (complex R M ((Opens.toTopCat X).obj ⊤)).X k,
      (globalComparison R M X).f k y = 0 ∧
        (complex R M ((Opens.toTopCat X).obj ⊤)).d k (k + 1) y = x := by
  have hloc := (globalComparison_f_eq_zero_iff x).1 hx
  have hcob : cobd (k + 1) (valueOn x) = 0 := by
    rw [← valueOn_d, hdx]
    rfl
  let 𝒰 : Set (Set ((Opens.toTopCat X).obj ⊤)) :=
    {O | ∃ V : Opens X, O = {y | y.1 ∈ V} ∧ ∀ σ, LiesIn X V σ → valueOn x σ = 0}
  have h𝒰 : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, rfl, -⟩
    exact V.isOpen.preimage continuous_subtype_val
  have hcov : ∀ y, ∃ U ∈ 𝒰, y ∈ U := by
    intro y
    obtain ⟨V, hyV, hV⟩ := hloc y.1
    exact ⟨_, ⟨V, rfl, hV⟩, hyV⟩
  have hsmall : ∀ σ, IsSmall 𝒰 σ → valueOn x σ = 0 := by
    rintro σ ⟨_, ⟨V, rfl, hV⟩, hσ⟩
    exact hV σ fun p => hσ ⟨p, rfl⟩
  obtain ⟨b, hb, hbx⟩ := exists_cobd_eq h𝒰 hcov (valueOn x) hcob hsmall
  obtain ⟨y, hy⟩ := exists_valueOn_eq (R := R) (M := M) b
  refine ⟨y, (globalComparison_f_eq_zero_iff y).2 fun z => ?_, valueOn_ext fun σ => ?_⟩
  · obtain ⟨V, hzV, hV⟩ := hloc z
    refine ⟨V, hzV, fun σ hσ => ?_⟩
    rw [hy]
    exact hb σ ⟨_, ⟨V, rfl, hV⟩, fun _ ⟨p, hp⟩ => hp ▸ hσ p⟩
  · rw [valueOn_d, hy, hbx]

end Langlands.Cohomology.SingularCochainSheaf

namespace Langlands.Cohomology

open SingularCochainSheaf

/-- On a paracompact Hausdorff space, the singular cochains map quasi-isomorphically to the
global sections of their degreewise sheafification. -/
theorem singularCochainGlobalSections : SingularCochainGlobalSectionsStatement.{u} := by
  intro X _ _ R _ M
  refine AcyclicKernel.quasiIso_of_surjective _
    (globalComparison_f_surjective (R := R) (M := M) (X := X)) ?_
  intro j x hx hdx
  cases j with
  | zero =>
    rw [CochainComplex.prev_nat_zero]
    exact ⟨0, map_zero _, (map_zero _).trans (eq_zero_of_globalComparison_f_eq_zero x hx).symm⟩
  | succ k =>
    rw [CochainComplex.prev_nat_succ]
    rw [CochainComplex.next] at hdx
    exact exists_d_eq_of_globalComparison_f_eq_zero x hx hdx

end Langlands.Cohomology
