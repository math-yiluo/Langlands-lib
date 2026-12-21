import Langlands.Endoscopy.Rigid.Global.Characters
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.MulAction

/-! # The global rigid band on points

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, (3.9) and §3.5. All indices use the same family of embeddings
of closures. Geometric points carry the inverse limit topology and Galois action.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois ClassFieldTheory.Local

universe u w

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) (R : Type w) [CommRing R]

/-- The split model of `P_{E,Ṡ_E,N}(R)` with the discrete topology. -/
def LevelPoints := Multiplicative (M ι i) →* Rˣ

namespace LevelPoints

instance : CommGroup (LevelPoints ι i R) :=
  inferInstanceAs (CommGroup (Multiplicative (M ι i) →* Rˣ))

instance [IsDomain R] : Finite (LevelPoints ι i R) :=
  inferInstanceAs (Finite (Multiplicative (M ι i) →* Rˣ))

instance : TopologicalSpace (LevelPoints ι i R) := ⊥
instance : DiscreteTopology (LevelPoints ι i R) := ⟨rfl⟩

variable {ι i R} {j k : Index F}

/-- Evaluation of a character at a point. -/
def eval (x : LevelPoints ι i R) (φ : M ι i) : Rˣ :=
  (show Multiplicative (M ι i) →* Rˣ from x) (.ofAdd φ)

theorem eval_add (x : LevelPoints ι i R) (φ ψ : M ι i) :
    x.eval (φ + ψ) = x.eval φ * x.eval ψ :=
  map_mul (show Multiplicative (M ι i) →* Rˣ from x) (.ofAdd φ) (.ofAdd ψ)

theorem eval_zero (x : LevelPoints ι i R) : x.eval 0 = 1 :=
  map_one (show Multiplicative (M ι i) →* Rˣ from x)

@[simp] theorem mul_eval (x y : LevelPoints ι i R) (φ : M ι i) :
    (x * y).eval φ = x.eval φ * y.eval φ := rfl

@[simp] theorem one_eval (φ : M ι i) : (1 : LevelPoints ι i R).eval φ = 1 := rfl

@[ext] theorem ext {x y : LevelPoints ι i R} (h : ∀ φ, x.eval φ = y.eval φ) : x = y :=
  MonoidHom.ext fun φ => h φ.toAdd

/-- Construct a point by giving the values of its characters. -/
def ofEval (f : M ι i → Rˣ) (h₀ : f 0 = 1) (h : ∀ φ ψ, f (φ + ψ) = f φ * f ψ) :
    LevelPoints ι i R :=
  show Multiplicative (M ι i) →* Rˣ from
    { toFun := fun φ => f φ.toAdd
      map_one' := h₀
      map_mul' := fun φ ψ => h φ.toAdd ψ.toAdd }

variable (ι R) in
/-- The transition dual to inflation of the character groups. -/
def transition (h : i ≤ j) : LevelPoints ι j R →* LevelPoints ι i R where
  toFun x := ofEval (fun φ => x.eval (inflate ι h φ))
    (by rw [map_zero, eval_zero]) (fun φ ψ => by rw [map_add, eval_add])
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem transition_eval (h : i ≤ j) (x : LevelPoints ι j R) (φ : M ι i) :
    (transition ι R h x).eval φ = x.eval (inflate ι h φ) := rfl

theorem transition_self (h : i ≤ i) (x : LevelPoints ι i R) : transition ι R h x = x := by
  ext φ : 1
  rw [transition_eval]
  apply congrArg x.eval
  ext v θ
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective θ
  rfl

theorem transition_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (x : LevelPoints ι k R) :
    transition ι R h (transition ι R h' x) = transition ι R h'' x := by
  ext φ : 1
  rw [transition_eval, transition_eval, transition_eval, inflate_trans h h' h'']

/-- The action on geometric points combines translation of the character
argument with the field action on the resulting value. -/
instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (LevelPoints ι i (AlgebraicClosure F)) where
  smul σ x := ofEval (fun φ => σ • x.eval (σ⁻¹ • φ))
    (by rw [smul_zero, eval_zero, smul_one])
    (fun φ ψ => by rw [smul_add, eval_add, smul_mul'])
  one_smul x := by
    ext φ : 1
    change (1 : Gal(AlgebraicClosure F/F)) • x.eval ((1 : Gal(AlgebraicClosure F/F))⁻¹ • φ) = _
    rw [inv_one, one_smul, one_smul]
  mul_smul σ τ x := by
    ext φ : 1
    change (σ * τ) • x.eval ((σ * τ)⁻¹ • φ) = σ • τ • x.eval (τ⁻¹ • σ⁻¹ • φ)
    rw [mul_smul, mul_inv_rev, mul_smul]
  smul_mul σ x y := by
    ext φ : 1
    exact smul_mul' σ (x.eval (σ⁻¹ • φ)) (y.eval (σ⁻¹ • φ))
  smul_one σ := by
    ext φ : 1
    exact smul_one σ

theorem smul_eval (σ : Gal(AlgebraicClosure F/F)) (x : LevelPoints ι i (AlgebraicClosure F))
    (φ : M ι i) : (σ • x).eval φ = σ • x.eval (σ⁻¹ • φ) := rfl

theorem transition_smul (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F))
    (x : LevelPoints ι j (AlgebraicClosure F)) :
    transition ι _ h (σ • x) = σ • transition ι _ h x := by
  ext φ : 1
  rw [transition_eval, smul_eval, smul_eval, transition_eval, inflate_smul]

private theorem smul_char_eq {σ : Gal(AlgebraicClosure F/F)} (h : σ ∈ i.level.subgroup)
    (φ : M ι i) : σ⁻¹ • φ = φ := by
  ext v θ
  rw [M.smul_val, inv_inv]
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
  change φ.val v ((σ : i.level.Quot) * (τ : i.level.Quot)) = _
  rw [(QuotientGroup.eq_one_iff σ).mpr h, one_mul]

instance : ContinuousSMul Gal(AlgebraicClosure F/F) (LevelPoints ι i (AlgebraicClosure F)) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  let H (φ : M ι i) := unitOpenStabilizer F (AlgebraicClosure F) (x.eval φ)
  let D := i.level.subgroup.toSubgroup ⊓ ⨅ φ, (H φ).toSubgroup
  have hD : IsOpen (D : Set Gal(AlgebraicClosure F/F)) := by
    unfold D
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact i.level.subgroup.toOpenSubgroup.isOpen.inter (isOpen_iInter_of_finite fun φ => (H φ).isOpen)
  refine Subgroup.isOpen_mono (H₁ := D) ?_ hD
  intro σ hσ
  change σ • x = x
  ext φ : 1
  rw [smul_eval, smul_char_eq hσ.1]
  exact Units.ext (show σ (x.eval φ : AlgebraicClosure F) = (x.eval φ : AlgebraicClosure F) from
    (Subgroup.mem_iInf.mp hσ.2 φ))

end LevelPoints

open LevelPoints

/-- Compatible families in the product over all finite indices attached to `ι`. -/
def bandSubgroup : Subgroup (∀ i : Index F, LevelPoints ι i R) where
  carrier := {x | ∀ i j (h : i ≤ j), transition ι R h (x j) = x i}
  one_mem' _ _ _ := map_one _
  mul_mem' {x y} hx hy i j h := by
    change transition ι R h (x j * y j) = x i * y i
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' {x} hx i j h := by
    change transition ι R h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv, hx i j h]

/-- The group `P_{V̇}(R)` in the split model, with the inverse limit topology. -/
abbrev P := ↥(bandSubgroup ι R)

theorem bandSubgroup_closed : IsClosed (bandSubgroup ι R : Set (∀ i : Index F, LevelPoints ι i R)) := by
  change IsClosed {x : ∀ i : Index F, LevelPoints ι i R |
    ∀ i j (h : i ≤ j), transition ι R h (x j) = x i}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)

instance [IsDomain R] : CompactSpace (P ι R) :=
  isCompact_iff_compactSpace.mp (bandSubgroup_closed ι R).isCompact

/-- Projection to the finite level. -/
def proj : P ι R →ₜ* LevelPoints ι i R where
  toMonoidHom := (Pi.evalMonoidHom (fun j : Index F => LevelPoints ι j R) i).comp
    (bandSubgroup ι R).subtype
  continuous_toFun := (continuous_apply i).comp continuous_subtype_val

variable {ι R i}

theorem proj_transition {j : Index F} (h : i ≤ j) (x : P ι R) :
    transition ι R h (proj ι j R x) = proj ι i R x := x.property i j h

instance : MulDistribMulAction Gal(AlgebraicClosure F/F) (P ι (AlgebraicClosure F)) where
  smul σ x := ⟨fun i => σ • x.val i, fun i j h => by
    change transition ι _ h (σ • x.val j) = σ • x.val i
    rw [transition_smul, x.property i j h]⟩
  one_smul x := Subtype.ext (funext fun i => one_smul _ (x.val i))
  mul_smul σ τ x := Subtype.ext (funext fun i => mul_smul σ τ (x.val i))
  smul_mul σ x y := Subtype.ext (funext fun i => smul_mul' σ (x.val i) (y.val i))
  smul_one σ := Subtype.ext (funext fun _ => smul_one σ)

theorem proj_smul (σ : Gal(AlgebraicClosure F/F)) (x : P ι (AlgebraicClosure F)) :
    proj ι i _ (σ • x) = σ • proj ι i _ x := rfl

instance : ContinuousSMul Gal(AlgebraicClosure F/F) (P ι (AlgebraicClosure F)) :=
  ⟨(continuous_pi fun i => continuous_fst.smul
    ((proj ι i (AlgebraicClosure F)).continuous.comp continuous_snd)).subtype_mk _⟩

omit [NumberField F] in
theorem Index.trans {j k : Index F} (h : i ≤ j) (h' : j ≤ k) : i ≤ k :=
  ⟨⟨h'.1.1.trans h.1.1, dvd_trans h.1.2 h'.1.2⟩, Finset.Subset.trans h.2 h'.2⟩

variable (F) in
/-- A tower exhausting the Galois extensions, finite sets of places and exponents.
Arithmetic admissibility is separate from cofinality. -/
structure Tower where
  stage : ℕ → Index F
  mono : ∀ {m n}, m ≤ n → stage m ≤ stage n
  covers : ∀ i, ∃ n, i ≤ stage n

namespace Tower

variable (T : Tower F) (ι R)

/-- The inverse limit taken just along the tower. -/
def points : Subgroup (∀ n, LevelPoints ι (T.stage n) R) where
  carrier := {x | ∀ m n (h : m ≤ n), transition ι R (T.mono h) (x n) = x m}
  one_mem' _ _ _ := map_one _
  mul_mem' {x y} hx hy m n h := by
    change transition ι R (T.mono h) (x n * y n) = x m * y m
    rw [map_mul, hx m n h, hy m n h]
  inv_mem' {x} hx m n h := by
    change transition ι R (T.mono h) (x n)⁻¹ = (x m)⁻¹
    rw [map_inv, hx m n h]

variable {T ι R}

private theorem agree (x : T.points ι R) {m n : ℕ} (h : i ≤ T.stage m) (h' : i ≤ T.stage n) :
    transition ι R h (x.val m) = transition ι R h' (x.val n) := by
  rcases le_total m n with hmn | hnm
  · rw [← x.property m n hmn, transition_trans h (T.mono hmn) h']
  · rw [← x.property n m hnm, transition_trans h' (T.mono hnm) h]

/-- Evaluation of a tower point at any index by projection from a larger stage. -/
def atIndex (x : T.points ι R) (i : Index F) : LevelPoints ι i R :=
  transition ι R (T.covers i).choose_spec (x.val (T.covers i).choose)

theorem atIndex_eq (x : T.points ι R) {n : ℕ} (h : i ≤ T.stage n) :
    atIndex x i = transition ι R h (x.val n) := agree x _ _

variable (T ι R) in
/-- Restriction to the tower is an isomorphism of topological groups. -/
def restrict : P ι R ≃ₜ* T.points ι R where
  toFun x := ⟨fun n => x.val (T.stage n), fun _ _ h => x.property _ _ (T.mono h)⟩
  invFun x := ⟨atIndex x, fun i j h => by
    obtain ⟨n, hn⟩ := T.covers j
    rw [atIndex_eq x hn, atIndex_eq x (Index.trans h hn), transition_trans h hn (Index.trans h hn)]⟩
  left_inv x := Subtype.ext (funext fun i => x.property i _ (T.covers i).choose_spec)
  right_inv x := Subtype.ext (funext fun n => by
    change atIndex x (T.stage n) = x.val n
    rw [atIndex_eq x (T.mono (le_refl n)), transition_self])
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_pi fun n => (proj ι (T.stage n) R).continuous).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (show Continuous (transition ι R (T.covers i).choose_spec) from continuous_of_discreteTopology).comp
      ((continuous_apply (T.covers i).choose).comp continuous_subtype_val)).subtype_mk _

end Tower

end Langlands.Endoscopy.Rigid.Global
