import Langlands.Endoscopy.Rigid.Global.LimOneComparison

/-! # First cohomology at one level of the global rigid band

We compare global crossed homomorphisms with adelic hypercohomology. Keeping
representatives on the global side allows the kernel to be studied by
restriction to decomposition groups.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution AdelicComplex

universe u

variable {F : Type u} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

variable (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

/-- The group of continuous crossed homomorphisms with values in the global points. -/
def globalZ : Subgroup (Γ → LevelPoints ι i (AlgebraicClosure F)) where
  carrier := {z | Continuous z ∧ ∀ σ τ, z (σ * τ) = z σ * (σ • z τ)}
  one_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨hx.mul hy, fun σ τ => ?_⟩
    simp only [Pi.mul_apply, ex, ey, smul_mul']
    ac_rfl
  inv_mem' := by
    rintro x ⟨hx, ex⟩
    refine ⟨hx.inv, fun σ τ => ?_⟩
    simp only [Pi.inv_apply, ex, mul_inv, smul_inv']

/-- The group of continuous degree-one cocycles of the adelic resolution. -/
def adelicZ : Subgroup ((Γ → AdelicT ι i) × AdelicU ι i) where
  carrier := {x | Continuous x.1 ∧ (∀ σ τ, x.1 (σ * τ) = x.1 σ * (σ • x.1 τ)) ∧
    ∀ σ, σ • x.2 = isogeny ι i Ā (x.1 σ) * x.2}
  one_mem' := ⟨continuous_const, fun _ _ => by simp, fun _ => by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, ex, fx⟩ ⟨hy, ey, fy⟩
    refine ⟨hx.mul hy, fun σ τ => ?_, fun σ => ?_⟩
    · simp only [Prod.fst_mul, Pi.mul_apply, ex, ey, smul_mul']
      ac_rfl
    · simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, smul_mul', fx, fy, map_mul]
      ac_rfl
  inv_mem' := by
    rintro x ⟨hx, ex, fx⟩
    refine ⟨hx.inv, fun σ τ => ?_, fun σ => ?_⟩
    · simp only [Prod.fst_inv, Pi.inv_apply, ex, mul_inv, smul_inv']
    · simp only [Prod.snd_inv, Prod.fst_inv, Pi.inv_apply, smul_inv', fx, mul_inv, map_inv]

/-- Coboundary of an adelic zero-cochain. -/
def boundary : AdelicT ι i →* adelicZ ι i where
  toFun a := ⟨(fun σ => (σ • a) / a, isogeny ι i Ā a),
    (continuous_id.smul continuous_const).div' continuous_const, by
      intro σ τ
      dsimp
      rw [mul_smul, smul_div']
      rw [mul_comm, div_mul_div_cancel], by
      intro σ
      dsimp
      rw [map_div, isogeny_smul, div_mul_cancel]⟩
  map_one' := by apply Subtype.ext; simp [funext_iff]
  map_mul' a b := by
    apply Subtype.ext
    refine Prod.ext (funext fun σ => ?_) (map_mul (isogeny ι i Ā) a b)
    change (σ • (a * b)) / (a * b) = (σ • a) / a * ((σ • b) / b)
    rw [smul_mul', div_mul_div_comm]

/-- Adelic first hypercohomology of the two-term resolution. -/
abbrev adelicH := adelicZ ι i ⧸ (boundary ι i).range

/-- Passage to adelic cohomology. -/
def cls : adelicZ ι i →* adelicH ι i := QuotientGroup.mk' _

/-- Principal embedding on continuous cocycles. -/
def embedZ : globalZ ι i →* adelicZ ι i where
  toFun z := ⟨(fun σ => principalEmbed ι i (z.val σ), 1),
    (show Continuous (principalEmbed ι i) from continuous_of_discreteTopology).comp z.property.1, by
      intro σ τ
      dsimp
      rw [z.property.2, map_mul, principalEmbed_smul], by
      intro σ
      dsimp
      rw [isogeny_principalEmbed, smul_one, one_mul]⟩
  map_one' := by apply Subtype.ext; simp [funext_iff]
  map_mul' x y := by apply Subtype.ext; simp [funext_iff]

/-- Comparison from global cocycles to adelic classes. -/
def compare : globalZ ι i →* adelicH ι i := (cls ι i).comp (embedZ ι i)

variable {ι i} {j : Index F}

/-- Regard a cocycle in the two-component notation as a group element. -/
def ofCocycle (E : LevelOneCocycle ι i) : adelicZ ι i :=
  ⟨(E.t, E.u), E.continuous_t, E.closed, E.compatible⟩

/-- Recover the two components of an adelic cocycle. -/
def toCocycle (x : adelicZ ι i) : LevelOneCocycle ι i :=
  ⟨x.val.1, x.val.2, x.property.1, x.property.2.1, x.property.2.2⟩

/-- Transition on global cocycles. -/
def downGlobal (ι : PlaceEmbeddings F (AlgebraicClosure F)) (h : i ≤ j) : globalZ ι j →* globalZ ι i where
  toFun z := ⟨fun σ => LevelPoints.transition ι (AlgebraicClosure F) h (z.val σ),
    continuous_of_discreteTopology.comp z.property.1, by
      intro σ τ
      dsimp
      rw [z.property.2, map_mul, LevelPoints.transition_smul]⟩
  map_one' := by apply Subtype.ext; funext σ; exact map_one _
  map_mul' _ _ := by apply Subtype.ext; funext σ; exact map_mul _ _ _

/-- Transition on adelic cocycles. -/
def downZ (ι : PlaceEmbeddings F (AlgebraicClosure F)) (h : i ≤ j) : adelicZ ι j →* adelicZ ι i where
  toFun x := ofCocycle ((toCocycle x).down h)
  map_one' := by
    apply Subtype.ext
    exact Prod.ext (funext fun σ => map_one (downT ι Ā h)) (map_one (downU ι Ā h))
  map_mul' x y := by
    apply Subtype.ext
    exact Prod.ext (funext fun σ => map_mul (downT ι Ā h) (x.val.1 σ) (y.val.1 σ))
      (map_mul (downU ι Ā h) _ _)

theorem downZ_boundary (h : i ≤ j) (a : AdelicT ι j) :
    downZ ι h (boundary ι j a) = boundary ι i (downT ι Ā h a) := by
  apply Subtype.ext
  refine Prod.ext (funext fun σ => ?_) (downU_isogeny ι Ā h a)
  change downT ι Ā h ((σ • a) / a) = _
  rw [map_div, downT_smul]
  rfl

theorem downZ_embedZ (h : i ≤ j) (z : globalZ ι j) :
    downZ ι h (embedZ ι j z) = embedZ ι i (downGlobal ι h z) := by
  apply Subtype.ext
  exact Prod.ext (funext fun σ => downT_principalEmbed h (z.val σ)) (map_one (downU ι Ā h))

/-- Transition on adelic hypercohomology. -/
def downH (ι : PlaceEmbeddings F (AlgebraicClosure F)) (h : i ≤ j) : adelicH ι j →* adelicH ι i :=
  QuotientGroup.map _ _ (downZ ι h) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (downZ_boundary h a).symm⟩)

theorem downH_cls (h : i ≤ j) (x : adelicZ ι j) :
    downH ι h (cls ι j x) = cls ι i (downZ ι h x) := rfl

theorem downH_compare (h : i ≤ j) (z : globalZ ι j) :
    downH ι h (compare ι j z) = compare ι i (downGlobal ι h z) :=
  congrArg (cls ι i) (downZ_embedZ h z)

theorem cls_surjective (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) :
    Function.Surjective (cls ι i) := QuotientGroup.mk'_surjective _

theorem cls_eq_one (x : adelicZ ι i) : cls ι i x = 1 ↔ ∃ a, boundary ι i a = x :=
  QuotientGroup.eq_one_iff _

theorem cls_eq (x y : adelicZ ι i) : cls ι i x = cls ι i y ↔ ∃ a, boundary ι i a = x / y := by
  rw [← div_eq_one, ← map_div, cls_eq_one]

end Langlands.Endoscopy.Rigid.Global.LevelFirst
