import Langlands.Endoscopy.Classical.ReflectionMixed
import Langlands.Endoscopy.GenericIntertwining.RestrictionGamma
import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsProof

/-! # Induced rectangular grade in Artin conventions -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Tower
open Matrix Parameter Parameter.LocalKind GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne NonabelianSystem.DeligneHenniart
open Representation

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ}
  (X : LRep nonarchimedean (weilSubgroup F E) m)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)

def grade : GradedPair.{u,u} F E where
  weight := 1
  positive := Nat.zero_lt_one
  pair := artinFactorPair F E (mixedL X Y)
  cont := artinFactorPair_continuous F E _

def inducedGrade := GradedPair.induced F (baseExtension F) E bot_le (grade X Y)

theorem dimension : GradedPair.dimension F E (grade X Y) = m*n := by
  change Module.finrank ℂ (Module.Dual ℂ (ULift.{u} (Fin (m*n) → ℂ))) = _
  rw [Subspace.dual_finrank_eq, ULift.moduleEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

def geometric := inducedPair F (baseExtension F) E bot_le (geometricPair.{u,u} F E (mixedL X Y))

/-- The additional dual is the switch to geometric Frobenius in the local factor. -/
def artinEquiv : WeilDeligneRepresentation.Equiv (inducedGrade X Y).pair (geometric X Y).dual :=
  PairInduction.dualInduction (ν := (normCharacter F (baseExtension F)).toMonoidHom) (sub F E)
    (WeilDeligneRepresentation.restrict (nestedWeilEquiv F (baseExtension F) E bot_le).toMonoidHom
      (geometricPair.{u,u} F E (mixedL X Y)))

abbrev rectangular := mixed (X.val.comp (project F E)) (Y.val.comp (project F E))
abbrev sections := coindV (langlands F E).subtype (rectangular X Y)

def graph (F : PadicField.{u} p) : base F →* base F × SL₂ :=
  (MonoidHom.id _).prod (geometricNorm F (baseExtension F)).diagonal

/-- Evaluate on the graph of the geometric norm and flatten. -/
def evaluate : sections X Y →ₗ[ℂ] geometric X Y where
  toFun f := ⟨fun w => ULift.up (flatten m n (f.val (graph F w))), by
    intro h w
    let k : langlands F E := ⟨graph F h.val, h.property⟩
    apply ULift.ext
    change flatten m n (f.val (graph F (h.val*w))) = _
    rw [map_mul, show graph F h.val = (langlands F E).subtype k from rfl, f.property]
    exact flatten_mixed X Y (project F E k) _⟩
  map_add' f g := by
    apply Subtype.ext
    funext w
    apply ULift.ext
    exact map_add (flatten m n) _ _
  map_smul' z f := by
    apply Subtype.ext
    funext w
    apply ULift.ext
    exact map_smul (flatten m n) z _

theorem evaluate_injective : Function.Injective (evaluate X Y) := by
  intro f g h
  apply Subtype.ext
  funext x
  have e : f.val (graph F x.1) = g.val (graph F x.1) := by
    apply (flatten m n).injective
    exact congrArg (fun a : geometric X Y => (a.val x.1).down) h
  let k : langlands F E := ⟨(1, x.2 * (graph F x.1).2⁻¹), (sub F E).one_mem⟩
  have he : (langlands F E).subtype k * graph F x.1 = x := by
    apply Prod.ext
    · exact one_mul x.1
    · exact inv_mul_cancel_right x.2 _
  exact (congrArg f.val he.symm).trans ((f.property k _).trans
    ((congrArg (rectangular X Y k) e).trans ((g.property k _).symm.trans (congrArg g.val he))))

private theorem index_ne_zero : (langlands F E).index ≠ 0 := by
  rw [index_langlands, ← index_sub]
  exact Subgroup.FiniteIndex.index_ne_zero

private theorem dim_sections : Module.finrank ℂ (sections X Y) =
    Module.finrank ℂ (geometric X Y) := by
  let _ : (langlands F E).FiniteIndex := ⟨index_ne_zero⟩
  let A := FiniteRepresentation.of (rectangular X Y)
  have h := FiniteRepresentation.rank_induce (langlands F E) A
  have h' := WeilDeligneRepresentation.rank_induce (ν := (normCharacter F (baseExtension F)).toMonoidHom)
    (sub F E) (WeilDeligneRepresentation.restrict (nestedWeilEquiv F (baseExtension F) E bot_le).toMonoidHom
      (geometricPair.{u,u} F E (mixedL X Y)))
  refine h.trans (Eq.trans ?_ h'.symm)
  rw [index_langlands, index_sub]
  congr 1
  exact ((flatten m n).trans ULift.moduleEquiv.symm).finrank_eq

def evaluateEquiv : sections X Y ≃ₗ[ℂ] geometric X Y := by
  letI : (langlands F E).FiniteIndex := ⟨index_ne_zero⟩
  letI : Module.Finite ℂ (sections X Y) :=
    FiniteRepresentation.finite_coindV _ (FiniteRepresentation.of (rectangular X Y))
  exact LinearEquiv.ofInjectiveOfFinrankEq (evaluate X Y) (evaluate_injective X Y) (dim_sections X Y)

theorem evaluate_weil (f : sections X Y) (w : base F) :
    evaluateEquiv X Y (coind (langlands F E).subtype (rectangular X Y) (graph F w) f) =
      (geometric X Y).representation w (evaluateEquiv X Y f) := by
  apply Subtype.ext
  funext t
  change ULift.up (flatten m n (f.val (graph F t * graph F w))) =
    ULift.up (flatten m n (f.val (graph F (t*w))))
  rw [map_mul]


private theorem root_shift (w : base F) (z : ℂ) :
    graph F w * (1,deligneRoot z) =
      (1,deligneRoot ((normCharacter F (baseExtension F) w : ℂ) * z)) * graph F w := by
  let ν := geometricNorm F (baseExtension F)
  have e : (ν.half w : ℂ)^2 = (normCharacter F (baseExtension F) w : ℂ) := by
    rw [← Complex.ofReal_pow, show ν.half w = Real.sqrt (ν.norm w) from rfl,
      Real.sq_sqrt (ν.positive w).le]
    exact (geometricNorm_spec F (baseExtension F) w).symm
  rw [← e]
  apply Prod.ext
  · exact (mul_one _).trans (one_mul _).symm
  · exact diagonal_root (ν.half w) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne') z

private theorem root_eval (f : sections X Y) (w : base F) (z : ℂ) :
    ((evaluateEquiv X Y
      (coind (langlands F E).subtype (rectangular X Y) (1,deligneRoot z) f)).val w).down =
      rootAction (mixedL X Y) ((normCharacter F (baseExtension F) w : ℂ) * z) *ᵥ
        ((evaluateEquiv X Y f).val w).down := by
  change flatten m n (f.val (graph F w * (1,deligneRoot z))) = _
  let k : langlands F E := ⟨(1,deligneRoot ((normCharacter F (baseExtension F) w : ℂ) * z)),
    (sub F E).one_mem⟩
  rw [root_shift]
  change flatten m n (f.val ((langlands F E).subtype k * graph F w)) = _
  rw [f.property]
  exact flatten_mixed X Y (project F E k) _

private theorem root_derivative (v : Fin (m*n) → ℂ) (i : Fin (m*n)) (c : ℂ) :
    HasDerivAt (fun z => (rootAction (mixedL X Y) (c*z) *ᵥ v) i)
      (c * (deligneMonodromy (mixedL X Y) *ᵥ v) i) 0 := by
  have hd : HasDerivAt (fun z => (rootAction (mixedL X Y) z *ᵥ v) i)
      ((deligneMonodromy (mixedL X Y) *ᵥ v) i) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_rootAction (mixedL X Y) i j).mul_const (v j)
  have h : HasDerivAt (fun z => (rootAction (mixedL X Y) z *ᵥ v) i)
      ((deligneMonodromy (mixedL X Y) *ᵥ v) i) (c * 0) := by simpa using hd
  simpa only [Function.comp_def, mul_one, mul_comm c ((deligneMonodromy _ *ᵥ _) _)] using
    h.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_mul c)

/-- The derivative in induced coordinates has the norm weight in `inducedPair`. -/
theorem evaluate_monodromy (f : sections X Y) (w : base F) (i : Fin (m*n)) :
    HasDerivAt (fun z => ((evaluateEquiv X Y
      (coind (langlands F E).subtype (rectangular X Y) (1,deligneRoot z) f)).val w).down i)
        ((((geometric X Y).monodromy (evaluateEquiv X Y f)).val w).down i) 0 := by
  have he (z : ℂ) := congrFun (root_eval X Y f w z) i
  rw [funext he]
  exact root_derivative X Y ((evaluateEquiv X Y f).val w).down i (normCharacter F (baseExtension F) w : ℂ)

/-- Arthur specialization in the first block, with a general residual parameter. -/
def associatedGrade (A : ARep nonarchimedean (weilSubgroup F E) m)
    (B : LRep nonarchimedean (weilSubgroup F E) n) := grade (associatedArtinRep A) B

theorem associated_action (A : ARep nonarchimedean (weilSubgroup F E) m)
    (B : ARep nonarchimedean (weilSubgroup F E) n) (w : weilSubgroup F E)
    (d : SL₂) (P : Mat (Fin m) (Fin n)) :
    ((mixedL (associatedArtinRep A) (associatedArtinRep B)).val (w,d)).val *ᵥ flatten m n P =
      flatten m n ((A.val ((w,d),(artinNorm F E).diagonal w)).val * P *
        (B.val ((w,d),(artinNorm F E).diagonal w)).inv) :=
  (flatten_mixed (associatedArtinRep A) (associatedArtinRep B) (w,d) P).symm

end Langlands.Endoscopy.ClassicalReflection.Tower
