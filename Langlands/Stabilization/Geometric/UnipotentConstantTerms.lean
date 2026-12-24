import Langlands.Stabilization.Geometric.UnipotentFlagComparison
import Langlands.Stabilization.Geometric.UnipotentSystemSources

/-! # Stable transfer of constant terms in the flag comparison -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- A test at the original places, with the image of the local index after
restriction to the identity part. An absent image contributes zero. -/
structure OriginalFactor (F : Type u) [Field F] [NumberField F] where
  A : GeometricSetting F
  f : A.T.space
  image : Option A.D.ΔE

/-- The stable Levi test and the index common to an orbit. -/
structure StableFactor (F : Type u) [Field F] [NumberField F] where
  A : GeometricSetting F
  f : A.T.space
  δ : ↥A.D.Δ

def StableFactor.eval : Option (StableFactor F) → ℂ
  | none => 0
  | some t => t.A.D.endoscopic t.δ.val t.f

namespace OriginalFactor

def eval (x : OriginalFactor F) : ℂ :=
  match x.image with
  | none => 0
  | some d => x.A.D.endoscopic d x.f

/-- Transfer to a common stable test, allowing changes of representative
in the stable quotient. A zero term may also come from an absent image. -/
inductive Represents : OriginalFactor F → Option (StableFactor F) → Prop
  | absent (A : GeometricSetting F) (f : A.T.space) : Represents ⟨A,f,none⟩ none
  | direct {A : GeometricSetting F} {f g : A.T.space} (d : ↥A.D.Δ)
      (h : f - g ∈ A.D.stablyNull) : Represents ⟨A,f,some d.val⟩ (some ⟨A,g,d⟩)
  | transfer {A : GeometricSetting F} {f : A.T.space} (E : AuxiliaryTransfer A.D)
      (hb : E.MatchesBasis) {g g' : E.tests.space} (hm : E.Match f g)
      (d : ↥E.basis.Δ) (h : g - g' ∈ E.basis.stablyNull) :
      Represents ⟨A,f,E.image d⟩ (some ⟨A.auxiliary E,g',d⟩)
  | null {x : OriginalFactor F} {t : StableFactor F} (h : Represents x (some t))
      (hz : t.f ∈ t.A.D.stablyNull) : Represents x none

private theorem stable_congr {A : GeometricSetting F} {f g : A.T.space} (d : ↥A.D.Δ)
    (h : f - g ∈ A.D.stablyNull) : A.D.endoscopic d.val f = A.D.endoscopic d.val g := by
  have he : A.D.endoscopic d.val (f - g) = 0 := d.property h
  rwa [map_sub, sub_eq_zero] at he

theorem Represents.eval_eq {x : OriginalFactor F} {t : Option (StableFactor F)}
    (h : x.Represents t) : x.eval = StableFactor.eval t := by
  induction h with
  | absent => rfl
  | direct d h => exact stable_congr d h
  | @transfer A f E hb g g' hm d h =>
    have hs := (hb f g hm d).symm.trans (stable_congr (A := A.auxiliary E) d h)
    cases he : E.image d <;> rw [he] at hs <;> exact hs
  | @null x t _ hz ih => exact ih.trans (show t.A.D.endoscopic t.δ.val t.f = 0 from t.δ.property hz)

end OriginalFactor

namespace CoefficientCase

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}
    {S : Finset (Place F)} {R : StableLevel A p S} {f : A.T.space}

namespace StableLevel.ConstantTerms

variable (T : R.ConstantTerms f)

def factor : R.Q.Term → OriginalFactor F
  | .inl x =>
    let d := (R.X.full.factors x).1
    ⟨A.setting, f, if d.1 = p then some d else none⟩
  | .inr ⟨i,x⟩ =>
    let d := ((R.X.sub i).factors x).1
    let M := (R.L.levi i).M
    ⟨M.setting, T.test i, if M.ζ.IsUnipotentPart M.V d.1 then some d else none⟩

theorem factor_eval (x : R.Q.Term) : (T.factor x).eval = T.value x := by
  rcases x with x | ⟨i,x⟩
  · simp only [factor, value]
    split_ifs <;> rfl
  · simp only [factor, value]
    split_ifs <;> rfl

end StableLevel.ConstantTerms

namespace IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    (T : H.Matched R K f)

def Matched.flagFactor : H.Flag R K → OriginalFactor F
  | .inl ⟨e,x⟩ => (T.aux e).factor x.val
  | .inr x => T.base.factor x.val.val

theorem Matched.factor_eval (y : H.Flag R K) : (T.flagFactor y).eval = T.flagValue y := by
  rcases y with ⟨e,x⟩ | x
  · exact (T.aux e).factor_eval x.val
  · exact T.base.factor_eval x.val.val

variable (q : FinitePlace F) (P : FlagOrbits R.Q.Term (H.Flag R K))

/-- The original Levi constant terms and those of the transferred tests
admit a common stable representative for every retained orbit. -/
structure CommonTransfers where
  target : P.Orbit → Option (StableFactor F)
  product : ∀ x b, P.orbit x = some b → (T.base.factor x).Represents (target b)
  flag : ∀ y z, P.flag y = some z → (T.flagFactor y).Represents (target z.1)
  omitProduct : ∀ x, P.orbit x = none →
    Nonempty (RamifiedIntegral q (R.Q.integral x)) ∨ (T.base.factor x).Represents none
  omitFlag : ∀ y, P.flag y = none →
    H.flagIntegral R K y = 0 ∨ (T.flagFactor y).Represents none

variable {T q P}

theorem CommonTransfers.matches (C : CommonTransfers T q P) : H.MatchesTerms R K q P f T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hn
    rw [← T.base.factor_eval]
    exact ((C.omitProduct x hx).resolve_left hn).eval_eq
  · intro y hy hn
    rw [← T.factor_eval]
    exact ((C.omitFlag y hy).resolve_left hn).eval_eq
  · intro x b hx
    rw [← T.base.factor_eval, ← T.base.factor_eval]
    exact (C.product x b hx).eval_eq.trans (C.product _ _ (P.orbit_rep b)).eval_eq.symm
  · intro y z hy
    rw [← T.factor_eval, ← T.base.factor_eval]
    exact (C.flag y z hy).eval_eq.trans (C.product _ _ (P.orbit_rep z.1)).eval_eq.symm

theorem TestLaws.matchesTerms (L : H.TestLaws R K)
    (h : ∀ f, Nonempty (CommonTransfers (L.matched f) q P)) :
    ∀ f, ∃ T : H.Matched R K f, H.MatchesTerms R K q P f T :=
  fun f => ⟨L.matched f, (h f).some.matches⟩

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
