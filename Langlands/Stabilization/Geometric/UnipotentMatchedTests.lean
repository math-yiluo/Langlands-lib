import Langlands.Stabilization.Geometric.UnipotentGoodPlace

/-! # Evaluation of a projected flag on matched tests

Work at the original places. Project a stable vector of a proper auxiliary
onto the identity part and evaluate before and after transfer. Evaluate
the Levi terms by taking constant terms of the matched tests.
-/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

namespace AuxiliaryTransfer

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (E : AuxiliaryTransfer D) {p : ζ.Part V} {q : E.character.Part V}

/-- The image of a stable basis element over `q` either lies over `p` or
is absent. This is the forward direction on semisimple parts. -/
def MapsPart (q : E.character.Part V) (p : ζ.Part V) : Prop :=
  ∀ j (hj : (⟨q,j⟩ : E.basis.ΔE) ∈ E.basis.Δ) d,
    E.image ⟨⟨q,j⟩,hj⟩ = some d → d.1 = p

theorem project_basis (p : ζ.Part V) (q : E.character.Part V) (j : E.basis.delta q) :
    E.project p q (E.basis.B q j) = E.imageVector p ⟨q,j⟩ := by
  simp [project]

theorem project_eval (hmatch : E.MatchesBasis) (hspan : E.basis.StableSpan)
    (hp : E.MapsPart q p) {f : T.space} {g : E.tests.space} (hg : E.Match f g)
    (d : E.basis.U q) (hd : E.basis.stablyNull ≤ LinearMap.ker d.val) :
    (E.project p q d).val f = d.val g := by
  have hs := (hspan q d).mp hd
  clear hd
  let ev : E.basis.U q →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ f).comp ((D.U p).subtype.comp (E.project p q))
  let ev' : E.basis.U q →ₗ[ℂ] ℂ := (LinearMap.applyₗ g).comp (E.basis.U q).subtype
  change ev d = ev' d
  induction hs using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]
  | mem _ h =>
    obtain ⟨j, hj, rfl⟩ := h
    let u : ↥E.basis.Δ := ⟨⟨q,j⟩,hj⟩
    change (E.project p q (E.basis.B q j)).val f = E.basis.endoscopic u.val g
    rw [E.project_basis, hmatch f g hg u]
    cases he : E.image u with
    | none =>
      have hz : E.imageVector p ⟨q,j⟩ = 0 := by
        by_contra hn
        obtain ⟨_, i, hi⟩ := E.image_of_imageVector_ne_zero hn
        cases he.symm.trans hi
      rw [hz]
      rfl
    | some y =>
      obtain ⟨s,i⟩ := y
      have hy : s = p := hp j hj _ he
      subst s
      rw [E.imageVector_of_image u i he]
      rfl

end AuxiliaryTransfer

variable {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}

namespace LeviInduction

variable (I : LeviInduction A)

/-- Support of induction of a unipotent class. -/
def SupportedAt (p : A.ζ.Part A.V) : Prop :=
  ∀ μ ∈ I.M.D.Γunip, ∀ q, q ≠ p → I.indΓ μ q = 0

theorem indΔ_eval (hs : I.SupportedAt p)
    (hp : ∀ μ, I.indΓ μ p ≠ 0 → μ ∈ I.M.D.Γunip)
    {f : A.T.space} {g : I.M.T.space} (hg : I.constantTerm f g) (δ : I.M.D.ΔE) :
    (I.indΔ δ p).val f =
      if I.M.ζ.IsUnipotentPart I.M.V δ.1 then I.M.D.endoscopic δ g else 0 := by
  let ev : A.D.U p →ₗ[ℂ] ℂ := (LinearMap.applyₗ f).comp (A.D.U p).subtype
  let ev' : I.M.D.U δ.1 →ₗ[ℂ] ℂ := (LinearMap.applyₗ g).comp (I.M.D.U δ.1).subtype
  change ev ((I.M.D.transfer δ).sum fun μ a => a • I.indΓ μ p) = _
  rw [DistributionBasis.transfer, Finsupp.sum_embDomain, Finsupp.sum, map_sum]
  split
  · rename_i h
    change _ = ev' (I.M.D.B δ.1 δ.2)
    conv_rhs => rw [← (I.M.D.A δ.1).linearCombination_repr (I.M.D.B δ.1 δ.2),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul]
    apply congrArg (_ • ·)
    let μ : I.M.D.Γ := ⟨δ.1, j⟩
    change (I.indΓ μ p).val f = I.M.D.invariant μ g
    rw [← I.evaluates f g hg μ, finsum_eq_single _ p]
    intro q hq
    rw [hs μ ((I.M.D.mem_Γunip_iff_part μ).mpr h) q hq]
    rfl
  · rename_i h
    apply Finset.sum_eq_zero
    intro j _
    have hz : I.indΓ ⟨δ.1, j⟩ p = 0 := by
      by_contra hn
      exact h ((I.M.D.mem_Γunip_iff_part _).mp (hp _ hn))
    simp only [Function.Embedding.sigmaMk_apply, hz, smul_zero, map_zero]

end LeviInduction

namespace CoefficientCase
variable [DecidableEq (Place F)] {S : Finset (Place F)}

namespace StableLevel

variable (R : StableLevel A p S)

structure ConstantTerms (f : A.T.space) where
  test : ∀ i, (R.L.levi i).M.T.space
  law : ∀ i, (R.L.levi i).constantTerm f (test i)

def constantTerms (f : A.T.space) : R.ConstantTerms f where
  test i := ((R.L.levi i).exists_term f).choose
  law i := ((R.L.levi i).exists_term f).choose_spec

variable {R} {f : A.T.space} (T : R.ConstantTerms f)

/-- Uninduced evaluations on the test itself and on its constant terms,
restricted to the identity part. -/
def ConstantTerms.value : R.Q.Term → ℂ
  | .inl x =>
    let d := (R.X.full.factors x).1
    if d.1 = p then A.D.endoscopic d f else 0
  | .inr ⟨i,x⟩ =>
    let d := ((R.X.sub i).factors x).1
    let M := (R.L.levi i).M
    if M.ζ.IsUnipotentPart M.V d.1 then M.D.endoscopic d (T.test i) else 0

theorem ConstantTerms.image_eval (hs : ∀ i, (R.L.levi i).SupportedAt p) (x : R.Q.Term) :
    (R.Q.image x).val f = T.value x := by
  rcases x with x | ⟨i,x⟩
  · change (A.transferImage (A.projectΓ p) (R.X.full.factors x).1).val f = _
    rw [ConstantTerms.value]
    generalize (R.X.full.factors x).1 = d
    rcases d with ⟨q,j⟩
    by_cases h : q = p
    · subst q
      rw [A.transferImage_projectΓ]
      simp [DistributionBasis.endoscopic]
    · rw [A.transferImage_projectΓ_of_ne p q h]
      simp [h]
  · exact (R.L.levi i).indΔ_eval (hs i) (R.Q.induction i) (T.law i) _

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- At the original places, matching and support on the auxiliary groups
and induction support for the base group. -/
structure TestLaws : Prop where
  supported : ∀ i, (R.L.levi i).SupportedAt p
  matching : A.C.proper.Matches
  forward : ∀ e, (A.C.proper.aux e).MapsPart (H.q e) p
  span : ∀ e, (A.C.proper.aux e).basis.StableSpan
  stable : ∀ e, (K e).StabilityInputs

structure Matched (f : A.T.space) where
  base : R.ConstantTerms f
  test : ∀ e, (A.C.proper.aux e).tests.space
  law : ∀ e, (A.C.proper.aux e).Match f (test e)
  aux : ∀ e, (K e).ConstantTerms (test e)

variable {H R K} {f : A.T.space}

def TestLaws.matched (L : H.TestLaws R K) (f : A.T.space) : H.Matched R K f where
  base := R.constantTerms f
  test e := ((L.matching e).1.1 f).choose
  law e := ((L.matching e).1.1 f).choose_spec
  aux e := (K e).constantTerms _

def Matched.flagValue (T : H.Matched R K f) : H.Flag R K → ℂ
  | .inl ⟨e,x⟩ => (T.aux e).value x.val
  | .inr x => T.base.value x.val.val

theorem Matched.flag_eval (T : H.Matched R K f) (L : H.TestLaws R K)
    (hk : ∀ e x, (K e).Q.StableSource x) (y : H.Flag R K) :
    (H.flagImage R K y).val f = T.flagValue y := by
  rcases y with ⟨e,x⟩ | x
  · exact ((A.C.proper.aux e).project_eval (L.matching e).2 (L.span e) (L.forward e)
      (T.law e) _ ((K e).image_stable (L.stable e) (hk e) x)).trans
      ((T.aux e).image_eval (fun i => ((L.stable e).2 i).2.2) x.val)
  · exact T.base.image_eval L.supported x.val.val

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
