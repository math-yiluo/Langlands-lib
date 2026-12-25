import Langlands.Stabilization.Conventions.BasedLeviStatement
import Langlands.TraceFormula.TwistedParabolic.ProjectionProof

/-! # The determinant spaces in the split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
open TraceFormula.TwistedParabolic

private theorem period_complement {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] E) (n : ℕ) (hn : 0 < n)
    (hp : ∀ x, e^[n] x = x) :
    IsCompl (LinearMap.range (e.toLinearMap - 1)) (LinearMap.ker (e.toLinearMap - 1)) := by
  let f := e.toLinearMap - 1
  have hd : Disjoint f.range f.ker := by
    rw [Submodule.disjoint_def]
    rintro y ⟨x,hx⟩ hy
    have hfix : e y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    have he : e x = y + x := sub_eq_iff_eq_add.mp hx
    have hk (k : ℕ) : e^[k] x = k • y + x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, hfix, he, succ_nsmul, add_assoc]
    have hny : n • y = 0 := add_right_cancel ((hk n).symm.trans ((hp x).trans (zero_add x).symm))
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hny
    exact (smul_eq_zero.mp hny).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  exact ⟨hd, codisjoint_iff.mpr
    (Submodule.eq_top_of_disjoint _ _ f.finrank_range_add_finrank_ker.ge hd)⟩

private theorem realize {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A C R W : Submodule ℝ E) (φ π : E →ₗ[ℝ] E) (isId stable : Prop)
    (hc : C ≤ A) (hd : Disjoint C R)
    (proj : ∀ x ∈ A, π x ∈ C ∧ x - π x ∈ R)
    (inj : Function.Injective φ) (pres : ∀ x ∈ C, φ x ∈ C)
    (fix : ∀ x, x ∈ W ↔ x ∈ C ∧ φ x = x)
    (ident : isId → ∀ x, φ x = x)
    (levi : stable → (∀ x ∈ A, φ x ∈ A) ∧ (∀ x ∈ R, φ x ∈ R)) :
    ∃ S : TwistedLeviSpaces A, S.Realizes A C R W φ π isId stable := by
  let U := C.comap A.subtype
  let N := R.comap A.subtype
  let p (x : A) : A := ⟨π x.val, hc (proj x.val x.property).1⟩
  have pu (x : A) : p x ∈ U := (proj x.val x.property).1
  have pn (x : A) : x - p x ∈ N := (proj x.val x.property).2
  have split : IsCompl U N := by
    constructor
    · exact Submodule.disjoint_def.mpr fun x h k =>
        Subtype.ext (Submodule.disjoint_def.mp hd x.val h k)
    · rw [codisjoint_iff, eq_top_iff]
      exact fun x _ => Submodule.mem_sup.mpr ⟨_, pu x, _, pn x, add_sub_cancel _ _⟩
  let t : U →ₗ[ℝ] U :=
    let a := (φ.comp (A.subtype.comp U.subtype)).codRestrict A (fun x => hc (pres _ x.property))
    a.codRestrict U (fun x => pres _ x.property)
  have ht : Function.Injective t := fun _ _ h =>
    Subtype.ext (Subtype.ext (inj (congrArg (fun z : U => z.val.val) h)))
  let e := LinearEquiv.ofBijective t ⟨ht, LinearMap.injective_iff_surjective.mp ht⟩
  let S : TwistedLeviSpaces A := ⟨U, N, split.symm, e⟩
  refine ⟨S, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change x ∈ (LinearMap.ker (e.toLinearMap - 1)).map U.subtype ↔ x.val ∈ W
    rw [fix]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hey : e y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
      exact ⟨y.property, congrArg (fun z : U => z.val.val) hey⟩
    · rintro ⟨hx,hφ⟩
      exact ⟨⟨x,hx⟩, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (Subtype.ext (Subtype.ext hφ))), rfl⟩
  · intro x
    have h : p x + (x - p x) = x := add_sub_cancel _ _
    change (Submodule.projectionOnto U N split x).val.val = π x.val
    conv_lhs => rw [← h, map_add, Submodule.projectionOnto_apply_of_mem_left _ (pu x),
      Submodule.projectionOnto_apply_of_mem_right _ (pn x), add_zero]
  · intro h
    exact LinearEquiv.ext fun x => Subtype.ext (Subtype.ext (ident h _))
  · intro n hn hp
    refine period_complement e n hn fun x => ?_
    have iter (k : ℕ) : (e^[k] x).val.val = φ^[k] x.val.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg φ ih
    exact Subtype.ext (Subtype.ext ((iter n).trans (hp _ x.property)))
  · intro hs
    obtain ⟨ha,hr⟩ := levi hs
    exact ⟨φ.restrict ha, ⟨fun x hx => hr x.val hx, fun _ => rfl⟩, fun _ => rfl⟩

open TraceFormula.TwistedParabolic.ProjectionProof

theorem basedLevi : BasedLeviStatement.{u} := by
  intro F _ G _ hG T i _ hi ν hν D θ b J hJ
  let Δ := simpleRelativeRoots i ν
  have hΔ : Δ ⊆ simpleRelativeRoots i ν := Set.Subset.rfl
  have hc : aSpace T Δ ≤ aSpace T J := fun x hx => (mem_rootAnnihilator J x).mpr
    fun a ha => (mem_rootAnnihilator Δ x).mp hx a (hJ ha)
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  refine ⟨inferInstance, realize _ _ _ _ _ _ _ _ hc
    (disjoint_aSpace_relativeSpace hG hi hν D hJ hΔ) ?_
    (cocharacterRealCongr b.torus).injective (map_aSpace b (image_simple b)) ?_ ?_ ?_⟩
  · intro x hx
    have h := levelProjection_mem_rootAnnihilator hG hi D hν hΔ x
    exact ⟨h, (aSpace T J).sub_mem hx (hc h), sub_levelProjection_mem_span hG hi D Δ x⟩
  · exact fun x => and_congr_right fun _ => mem_fixed b x
  · intro he x
    subst θ
    exact (mem_fixed b x).mp (by rw [(identity b).2]; exact Submodule.mem_top)
  · intro hs
    exact ⟨map_aSpace b hs, fun x hx => ⟨map_aSpace b hs x hx.1,
      map_span hG hi D b hΔ (image_simple b) x hx.2⟩⟩

end Langlands.Stabilization.Conventions
