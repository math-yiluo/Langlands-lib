import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicIntertwiner
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviRestriction
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Cyclic restriction to a spherical subrepresentation -/

noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u

namespace Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {σ : CyclicBorelAction B} {V I : SmoothRep.{0, u, u} ℂ G}
  {A : σ.Intertwiner V} {AI : σ.Intertwiner I}

theorem IsCyclicSubquotient.isSubquotient (h : σ.IsCyclicSubquotient A AI) : V.IsSubquotient I := by
  obtain ⟨S, _, i, p, hi, hp, _⟩ := h
  exact SmoothRep.isSubquotient_iff_exists.mpr ⟨S, i, p, hi, hp⟩

theorem isCyclicSubquotient_of_embedding (i : V ⟶ I) (hi : Function.Injective (SmoothRep.hom i))
    (he : ∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x)) :
    σ.IsCyclicSubquotient A AI :=
  ⟨V, A, i, 𝟙 V, hi, Function.surjective_id, fun x => ⟨he x, rfl⟩⟩

namespace Intertwiner

variable (AI : σ.Intertwiner I) (i : V ⟶ I)

/-- The subrepresentation of vectors whose image under the cyclic action stays in the image
of the given morphism. -/
def stablePreimage : Subrepresentation V.representation where
  toSubmodule := (SmoothRep.hom i).range.toSubmodule.comap
    (AI.equiv.toLinearMap.comp (SmoothRep.hom i).toLinearMap)
  apply_mem_toSubmodule := by
    intro g x hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨V.representation (σ.automorphism g) y, ?_⟩
    change SmoothRep.hom i (V.representation (σ.automorphism g) y) =
      AI.equiv (SmoothRep.hom i (V.representation g x))
    change SmoothRep.hom i y = AI.equiv (SmoothRep.hom i x) at hy
    rw [Representation.IntertwiningMap.isIntertwining, hy,
      Representation.IntertwiningMap.isIntertwining]
    exact (LinearMap.congr_fun (AI.equiv.isIntertwining' g) _).symm

/-- An irreducible subrepresentation containing a nonzero vector fixed by the generator
is stable under it, and inherits a cyclic action. -/
theorem exists_restriction (hi : Function.Injective (SmoothRep.hom i)) (hirr : V.IsIrreducible)
    (hfix : ∃ v : V, v ≠ 0 ∧ AI.equiv (SmoothRep.hom i v) = SmoothRep.hom i v) :
    ∃ A : σ.Intertwiner V, ∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x) := by
  have htop : AI.stablePreimage i = ⊤ := by
    rcases hirr.eq_bot_or_eq_top (AI.stablePreimage i) with h | h
    · obtain ⟨v, hv, he⟩ := hfix
      have hm : v ∈ (AI.stablePreimage i).toSubmodule := ⟨v, he.symm⟩
      rw [h] at hm
      exact (hv hm).elim
    · exact h
  let f := (SmoothRep.hom i).toLinearMap
  let e := LinearEquiv.ofInjective f hi
  let J : Module.End ℂ V := e.symm.toLinearMap.comp
    ((AI.equiv.toLinearMap.comp f).codRestrict (LinearMap.range f) (fun x => by
      change x ∈ (AI.stablePreimage i).toSubmodule
      rw [htop]
      exact Submodule.mem_top))
  have he (x : V) : f (J x) = AI.equiv (f x) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨AI.equiv (f x), by
      change x ∈ (AI.stablePreimage i).toSubmodule
      rw [htop]
      exact Submodule.mem_top⟩)
  have hp (k : ℕ) (x : V) : f ((J ^ k) x) = (AI.equiv.toLinearMap ^ k) (f x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he, ih]
      rfl
  have hJ : J ^ σ.degree = 1 := by
    refine LinearMap.ext fun x => hi ?_
    change f ((J ^ σ.degree) x) = f x
    rw [hp, AI.period, Module.End.one_apply]
  have hb : Function.Bijective J := by
    refine ⟨fun x y h => hi (AI.equiv.injective ((he x).symm.trans
      ((congrArg f h).trans (he y)))), fun y => ⟨(J ^ (σ.degree - 1)) y, ?_⟩⟩
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel σ.degree_pos, hJ,
      Module.End.one_apply]
  refine ⟨⟨Representation.Equiv.mk (LinearEquiv.ofBijective J hb) (fun g => ?_), hJ⟩, he⟩
  refine LinearMap.ext fun x => hi ?_
  change f (J (V.representation g x)) = f (V.representation (σ.automorphism g) (J x))
  have hf (g : G) (x : V) : f (V.representation g x) = I.representation g (f x) :=
    LinearMap.congr_fun ((SmoothRep.hom i).isIntertwining' g) x
  rw [he, hf, hf, he]
  exact LinearMap.congr_fun (AI.equiv.isIntertwining' g) _

end Intertwiner

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] {χ : B.UnramifiedCharacter}
  {AI : σ.Intertwiner (B.principalSeries χ)}

/-- The canonical extension fixes every level-fixed vector. -/
theorem IsCanonical.apply_eq_of_fixed (h : σ.IsCanonical AI)
    (hIw : ∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P)
    {f : B.principalSeries χ}
    (hf : f ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup) :
    AI.equiv f = f := by
  have hAf : AI.equiv f ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup := by
    rw [fixedVectors, Representation.mem_invariants]
    intro k
    let g := σ.automorphism.symm k.val
    have hg : g ∈ B.level.subgroup := (σ.preserves_level g).mp (by simp [g])
    have he := LinearMap.congr_fun (AI.equiv.isIntertwining' g) f
    change AI.equiv ((B.principalSeries χ).representation g f) =
      (B.principalSeries χ).representation (σ.automorphism g) (AI.equiv f) at he
    have heq : σ.automorphism g = k.val := σ.automorphism.apply_symm_apply _
    have hf' : (B.principalSeries χ).representation g f = f := hf ⟨g, hg⟩
    rw [heq, hf'] at he
    exact he.symm
  by_contra hne
  have hdiff := B.eval_one_ne_zero_of_mem_fixedVectors hIw
    (Submodule.sub_mem _ hAf hf) (sub_ne_zero.mpr hne)
  apply hdiff
  change B.eval χ (AI.equiv f) 1 - B.eval χ f 1 = 0
  rw [h f, map_one, sub_self]

/-- Restrict the canonical action to an embedded spherical constituent and retain the
normalization on its fixed line. -/
theorem IsCanonical.exists_spherical_restriction (h : σ.IsCanonical AI)
    (hIw : ∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P)
    (hV : B.IsSphericalConstituent χ V) (i : V ⟶ B.principalSeries χ)
    (hi : Function.Injective (SmoothRep.hom i)) :
    ∃ A : σ.Intertwiner V,
      (∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x)) ∧
      (∀ x ∈ fixedVectors V.representation B.level.subgroup, A.equiv x = x) ∧
      σ.IsCyclicSubquotient A AI := by
  have hfix (x : V) (hx : x ∈ fixedVectors V.representation B.level.subgroup) :
      AI.equiv (SmoothRep.hom i x) = SmoothRep.hom i x := by
    apply h.apply_eq_of_fixed hIw
    rw [fixedVectors, Representation.mem_invariants]
    intro k
    have he : V.representation k x = x := hx k
    change (B.principalSeries χ).representation k (SmoothRep.hom i x) = SmoothRep.hom i x
    rw [← Representation.IntertwiningMap.isIntertwining, he]
  have : Nontrivial (fixedVectors V.representation B.level.subgroup) :=
    Module.nontrivial_of_finrank_eq_succ hV.2.2
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : fixedVectors V.representation B.level.subgroup)
  obtain ⟨A, he⟩ := AI.exists_restriction i hi hV.1
    ⟨v, fun h => hv0 (Subtype.ext h), hfix v hv⟩
  exact ⟨A, he, fun x hx => hi ((he x).trans (hfix x hx)),
    isCyclicSubquotient_of_embedding i hi he⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction
