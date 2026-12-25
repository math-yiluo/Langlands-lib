import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentStatement
import Langlands.Endoscopy.Tempered.ResidualSplittingProof
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # Compressing the paired operator on each occurrence -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe m h v x b j k

private theorem compressOnRetract {L : Type h} [Group L] [TopologicalSpace L]
    (w : L ≃ₜ* L) {B : Type b} {W : B → Type v}
    [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
    (R : ∀ c, Representation ℂ L (W c)) (A : ∀ c, W c ≃ₗ[ℂ] W c)
    (hA : ∀ c g x, A c (R c g x) = R c (w g) (A c x))
    (hn : ∀ a c (p : (R a).IntertwiningMap (R c)) x, p (A a x) = A c (p x))
    {V : Type x} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ L V)
    (a : B) (i : π.IntertwiningMap (R a)) (q : (R a).IntertwiningMap π)
    (hi : ∀ x, q (i x) = x) :
    ∃ C : Representation.Equiv (π.comp w.symm.toMonoidHom) π,
      ∀ c (p : π.IntertwiningMap (R c)) x, p (C x) = A c (p x) := by
  let T := q.toLinearMap ∘ₗ (A a).toLinearMap ∘ₗ i.toLinearMap
  have hT (c : B) (p : π.IntertwiningMap (R c)) (x : V) :
      p (T x) = A c (p x) := by
    have hh := hn a c (p.comp q) (i x)
    change p (q (A a (i x))) = A c (p (q (i x))) at hh
    rw [hi] at hh
    exact hh
  have inj : Function.Injective i := Function.LeftInverse.injective hi
  have bij : Function.Bijective T := by
    constructor
    · intro x y hxy
      have hh := congrArg i hxy
      rw [hT, hT] at hh
      exact inj ((A a).injective hh)
    · intro y
      obtain ⟨z, hz⟩ := (A a).surjective (i y)
      refine ⟨q z, inj ?_⟩
      have hh := hn a a (i.comp q) z
      change i (q (A a z)) = A a (i (q z)) at hh
      rw [hT, ← hh, hz, hi]
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective T bij) ?_, hT⟩
  intro g
  ext x
  change T (π (w.symm g) x) = π g (T x)
  apply inj
  have hi' (l : L) (z : V) : i (π l z) = R a l (i z) :=
    Representation.IntertwiningMap.isIntertwining _ _ i l z
  rw [hT, hi', hA, w.apply_symm_apply, hi', hT]

private theorem occurrenceTrace {L : Type h} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [ν.IsHaarMeasure]
    {W : Type v} [AddCommGroup W] [Module ℂ W]
    (R : Representation ℂ L W) (ha : IsAdmissible R) (A : Module.End ℂ W)
    (S : Splitting.{h,v,v,k} R) {J : Type j} {V : J → Type x}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
    (π : ∀ d, Representation ℂ L (V d)) (hπ : ∀ d, IsAdmissible (π d))
    (tag : S.I → J) (he : ∀ i, Nonempty ((S.rep i).Equiv (π (tag i))))
    (C : ∀ d, Module.End ℂ (V d))
    (hn : ∀ d (p : (π d).IntertwiningMap R) x, p (C d x) = A (p x)) (f : SchwartzBruhat L) :
    twistedDistribution ν R ha A f =
      ∑ i, twistedDistribution ν (π (tag i)) (hπ (tag i)) (C (tag i)) f := by
  have total : ∑ i, (S.inc i).toLinearMap ∘ₗ (S.proj i).toLinearMap = LinearMap.id := by
    ext x
    rw [LinearMap.sum_apply]
    exact S.total x
  rw [twistedDistribution_eq_sum_diagonal ν R ha S.rep S.adm S.inc S.proj total,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e⟩ := he i
  have hconj : (S.proj i).toLinearMap ∘ₗ A ∘ₗ (S.inc i).toLinearMap =
      e.symm.toLinearEquiv.conj (C (tag i)) := by
    ext x
    have hh := hn (tag i) ((S.inc i).comp e.symm.toIntertwiningMap) (e x)
    change S.inc i (e.symm (C (tag i) (e x))) = A (S.inc i (e.symm (e x))) at hh
    rw [e.symm_apply_apply] at hh
    change S.proj i (A (S.inc i x)) = e.symm (C (tag i) (e x))
    rw [← hh, S.retract]
  rw [hconj, twistedDistribution_eq_of_equivalent ν (hπ _) (S.adm i) e.symm]

/-- One connected operator for all occurrences of each label. -/
theorem leviOccurrenceDescent : LeviOccurrenceDescentStatement.{m,h,v,x,b,j,k} := by
  intro M _ _ _ _ _ _ _ _ μ _ H hH _ _ _ L _ _ _ _ _ _ _ _ ν _ α θ w hμ hw
    B W _ _ τ ha A hnat R S J V _ _ π hπ tag htag he
  have hA (c : B) (g : L) (x : W c) : A c (R c g x) = R c (w g) (A c x) := by
    have hh := LinearMap.congr_fun ((A c).isIntertwining' (α g : M)) x
    change A c (τ c (α g : M) x) = τ c (θ (α g : M)) (A c x) at hh
    rw [hw] at hh
    exact hh
  have hn (a c : B) (p : (R a).IntertwiningMap (R c)) (x : W a) :
      p (A a x) = A c (p x) := by
    refine LinearMap.congr_fun (hnat a c p.toLinearMap ?_) x
    intro g hg y
    obtain ⟨l, hl⟩ := α.surjective ⟨g,hg⟩
    have hg' : (α l : M) = g := congrArg Subtype.val hl
    rw [← hg']
    exact Representation.IntertwiningMap.isIntertwining _ _ p l y
  have desc (d : J) : ∃ C : Representation.Equiv ((π d).comp w.symm.toMonoidHom) (π d),
      ∀ c (p : (π d).IntertwiningMap (R c)) x, p (C x) = A c (p x) := by
    obtain ⟨a, i, rfl⟩ := htag d
    obtain ⟨e⟩ := he a i
    refine compressOnRetract w R (fun c => (A c).toLinearEquiv) hA hn (π (tag a i)) a
      (((S a).inc i).comp e.symm.toIntertwiningMap)
      (e.toIntertwiningMap.comp ((S a).proj i)) ?_
    intro x
    change e ((S a).proj i ((S a).inc i (e.symm x))) = x
    rw [(S a).retract, e.apply_symm_apply]
  choose C hC using desc
  refine ⟨C, hC, fun c f => ?_⟩
  have hsub := ResidualSplitting.isAdmissible_comp_subtype_of_isOpen H hH (ha c)
  obtain ⟨had, htr⟩ := twistedDistributionEquiv L H α ν (W c) ((τ c).comp H.subtype) hsub
  let := α.isHaarMeasure_map ν
  rw [cosetRestriction H hH μ (ν.map α) hμ _ (ha c) hsub, map_one,
    Module.End.one_eq_id, LinearMap.comp_id, ← htr]
  exact occurrenceTrace ν (R c) had (A c).toLinearMap (S c) π hπ (tag c) (he c)
    (fun d => (C d).toLinearMap) (fun d => hC d c) f

end Langlands.Endoscopy.Tempered
