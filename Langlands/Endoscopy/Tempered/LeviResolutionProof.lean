import Langlands.Endoscopy.Tempered.LeviResolutionStatement
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Resolving the restriction using the inducing spaces -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction LeviSections

universe g r o j y t

private theorem includeSection_eval {G M : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group M] [TopologicalSpace M] (A : ParabolicModel G M)
    (H : OpenSubgroup G) {V : Type r} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (cover : ∀ x : G, ∃ p : A.P, ∃ h : H, x = (p : G) * h)
    {X : Type r} [AddCommGroup X] [Module ℂ X] {σ : Representation ℂ (Q A H) X}
    (inc : σ.IntertwiningMap (restricted A H π)) (f : SmoothFunctions (Q A H) σ) (h : H) :
    eval A.P (inducing A π) (includeSection A H π cover inc f) h =
      inc (eval (Q A H) σ f h) := by
  let e := openSubgroupInductionEquiv A.P H (inducing A π) cover
  exact congrArg (fun x => eval (Q A H) (restricted A H π) x h)
    (e.apply_symm_apply (smoothInducedMap (Q A H) inc f))

theorem leviResolution : LeviResolutionStatement.{g,r,o,j,y,t} := by
  intro G M _ _ _ _ _ A H cover F _ Z _ _ ρ w O had J _ Y _ _ σ τ T B D
  let E := fun b => openSubgroupInductionEquiv A.P H (inducing A (ρ b)) cover
  let i := fun b k => includeSection A H (ρ b) cover (D.inc b k)
  let p := fun b k => (smoothInducedMap (Q A H) (D.proj b k)).comp (E b).toIntertwiningMap
  have ha : ∀ b, IsAdmissible ((A.ind (ρ b)).comp H.toSubgroup.subtype) := fun b =>
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup
      (Langlands.SmoothRep.of (A.ind (ρ b)) (had b).1) (had b) H
  have hi : ∀ b k, Function.Injective (i b k) := fun b k =>
    (E b).symm.toLinearEquiv.injective.comp
      (smoothInducedMap_injective (Q A H) (D.inc b k) (D.injective b k))
  have hres : ∀ b, ∑ k, (i b k).toLinearMap ∘ₗ (p b k).toLinearMap = LinearMap.id := by
    intro b
    apply LinearMap.ext
    intro f
    apply (E b).toLinearEquiv.injective
    apply Subtype.ext
    apply Subtype.ext
    funext h
    let ev : SmoothFunctions A.P (inducing A (ρ b)) →ₗ[ℂ] Z b :=
      { toFun := fun x => eval A.P (inducing A (ρ b)) x h
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev ((∑ k, (i b k).toLinearMap ∘ₗ (p b k).toLinearMap) f) = ev f
    rw [LinearMap.sum_apply, map_sum]
    have hsum := LinearMap.congr_fun (D.resolve b) (ev f)
    rw [LinearMap.sum_apply] at hsum
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hsum
    exact includeSection_eval A H (ρ b) cover (D.inc b k) (p b k f) h
  have hx : ∀ b k, D.tag b k = none →
      (p b k).toLinearMap ∘ₗ (O b).selfMap.toLinearMap ∘ₗ (i b k).toLinearMap = 0 := by
    intro b k htag
    obtain ⟨hz, hm⟩ := D.exchanged b k htag
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext h
    change D.proj b k ((O b).extension (output A H (ρ b) (O b) (i b k f) h)) = 0
    obtain ⟨x, he⟩ := hm f h
    exact (congrArg (fun y => D.proj b k ((O b).extension y)) he).trans (hz x)
  have hf : ∀ b k d, D.tag b k = some d →
      ∃ e : (smoothInduced (Q A H) (D.δ b k)).Equiv (smoothInduced (Q A H) (σ d)),
        e.toLinearEquiv.conj
          ((p b k).toLinearMap ∘ₗ (O b).selfMap.toLinearMap ∘ₗ (i b k).toLinearMap) =
            (paired A H (T d) (B d)).toLinearMap := by
    intro b k d htag
    obtain ⟨e, he, hm⟩ := D.fixed b k d htag
    let e' := smoothInducedEquiv (Q A H) e
    refine ⟨e', ?_⟩
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext h
    change e (D.proj b k ((O b).extension (output A H (ρ b) (O b)
      (includeSection A H (ρ b) cover (D.inc b k) (e'.symm f)) h))) =
        B d (eval (Q A H) (τ d) (T d f) h)
    rw [hm, he, e.apply_symm_apply, show smoothInducedEquiv (Q A H) e (e'.symm f) = f from
      e'.apply_symm_apply f]
  exact ⟨⟨ha, D.I, fun b k => SmoothFunctions (Q A H) (D.δ b k),
    fun b k => smoothInduced (Q A H) (D.δ b k),
    fun b k => isAdmissible_of_injective (i b k) (hi b k) (ha b),
    i, p, hres, D.tag, hx, hf⟩, fun _ => rfl, fun _ => Iff.rfl⟩

end Langlands.Endoscopy.Tempered
