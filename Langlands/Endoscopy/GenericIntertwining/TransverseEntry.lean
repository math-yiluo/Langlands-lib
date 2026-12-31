import Langlands.Endoscopy.GenericIntertwining.CompactFibres
import Langlands.Endoscopy.GenericIntertwining.PuncturedEntry

/-! # A joint regular entry from a transverse line -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {p : Λ →L[ℂ] ℂ} {γ : ℂ → Λ}

/-- Move a section by compact restriction and a linear left inverse. -/
def flatMove (P : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V) (s t : Λ) :
    P.toParabolic.sections (π s) →ₗ[ℂ] P.toParabolic.sections (π t) :=
  (P.toParabolic.restrictTo K (π t)).leftInverse.comp (P.toParabolic.restrictTo K (π s))

omit [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] in
theorem flatMove_eq (hi : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    {s t : Λ} {v : P.toParabolic.sections (π s)} {w : P.toParabolic.sections (π t)}
    (h : P.toParabolic.restrictTo K (π s) v = P.toParabolic.restrictTo K (π t) w) :
    P.flatMove K π s t v = w := by
  rw [flatMove, LinearMap.comp_apply, h]
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (P.toParabolic.restrictTo_injective K hi _)) _

/-- Lift an operator on the section `γ` of the weight `p` as a linear family. -/
def transverseLift (P Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (p : Λ →L[ℂ] ℂ) (γ : ℂ → Λ)
    (B : ∀ z, (P.toParabolic.ind (π (γ z))).IntertwiningMap (Q.toParabolic.ind (π (γ z))))
    (s : Λ) : P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s) :=
  (Q.flatMove K π (γ (p s)) s).comp ((B (p s)).toLinearMap.comp (P.flatMove K π s (γ (p s))))

theorem transverseLift_regular
    (hP : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    (hQ : ∀ g : G, ∃ (q : Q.P) (k : K), g = q.val * k.val) (hf : Q.HasFlatExtensions K π)
    {B : ∀ z, (P.toParabolic.ind (π (γ z))).IntertwiningMap (Q.toParabolic.ind (π (γ z)))}
    {t : Λ} (h : P.RegularOnFlat Q K (π ∘ γ) (fun z => (B z).toLinearMap) (p t)) :
    P.RegularOnFlat Q K π (P.transverseLift Q K π p γ B) t := by
  intro f hF
  obtain ⟨n, a, g, ha, hg, he⟩ := h (fun z => f (γ z)) (fun z w => hF (γ z) (γ w))
  choose v hv hv₀ using fun i => hf (γ 0) (g i 0)
  refine ⟨n, fun i => a i ∘ p, v, fun i => (ha i).comp (p.analyticAt t), hv, ?_⟩
  filter_upwards [(p.continuous.tendsto t).eventually he] with s hs
  have h₁ : P.flatMove K π s (γ (p s)) (f s) = f (γ (p s)) :=
    flatMove_eq hP (funext fun k => hF _ _ _ k.2)
  rw [transverseLift, LinearMap.comp_apply, LinearMap.comp_apply, h₁, hs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₂ : Q.flatMove K π (γ (p s)) s (g i (p s)) = v i s := by
    apply flatMove_eq hQ
    funext k
    refine (hg i (p s) 0 _ k.2).trans ?_
    rw [← hv₀ i]
    exact hv i _ _ _ k.2
  rw [map_smul, h₂]
  rfl

/-- Full regularity at zero from local compact invariance on weight fibres and
regularity on one transverse section. The scalar only has to be meromorphic
on that section and constant on the fibres. -/
theorem LocalFibres.regularEntry
    {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    (h : P.LocalFibres Q K π p A) (hA : P.AlongCurve Q K π γ A)
    (hγ : AnalyticOnNhd ℂ γ Set.univ) (hp : ∀ z, p (γ z) = z)
    (hP : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    (hQ : ∀ g : G, ∃ (q : Q.P) (k : K), g = q.val * k.val)
    (hf : P.HasFlatExtensions K π) (hg : Q.HasFlatExtensions K π)
    (ht : P.RegularTranslations K π) (hu : Q.RegularTranslations K π)
    {c : Λ → ℂ} (hc : ∀ s, c (γ (p s)) = c s) (hm : MeromorphicAt (c ∘ γ) 0)
    (hr : P.RegularEntry Q K (π ∘ γ) 0 (fun z => c (γ z) • A (γ z))) :
    P.RegularEntry Q K π 0 (fun s => c s • A s) := by
  obtain ⟨B, hB⟩ := hr.fill_near hQ ((hA.meromorphic hγ hf hP).punctured hm)
  let R := fill (π := π ∘ γ) (P := P) (Q := Q) (fun z => c (γ z) • A (γ z)) B
  have h₀ : Tendsto p (𝓝 0) (𝓝 0) := by simpa using p.continuous.tendsto 0
  refine RegularEntry.of_linear (T := P.transverseLift Q K π p γ R)
    ((h₀.eventually hB).mono fun _ hs => transverseLift_regular hP hQ hg hs) ht hu hf hQ ?_
  have ha : AnalyticOnNhd ℂ p Set.univ := fun s _ => p.analyticAt s
  have hw : ∃ s, p s ≠ 0 := ⟨γ 1, by rw [hp]; exact one_ne_zero⟩
  obtain ⟨ho, hd⟩ := isOpen_dense_ne_zero ha hw ha hw
  filter_upwards [regularFilter.of_dense ho hd, h.project hA hγ hp 0] with s hs he
  have hs₀ : p s ≠ 0 := hs.1
  apply LinearMap.ext
  intro v
  obtain ⟨f, hF, rfl⟩ := hf s v
  have h₁ : P.flatMove K π s (γ (p s)) (f s) = f (γ (p s)) :=
    flatMove_eq hP (funext fun k => hF _ _ _ k.2)
  have h₂ : Q.flatMove K π (γ (p s)) s (A (γ (p s)) (f (γ (p s)))) = A s (f s) :=
    flatMove_eq hQ (he f hF).symm
  rw [transverseLift, LinearMap.comp_apply, LinearMap.comp_apply, h₁]
  simp only [R, fill, hs₀, ↓reduceDIte]
  change Q.flatMove K π (γ (p s)) s (c (γ (p s)) • A (γ (p s)) (f (γ (p s)))) = c s • A s (f s)
  rw [map_smul, h₂, hc]

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
