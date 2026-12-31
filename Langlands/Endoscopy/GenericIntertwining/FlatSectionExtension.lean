import Langlands.Endoscopy.GenericIntertwining.NormalizedEntryGallery
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction

/-! # Extending an intertwiner from expansions of its values on flat sections -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
  {π : Λ → Representation ℂ M V} {O U : Set Λ} {t : Λ}

namespace LeviParabolic

/-- An expansion by flat sections on `O` whose coefficients are analytic at
every point of `U`. The equality of sections is only imposed on `O`. -/
def FlatExpansion (Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (O U : Set Λ) (f : ∀ s, Q.toParabolic.sections (π s)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (B : Fin n → ∀ s, Q.toParabolic.sections (π s)),
    (∀ i, AnalyticOnNhd ℂ (a i) U) ∧ (∀ i, Q.Flat K π (B i)) ∧
    ∀ s ∈ O, f s = ∑ i, a i s • B i s

namespace FlatExpansion

private def tested (Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (t : Λ) (f : ∀ s, Q.toParabolic.sections (π s)) : Prop :=
  ∀ k ∈ K, ∀ ℓ : Module.Dual ℂ V, AnalyticAt ℂ (fun s => ℓ (Q.toParabolic.eval (π s) (f s) k)) t

private theorem tested_sum {n : ℕ} {a : Fin n → Λ → ℂ}
    {B : Fin n → ∀ s, Q.toParabolic.sections (π s)}
    {f : ∀ s, Q.toParabolic.sections (π s)}
    (ha : ∀ i, AnalyticAt ℂ (a i) t) (hb : ∀ i, tested Q K π t (B i))
    (he : ∀ᶠ s in 𝓝 t, f s = ∑ i, a i s • B i s) : tested Q K π t f := by
  intro k hk ℓ
  apply (Finset.analyticAt_fun_sum Finset.univ fun i _ => (ha i).mul (hb i k hk ℓ)).congr
  filter_upwards [he] with s hs
  simp only [hs, Parabolic.eval_sum_smul, map_sum, map_smul, smul_eq_mul, Pi.mul_apply]

private theorem test {f : ∀ s, Q.toParabolic.sections (π s)}
    (h : Q.FlatExpansion K π U U f) (hU : IsOpen U) (ht : t ∈ U) :
    tested Q K π t f := by
  obtain ⟨n, a, B, ha, hb, e⟩ := h
  refine tested_sum (a := a) (B := B) (fun i => ha i t ht) ?_ (hU.eventually_mem ht |>.mono e)
  intro i k hk ℓ
  apply (analyticAt_const (v := ℓ (Q.toParabolic.eval (π t) (B i t) k))).congr
  exact Eventually.of_forall fun s => congrArg ℓ (hb i t s k hk)

private theorem tested.eq {f g : ∀ s, Q.toParabolic.sections (π s)}
    (hf : tested Q K π t f) (hg : tested Q K π t g)
    (hQ : ∀ x : G, ∃ p ∈ Q.P, ∃ k ∈ K, x = p * k)
    (he : ∃ᶠ s in 𝓝 t, f s = g s) : f t = g t := by
  apply Q.sections_ext_of_eval_eq hQ
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique_of_frequently_eq (hf k hk ℓ).continuousAt (hg k hk ℓ).continuousAt
    (he.mono fun s hs => by rw [hs])

private theorem tested.add {f g : ∀ s, Q.toParabolic.sections (π s)}
    (hf : tested Q K π t f) (hg : tested Q K π t g) :
    tested Q K π t (fun s => f s + g s) := by
  intro k hk ℓ
  apply ((hf k hk ℓ).add (hg k hk ℓ)).congr
  exact Eventually.of_forall fun s => (map_add ℓ _ _).symm

private theorem tested.smul {f : ∀ s, Q.toParabolic.sections (π s)}
    (hf : tested Q K π t f) (c : ℂ) : tested Q K π t (fun s => c • f s) := by
  intro k hk ℓ
  apply ((analyticAt_const (v := c)).mul (hf k hk ℓ)).congr
  exact Eventually.of_forall fun s => (map_smul ℓ c _).symm

private theorem select {f : ∀ s, Q.toParabolic.sections (π s)} (h : Q.FlatExpansion K π O U f) :
    ∃ g : ∀ s, Q.toParabolic.sections (π s), Q.FlatExpansion K π U U g ∧ ∀ s ∈ O, g s = f s := by
  obtain ⟨n, a, B, ha, hb, e⟩ := h
  exact ⟨fun s => ∑ i, a i s • B i s, ⟨n, a, B, ha, hb, fun _ _ => rfl⟩,
    fun s hs => (e s hs).symm⟩

variable (A : ∀ s, P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s))

private theorem linear_extension
    (hP : ∀ x : G, ∃ p ∈ P.P, ∃ k ∈ K, x = p * k)
    (hQ : ∀ x : G, ∃ p ∈ Q.P, ∃ k ∈ K, x = p * k)
    (hflat : P.HasFlatExtensions K π)
    (hU : IsOpen U) (hcl : U ⊆ closure O) (hO : O ⊆ U)
    (hA : ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      Q.FlatExpansion K π O U (fun s => A s (f s))) :
    ∃ B : ∀ s, P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s),
      (∀ s ∈ O, B s = A s) ∧
      ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
        Q.FlatExpansion K π U U (fun s => B s (f s)) := by
  classical
  choose Y hy ey using fun f hf => (hA f hf).select
  have eqv (s : Λ) (hs : s ∈ U) (x : P.toParabolic.sections (π s)) :
      ∃ y : Q.toParabolic.sections (π s), ∀ f hf, f s = x → y = Y f hf s := by
    obtain ⟨g, hg, rfl⟩ := hflat s x
    refine ⟨Y g hg s, ?_⟩
    intro f hf he
    have eq : f = g := by
      funext z
      apply P.sections_ext_of_eval_eq hP
      intro k hk
      rw [hf z s k hk, he, hg s z k hk]
    subst f
    rfl
  choose T hT using eqv
  have lin (s : Λ) (hs : s ∈ U) :
      ∃ L : P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s),
        ∀ f hf, L (f s) = Y f hf s := by
    have freq := mem_closure_iff_frequently.mp (hcl hs)
    refine ⟨⟨⟨T s hs, ?_⟩, ?_⟩, fun f hf => hT s hs _ f hf rfl⟩
    · intro x y
      obtain ⟨f, hf, rfl⟩ := hflat s x
      obtain ⟨g, hg, rfl⟩ := hflat s y
      have hfg : P.Flat K π (fun z => f z + g z) := by
        intro a b k hk
        change P.toParabolic.eval _ (f a) k + P.toParabolic.eval _ (g a) k =
          P.toParabolic.eval _ (f b) k + P.toParabolic.eval _ (g b) k
        rw [hf a b k hk, hg a b k hk]
      rw [hT s hs _ _ hfg rfl, hT s hs _ f hf rfl, hT s hs _ g hg rfl]
      apply ((hy _ hfg).test hU hs).eq (((hy f hf).test hU hs).add ((hy g hg).test hU hs)) hQ
      exact freq.mono fun z hz => by rw [ey _ hfg z hz, ey f hf z hz, ey g hg z hz, map_add]
    · intro c x
      obtain ⟨f, hf, rfl⟩ := hflat s x
      have hcf : P.Flat K π (fun z => c • f z) := by
        intro a b k hk
        exact congrArg (c • ·) (hf a b k hk)
      change T s hs (c • f s) = c • T s hs (f s)
      rw [hT s hs _ _ hcf rfl, hT s hs _ f hf rfl]
      apply ((hy _ hcf).test hU hs).eq (((hy f hf).test hU hs).smul c) hQ
      exact freq.mono fun z hz => by rw [ey _ hcf z hz, ey f hf z hz, map_smul]
  choose L hL using lin
  let B : ∀ s, P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s) :=
    fun s => if hs : s ∈ U then L s hs else 0
  have hb (s) (hs : s ∈ U) (f) (hf : P.Flat K π f) : B s (f s) = Y f hf s := by
    simp only [B, dite_eq_left hs, hL s hs f hf]
  refine ⟨B, ?_, ?_⟩
  · intro s hs
    apply LinearMap.ext
    intro x
    obtain ⟨f, hf, rfl⟩ := hflat s x
    exact (hb s (hO hs) f hf).trans (ey f hf s hs)
  · intro f hf
    obtain ⟨n, a, b, ha, hB, e⟩ := hy f hf
    exact ⟨n, a, b, ha, hB, fun s hs => (hb s hs f hf).trans (e s hs)⟩

private theorem tested_map
    (hA : ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      Q.FlatExpansion K π U U (fun s => A s (f s)))
    {f : ∀ s, P.toParabolic.sections (π s)} (hf : P.FlatExpansion K π U U f)
    (hU : IsOpen U) (ht : t ∈ U) : tested Q K π t (fun s => A s (f s)) := by
  obtain ⟨n, a, B, ha, hb, e⟩ := hf
  refine tested_sum (a := a) (B := fun i s => A s (B i s))
    (fun i => ha i t ht) (fun i => (hA _ (hb i)).test hU ht) ?_
  filter_upwards [hU.eventually_mem ht] with s hs
  simp only [e s hs, map_sum, map_smul]

end FlatExpansion

/-- Right translates of flat sections have finite flat expansions on `U`. -/
def TranslatesExpand (P : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (U : Set Λ) : Prop :=
  ∀ g : G, ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
    P.FlatExpansion K π U U (fun s => P.toParabolic.ind (π s) g (f s))

open FlatExpansion in
/-- A common open set of agreement for the flat expansions suffices to
extend a family of intertwining maps across its relative boundary in `U`. -/
theorem extend_of_flatExpansion
    (hP : ∀ x : G, ∃ p ∈ P.P, ∃ k ∈ K, x = p * k)
    (hQ : ∀ x : G, ∃ p ∈ Q.P, ∃ k ∈ K, x = p * k)
    (hflat : P.HasFlatExtensions K π)
    (hU : IsOpen U) (hcl : U ⊆ closure O) (hO : O ⊆ U)
    (hp : P.TranslatesExpand K π U) (hq : Q.TranslatesExpand K π U)
    (A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s)))
    (hA : ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      Q.FlatExpansion K π O U (fun s => A s (f s))) :
    ∃ T : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s)),
      (∀ s ∈ O, T s = A s) ∧ ∀ t ∈ U, P.HolomorphicEntryAt Q K π T t := by
  classical
  obtain ⟨B, he, hB⟩ :=
    linear_extension (fun s => (A s).toLinearMap) hP hQ hflat hU hcl hO hA
  have comm (t : Λ) (ht : t ∈ U) (g : G) :
      (B t).comp (P.toParabolic.ind (π t) g) =
        (Q.toParabolic.ind (π t) g).comp (B t) := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, hf, rfl⟩ := hflat t x
    apply tested.eq (tested_map B hB (hp g f hf) hU ht)
      (tested_map (fun s => Q.toParabolic.ind (π s) g) (hq g) (hB f hf) hU ht) hQ
    apply (mem_closure_iff_frequently.mp (hcl ht)).mono
    intro s hs
    rw [he s hs]
    exact LinearMap.congr_fun ((A s).isIntertwining' g) (f s)
  let T : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s)) :=
    fun s => if hs : s ∈ U then ⟨B s, comm s hs⟩ else 0
  have hT (s : Λ) (hs : s ∈ U) : (T s).toLinearMap = B s := by
    simp only [T, dite_eq_left hs]
  refine ⟨T, ?_, ?_⟩
  · intro s hs
    ext1
    exact (hT s (hO hs)).trans (he s hs)
  · intro t ht f hf
    obtain ⟨n, a, C, ha, hc, e⟩ := hB f hf
    refine ⟨n, a, C, fun i => ha i t ht, hc, ?_⟩
    filter_upwards [hU.eventually_mem ht] with s hs
    exact (LinearMap.congr_fun (hT s hs) (f s)).trans (e s hs)
private theorem flatExpansion_of_levels {β : Type*} (t₀ : Λ)
    (hP : ∀ x : G, ∃ p ∈ P.P, ∃ k ∈ K, x = p * k)
    (hflat : P.HasFlatExtensions K π)
    (level : K → β) (hlevel : (Set.range level).Finite)
    (c : β → Λ → ℂ) (hc : ∀ b, AnalyticOnNhd ℂ (c b) U)
    (v : K → V) {f : ∀ s, P.toParabolic.sections (π s)}
    (he : ∀ s, ∀ k : K, P.toParabolic.eval _ (f s) k = c (level k) s • v k) :
    P.FlatExpansion K π U U f := by
  classical
  let R := P.toParabolic.restrictTo K (π t₀)
  have hi : Function.Injective R := by
    apply P.toParabolic.restrictTo_injective
    intro g
    obtain ⟨p, hp, k, hk, e⟩ := hP g
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, e⟩
  let := hlevel.fintype
  let n := Fintype.card (Set.range level)
  let e : Set.range level ≃ Fin n := Fintype.equivFin _
  let j (k : K) := e ⟨level k, k, rfl⟩
  let a (i : Fin n) := c (e.symm i).val
  let b (i : Fin n) (k : K) := if j k = i then v k else 0
  choose B hB eB using fun i => hflat t₀ (R.leftInverse (b i))
  refine ⟨n, a, B, fun _ => hc _, hB, ?_⟩
  intro s _
  obtain ⟨F, hF, eF⟩ := hflat s (f s)
  have hr : R (F t₀) = ∑ i, a i s • b i := by
    funext k
    change P.toParabolic.eval _ (F t₀) k = _
    rw [hF t₀ s k k.property, eF, he, Finset.sum_apply, Finset.sum_eq_single (j k)]
    · simp only [Pi.smul_apply, b, ite_true, a, j, Equiv.symm_apply_apply]
    · intro i _ hi'
      simp only [Pi.smul_apply, b, ite_eq_right (Ne.symm hi'), smul_zero]
    · simp
  have hzero : F t₀ = ∑ i, a i s • B i t₀ := by
    rw [← LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) (F t₀), hr,
      map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, eB i]
  apply P.sections_ext_of_eval_eq hP
  intro k hk
  rw [← eF, hF s t₀ k hk, hzero, Parabolic.eval_sum_smul, Parabolic.eval_sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [hB i t₀ s k hk]

namespace HeightData

variable {ι : Type*} [Fintype ι] {H : M →* Multiplicative (ι → ℤ)}

open private finite_height from Langlands.Endoscopy.GenericIntertwining.UnramifiedAction

/-- The full space of unramified parameters admits finite expansions for
right translates of flat sections. -/
theorem translatesExpand (d : P.HeightData K H) (ρ : Representation ℂ M V) (q : ℝ)
    (U : Set (ι → ℂ)) : P.TranslatesExpand K (unramifiedTwist ρ H q) U := by
  intro g f hf
  obtain ⟨h, hm, hr, h₁⟩ := P.exists_unramifiedHeight H d.iwasawa d.trivial
  refine flatExpansion_of_levels 0 d.iwasawa
    (unramifiedFlat P K ρ H q d.isOpen d.iwasawa d.trivial)
    (fun k => h (k.val * g)) (finite_height d h hr g)
    (fun b s => (unramifiedCharacter (MonoidHom.id _) q s b : ℂ)) ?_
    (fun k => P.toParabolic.eval _ (f 0) (k.val * g)) ?_
  · intro b t _
    change AnalyticAt ℂ (fun s : ι → ℂ => Complex.exp
      (-(∑ i, s i * ((b.toAdd i : ℤ) : ℂ)) * (Real.log q : ℂ))) t
    apply AnalyticAt.cexp
    refine AnalyticAt.mul (AnalyticAt.neg (Finset.analyticAt_fun_sum _ ?_)) analyticAt_const
    intro i _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt t).mul
      analyticAt_const
  · intro s k
    change P.toParabolic.eval _ (f s) (k.val * g) = _
    obtain ⟨p, hp, t, ht, ht'⟩ := d.iwasawa (k.val * g)
    have hl : h (k.val * g) = H (P.toParabolic.split.projection ⟨p, hp⟩) := by
      rw [ht', hm ⟨p, hp⟩ t, h₁ t ht, mul_one]
    rw [hl, ht']
    have e := hf.eval_mul_unramified s 0 ⟨p, hp⟩ ht
    rw [sub_zero, unramifiedCharacter_congr H (MonoidHom.id _) q s
      (m := P.toParabolic.split.projection ⟨p, hp⟩)
      (m' := H (P.toParabolic.split.projection ⟨p, hp⟩)) rfl] at e
    exact e

end HeightData
end LeviParabolic

/-- Removability for one normalized entry, tested on flat sections. -/
theorem SameLeviFamily.hasNormalizedEntryAt_of_flatExpansion
    {J : ∀ s, SameLeviFamily M (π s)} {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    (hP : ∀ x : G, ∃ p ∈ P.P, ∃ k ∈ K, x = p * k)
    (hQ : ∀ x : G, ∃ p ∈ Q.P, ∃ k ∈ K, x = p * k)
    (hflat : P.HasFlatExtensions K π)
    (hU : IsOpen U) (ht : t ∈ U) (hcl : U ⊆ closure O) (ho : IsOpen O) (hO : O ⊆ U)
    (hp : P.TranslatesExpand K π U) (hq : Q.TranslatesExpand K π U)
    (hA : ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      Q.FlatExpansion K π O U (fun s => ((r s P Q)⁻¹ • J s P Q) (f s))) :
    HasNormalizedEntryAt K π J r P Q t := by
  obtain ⟨T, he, hT⟩ := LeviParabolic.extend_of_flatExpansion hP hQ hflat hU hcl hO hp hq
    (fun s => (r s P Q)⁻¹ • J s P Q) hA
  exact ⟨T, hT t ht, O, ho, Filter.mem_of_superset (hU.mem_nhds ht) hcl, he⟩

/-- For unramified twists only the expansion of the given quotient on
flat input sections needs to be checked, once height data are available. -/
theorem SameLeviFamily.hasNormalizedEntryAt_unramified
    {ι : Type*} [Fintype ι] {H : M →* _root_.Multiplicative (ι → ℤ)}
    {ρ : Representation ℂ M V} {q : ℝ} {O U : Set (ι → ℂ)} {t : ι → ℂ}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}
    {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ}
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (hU : IsOpen U) (ht : t ∈ U) (hcl : U ⊆ closure O) (ho : IsOpen O) (hO : O ⊆ U)
    (hA : ∀ f : ∀ s, P.toParabolic.sections (unramifiedTwist ρ H q s),
      P.Flat K (unramifiedTwist ρ H q) f →
      Q.FlatExpansion K (unramifiedTwist ρ H q) O U (fun s => ((r s P Q)⁻¹ • J s P Q) (f s))) :
    HasNormalizedEntryAt K (unramifiedTwist ρ H q) J r P Q t :=
  hasNormalizedEntryAt_of_flatExpansion hP.iwasawa hQ.iwasawa
    (unramifiedFlat P K ρ H q hP.isOpen hP.iwasawa hP.trivial) hU ht hcl ho hO
    (hP.translatesExpand ρ q U) (hQ.translatesExpand ρ q U) hA

end Langlands.Endoscopy.GenericIntertwining
