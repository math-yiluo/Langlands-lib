import Langlands.Endoscopy.GenericIntertwining.FlatSectionExtension
import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentAxis
import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue

/-! # Changing compact pictures for unramified families -/

noncomputable section
open Filter Topology Set
namespace Langlands.Endoscopy.GenericIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K L : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {U : Set Λ} {l : Filter Λ}

namespace LeviParabolic

/-- A finite expansion with coefficients analytic on `U`, valid
eventually along `l`. This covers neighbourhoods and denominator loci. -/
def ExpandsAlong (P : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (U : Set Λ) (l : Filter Λ) (f : ∀ s, P.toParabolic.sections (π s)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (g : Fin n → ∀ s, P.toParabolic.sections (π s)),
    (∀ i, AnalyticOnNhd ℂ (a i) U) ∧ (∀ i, P.Flat K π (g i)) ∧
    ∀ᶠ s in l, f s = ∑ i, a i s • g i s

theorem ExpandsAlong.map {f : ∀ s, P.toParabolic.sections (π s)}
    (h : P.ExpandsAlong K π U l f)
    (T : ∀ s, P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s))
    (hT : ∀ g : ∀ s, P.toParabolic.sections (π s), P.Flat K π g →
      Q.ExpandsAlong L π U l (fun s => T s (g s))) :
    Q.ExpandsAlong L π U l (fun s => T s (f s)) := by
  obtain ⟨n, a, g, ha, hg, he⟩ := h
  choose m b v hb hv hB using fun i => hT (g i) (hg i)
  let I := Σ i : Fin n, Fin (m i)
  let u : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let c (j : I) (s : Λ) := a j.1 s * b j.1 j.2 s
  let w (j : I) := v j.1 j.2
  refine ⟨_, fun i => c (u i), fun i => w (u i),
    fun i => (ha _).mul (hb _ _), fun i => hv _ _, ?_⟩
  filter_upwards [he, eventually_all.mpr hB] with s hs hBs
  rw [hs, map_sum, u.sum_comp (fun j => c j s • w j s), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hBs i, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

variable {ι : Type*} [Fintype ι] {H : M →* Multiplicative (ι → ℤ)}
    {ρ : Representation ℂ M V} {q : ℝ}

open private flatExpansion_of_levels from Langlands.Endoscopy.GenericIntertwining.FlatSectionExtension

/-- The height for `K` takes only finitely many values on `L`. -/
theorem Flat.changeCompact (d : P.HeightData K H) (d' : P.HeightData L H)
    {f : ∀ s, P.toParabolic.sections (unramifiedTwist ρ H q s)}
    (hf : P.Flat K (unramifiedTwist ρ H q) f) :
    P.FlatExpansion L (unramifiedTwist ρ H q) univ univ f := by
  obtain ⟨h, hm, hr, h₁⟩ := P.exists_unramifiedHeight H d.iwasawa d.trivial
  have hc : IsLocallyConstant (fun x : L => h x.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Continuous (fun y : L => x.val⁻¹ * y.val) :=
      continuous_const.mul continuous_subtype_val
    have hx : x.val⁻¹ * x.val ∈ K := by rw [inv_mul_cancel]; exact K.one_mem
    filter_upwards [ht.continuousAt (x := x) (d.isOpen.mem_nhds hx)] with y hy
    simpa only [mul_inv_cancel_left] using hr x.val _ hy
  let : CompactSpace L := isCompact_iff_compactSpace.mp d'.compact
  refine flatExpansion_of_levels 0 d'.iwasawa
    (unramifiedFlat P L ρ H q d'.isOpen d'.iwasawa d'.trivial)
    (fun x => h x.val) hc.range_finite
    (fun b s => (unramifiedCharacter (MonoidHom.id _) q s b : ℂ)) ?_
    (fun x => P.toParabolic.eval _ (f 0) x.val) ?_
  · intro b t _
    change AnalyticAt ℂ (fun s : ι → ℂ => Complex.exp
      (-(∑ i, s i * ((b.toAdd i : ℤ) : ℂ)) * (Real.log q : ℂ))) t
    apply AnalyticAt.cexp
    refine AnalyticAt.mul (AnalyticAt.neg (Finset.analyticAt_fun_sum _ ?_)) analyticAt_const
    intro i _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt t).mul
      analyticAt_const
  · intro s x
    change P.toParabolic.eval _ (f s) x.val = _
    obtain ⟨p, hp, k, hk, hpk⟩ := d.iwasawa x.val
    have hl : h x.val = H (P.toParabolic.split.projection ⟨p, hp⟩) := by
      rw [hpk, hm ⟨p, hp⟩ k, h₁ k hk, mul_one]
    rw [hl, hpk]
    have e := hf.eval_mul_unramified s 0 ⟨p, hp⟩ hk
    rw [sub_zero, unramifiedCharacter_congr H (MonoidHom.id _) q s
      (m := P.toParabolic.split.projection ⟨p, hp⟩)
      (m' := H (P.toParabolic.split.projection ⟨p, hp⟩)) rfl] at e
    exact e

variable {U' : Set (ι → ℂ)} {l' : Filter (ι → ℂ)}

theorem Flat.expandsAlong (d : P.HeightData K H) (d' : P.HeightData L H)
    {f : ∀ s, P.toParabolic.sections (unramifiedTwist ρ H q s)}
    (hf : P.Flat K (unramifiedTwist ρ H q) f) :
    P.ExpandsAlong L (unramifiedTwist ρ H q) U' l' f := by
  obtain ⟨n, a, g, ha, hg, he⟩ := hf.changeCompact d d'
  exact ⟨n, a, g, fun i s _ => ha i s trivial, hg, Eventually.of_forall fun s => he s trivial⟩

theorem ExpandsAlong.changeCompact (d : P.HeightData K H) (d' : P.HeightData L H)
    {f : ∀ s, P.toParabolic.sections (unramifiedTwist ρ H q s)}
    (hf : P.ExpandsAlong K (unramifiedTwist ρ H q) U' l' f) :
    P.ExpandsAlong L (unramifiedTwist ρ H q) U' l' f :=
  hf.map (Q := P) (fun _ => LinearMap.id) (fun _ h => h.expandsAlong d d')

theorem HolomorphicEntryAt.changeCompact
    {A : ∀ s, (P.toParabolic.ind (unramifiedTwist ρ H q s)).IntertwiningMap
      (Q.toParabolic.ind (unramifiedTwist ρ H q s))}
    {t : ι → ℂ} (h : P.HolomorphicEntryAt Q K (unramifiedTwist ρ H q) A t)
    (hP : P.HeightData K H) (hP' : P.HeightData L H)
    (hQ : Q.HeightData K H) (hQ' : Q.HeightData L H) :
    P.HolomorphicEntryAt Q L (unramifiedTwist ρ H q) A t := by
  intro f hf
  have hf' := hf.expandsAlong (U' := {t}) (l' := 𝓝 t) hP' hP
  have he : Q.ExpandsAlong K (unramifiedTwist ρ H q) {t} (𝓝 t) (fun s => A s (f s)) := by
    apply hf'.map (fun s => (A s).toLinearMap)
    intro g hg
    obtain ⟨n, a, v, ha, hv, he⟩ := h g hg
    exact ⟨n, a, v, fun i s hs => by rw [mem_singleton_iff.mp hs]; exact ha i, hv, he⟩
  obtain ⟨n, a, v, ha, hv, he⟩ := he.changeCompact hQ hQ'
  exact ⟨n, a, v, fun i => ha i t (mem_singleton t), hv, he⟩

end LeviParabolic

namespace SameLeviFamily
variable {ι : Type*} [Fintype ι] {H : M →* _root_.Multiplicative (ι → ℤ)}
    {ρ : Representation ℂ M V} {q : ℝ} {S : Set (LeviParabolic M)}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}
    {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ} {t : ι → ℂ}
    {d : LeviParabolic M → LeviParabolic M → ℕ}

/-- The same entry denominators work in the second compact picture. -/
theorem MeromorphicOn.changeCompact (h : MeromorphicOn K S (unramifiedTwist ρ H q) J)
    (hK : ∀ P ∈ S, P.HeightData K H) (hL : ∀ P ∈ S, P.HeightData L H) :
    MeromorphicOn L S (unramifiedTwist ρ H q) J := by
  intro P hp Q hq
  obtain ⟨D, hD, hn, hT⟩ := h P hp Q hq
  refine ⟨D, hD, hn, ?_⟩
  intro f hf
  let l := 𝓟 {s | D s ≠ 0}
  have hf' := hf.expandsAlong (U' := univ) (l' := l) (hL P hp) (hK P hp)
  have he : Q.ExpandsAlong K (unramifiedTwist ρ H q) univ l
      (fun s => D s • J s P Q (f s)) := by
    apply hf'.map (fun s => D s • (J s P Q).toLinearMap)
    intro g hg
    obtain ⟨n, a, v, ha, hv, he⟩ := hT g hg
    exact ⟨n, a, v, ha, hv, eventually_principal.mpr he⟩
  obtain ⟨n, a, v, ha, hv, he⟩ := he.changeCompact (hK Q hq) (hL Q hq)
  exact ⟨n, a, v, ha, hv, eventually_principal.mp he⟩

theorem HolomorphicAt.changeCompact (h : HolomorphicAt K S (unramifiedTwist ρ H q) J t)
    (hK : ∀ P ∈ S, P.HeightData K H) (hL : ∀ P ∈ S, P.HeightData L H) :
    HolomorphicAt L S (unramifiedTwist ρ H q) J t := by
  intro P hp Q hq
  exact LeviParabolic.HolomorphicEntryAt.changeCompact
    (A := fun s => J s P Q) (h P hp Q hq) (hK P hp) (hL P hp) (hK Q hq) (hL Q hq)

theorem AdjacentNormalization.changeCompact
    (h : AdjacentNormalization K S d (unramifiedTwist ρ H q) J r)
    (hK : ∀ P ∈ S, P.HeightData K H) (hL : ∀ P ∈ S, P.HeightData L H) :
    AdjacentNormalization L S d (unramifiedTwist ρ H q) J r := by
  intro P hp Q hq hd
  obtain ⟨hprod, he⟩ := h P hp Q hq hd
  refine ⟨hprod, fun s hs => ?_⟩
  obtain ⟨T, ht, hrest⟩ := he s hs
  exact ⟨T, ht.changeCompact (hK P hp) (hL P hp) (hK Q hq) (hL Q hq), hrest⟩

theorem IsNormalizedValue.changeCompact {R : SameLeviFamily M (unramifiedTwist ρ H q t)}
    (h : IsNormalizedValue K S (unramifiedTwist ρ H q) J r t R)
    (hK : ∀ P ∈ S, P.HeightData K H) (hL : ∀ P ∈ S, P.HeightData L H) :
    IsNormalizedValue L S (unramifiedTwist ρ H q) J r t R := by
  obtain ⟨B, hb, hrest⟩ := h
  exact ⟨B, hb.changeCompact hK hL, hrest⟩

/-- The choice is made from the same predicate, including when the
predicate has no witness and the definition returns zero. -/
theorem normalizedValue_changeCompact
    (hK : ∀ P ∈ S, P.HeightData K H) (hL : ∀ P ∈ S, P.HeightData L H) :
    normalizedValue K S (unramifiedTwist ρ H q) J r t =
      normalizedValue L S (unramifiedTwist ρ H q) J r t := by
  classical
  have he : IsNormalizedValue K S (unramifiedTwist ρ H q) J r t =
      IsNormalizedValue L S (unramifiedTwist ρ H q) J r t :=
    funext fun _ => propext ⟨fun h => h.changeCompact hK hL, fun h => h.changeCompact hL hK⟩
  exact congrArg (fun A : SameLeviFamily M (unramifiedTwist ρ H q t) → Prop =>
    if h : ∃ R, A R then extendByZero S h.choose else fun _ _ => 0) he

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
