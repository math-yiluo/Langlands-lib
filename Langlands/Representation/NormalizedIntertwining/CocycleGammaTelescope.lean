import Langlands.Representation.NormalizedIntertwining.CocycleReduction
import Langlands.Representation.NormalizedIntertwining.CocycleIdentity

/-! # Telescoping the composition of an unnormalized intertwiner with its opposite -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Set Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N}

set_option maxHeartbeats 4000000 in
/-- For a length-additive product the self-dual unnormalized presentations satisfy the
cleared cocycle relation at every parameter. -/
theorem unnormalizedCleared_of_length_additive
    (hintegral : IntegralCocycleStatement.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (R : RationalFamily π (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (fun s => permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s)))
    (hP : IsSelfDualUnnormalizedPresentation F ψ ν σ π P)
    (hQ : IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) τ
      (permutedBlocks σ π) Q)
    (hR : IsSelfDualUnnormalizedPresentation F ψ ν (τ * σ) π R)
    (s : Fin B.length → ℂ) :
    R.denAt s • (Q.num (permutedParameter σ s)).comp (P.num s) =
      (P.denAt s * Q.denAt (permutedParameter σ s)) • R.num s := by
  obtain ⟨c₁, hM₁⟩ := hP
  obtain ⟨c₂, hM₂⟩ := hQ
  obtain ⟨c₃, hM₃⟩ := hR
  let c := max c₁ (max c₂ c₃)
  let S := permutedParameter σ
  have hreg₁ := isOpen_dense_regular P id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hreg₂ := isOpen_dense_regular Q S (permutedParameterCLM σ) (fun _ => rfl)
    (permutedParameter_surjective σ)
  have hreg₃ := isOpen_dense_regular R id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hd := isOpen_dense_inter (isOpen_dense_inter hreg₁ hreg₂) hreg₃
  have hopen := isOpen_convergenceRegion B.length c
  have hn := hd.2.inter_open_nonempty _ hopen (convergenceRegion_nonempty B.length c)
  refine comp_eq_of_eqOn_open S (permutedParameterCLM σ) (fun _ => rfl)
    P Q R (hopen.inter hd.1) hn ?_ s
  rintro t ⟨ht : t ∈ convergenceRegion B.length c, ⟨⟨htP, htQ⟩, htR⟩⟩
  have ht₁ := hM₁ t fun ij hij =>
    (le_max_left c₁ (max c₂ c₃)).trans_lt
      (ht ij.1 ij.2 ((mem_permutationInversions_iff _ _ _).1 hij).1)
  have ht₃ := hM₃ t fun ij hij =>
    ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃))).trans_lt
      (ht ij.1 ij.2 ((mem_permutationInversions_iff _ _ _).1 hij).1)
  have ht₂ := hM₂ (S t) fun ij hij => by
    let ij' := permutationOnPairs σ.symm ij
    have hmem : ij' ∈ permutationInversions B.length (τ * σ) := by
      rw [(permutationInversions_mul_of_length_additive τ σ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩)
    exact ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃))).trans_lt
      (ht ij'.1 ij'.2 ((mem_permutationInversions_iff _ _ _).1 hmem).1)
  have hlencard : (permutationInversions B.length (τ * σ)).card =
      (permutationInversions B.length σ).card + (permutationInversions B.length τ).card := by
    rw [add_comm]
    simpa only [permutationInversionCount_eq_card_permutationInversions] using hlen
  have hcomp := hintegral p F ψ ν N B π hπ σ τ hlencard t
    (P.value t) (Q.value (S t)) (R.value t) ht₁.2 ht₂.2 ht₃.2
  have hcomp' : (Q.value (S t)).comp (P.value t) = R.value t := hcomp
  exact cleared_of_value_comp htP htQ htR hcomp'

section Algebra

variable {G : Type*} [Monoid G] {V₀ V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₀] [Module ℂ V₀]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃]
  [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄] {ρ₀ : Representation ℂ G V₀}
  {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}
  {ρ₄ : Representation ℂ G V₄}

/-- Replace both factors of a composite by equal maps. -/
theorem intertwining_comp_eq_of_eq {a a' : ρ₀.IntertwiningMap ρ₁}
    {b b' : ρ₁.IntertwiningMap ρ₂} {c : ρ₀.IntertwiningMap ρ₂} (ha : a = a') (hb : b = b')
    (h : b'.comp a' = c) : b.comp a = c := by
  subst ha hb
  exact h

/-- The bookkeeping of one telescoping step: if `P = b a`, `Q = d c`, `m = d e`, `e = ι₁`,
`y · c b = ι₁` and `x · m a = ι₀`, then `(x y) · Q P = ι₀`. -/
theorem intertwining_telescope_algebra {a : ρ₀.IntertwiningMap ρ₁}
    {b : ρ₁.IntertwiningMap ρ₂} {c : ρ₂.IntertwiningMap ρ₃} {d : ρ₃.IntertwiningMap ρ₄}
    {e ι₁ : ρ₁.IntertwiningMap ρ₃} {m : ρ₁.IntertwiningMap ρ₄} {P : ρ₀.IntertwiningMap ρ₂}
    {Q : ρ₂.IntertwiningMap ρ₄} {ι₀ : ρ₀.IntertwiningMap ρ₄} {x y : ℂ}
    (v₁ : b.comp a = P) (v₂ : d.comp c = Q) (v₃ : d.comp e = m) (he : e = ι₁)
    (hadj : y • c.comp b = ι₁) (hih : x • m.comp a = ι₀) :
    (x * y) • Q.comp P = ι₀ := by
  subst v₁ v₂ v₃ hih he
  subst hadj
  refine DFunLike.ext _ _ fun f => ?_
  change (x * y) • d (c (b (a f))) = x • d (y • c (b (a f)))
  rw [map_smul, smul_smul]

end Algebra

set_option maxHeartbeats 4000000 in
/-- At parameters where the three presentations are regular, the values of the self-dual
presentations of a length-additive product compose. -/
theorem unnormalizedValue_of_length_additive
    (hintegral : IntegralCocycleStatement.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (R : RationalFamily π (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (fun s => permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s)))
    (hP : IsSelfDualUnnormalizedPresentation F ψ ν σ π P)
    (hQ : IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) τ
      (permutedBlocks σ π) Q)
    (hR : IsSelfDualUnnormalizedPresentation F ψ ν (τ * σ) π R)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) (hRs : R.IsRegularAt s) :
    (Q.value (permutedParameter σ s)).comp (P.value s) = R.value s :=
  value_comp_of_cleared hPs hQs hRs
    (unnormalizedCleared_of_length_additive hintegral hπ hlen P Q R hP hQ hR s)

/-- A self-dual presentation of a permutation equal to `1` is regular everywhere, and its
value is the identity. -/
theorem unnormalized_value_of_eq_one
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {σ : Equiv.Perm (Fin B.length)} (hσ : σ = 1)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hP : IsSelfDualUnnormalizedPresentation F ψ ν σ π P) (s : Fin B.length → ℂ) :
    P.IsRegularAt s ∧ P.value s = inducedIdentity π s hσ := by
  subst σ
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  obtain ⟨c, hc⟩ := hP
  obtain ⟨hden, hint⟩ := hc s (by simp [permutationInversions_id_eq_empty])
  exact ⟨hden, intertwiningIntegral_one (T := T) ν.val.measure π s (P.value s) hint⟩

/-- For `ρσ = 1`: for all self-dual presentations of `M(σ, π, ·)` and `M(ρ, σπ, ·)` there is
a dense open set of parameters `s` where both are regular and
`c(s) · M(ρ, σπ, σs) ∘ M(σ, π, s)` is the identity. -/
def InverseScalarOn (σ ρ : Equiv.Perm (Fin B.length)) (h : ρ * σ = 1)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (c : (Fin B.length → ℂ) → ℂ) : Prop :=
  ∀ (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) ρ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) ρ)),
    IsSelfDualUnnormalizedPresentation F ψ ν σ π P →
    IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) ρ
      (permutedBlocks σ π) Q →
    ∃ W : Set (Fin B.length → ℂ), IsOpen W ∧ Dense W ∧ ∀ s ∈ W,
      P.IsRegularAt s ∧ Q.IsRegularAt (permutedParameter σ s) ∧
        c s • (Q.value (permutedParameter σ s)).comp (P.value s) = inducedIdentity π s h

set_option maxHeartbeats 2000000 in
/-- The relation depends on the second permutation only through its value, and on the
scalar only through its values. -/
theorem InverseScalarOn.congr {σ ρ ρ' : Equiv.Perm (Fin B.length)} {h : ρ * σ = 1}
    (h' : ρ' * σ = 1) (e : ρ = ρ')
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {c c' : (Fin B.length → ℂ) → ℂ} (hc : ∀ s, c s = c' s)
    (H : InverseScalarOn (ν := ν) σ ρ h π c) : InverseScalarOn (ν := ν) σ ρ' h' π c' := by
  subst e
  intro P Q hP hQ
  obtain ⟨W, hWo, hWd, hW⟩ := H P Q hP hQ
  refine ⟨W, hWo, hWd, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hW s hs
  exact ⟨h1, h2, by rw [← hc s]; exact h3⟩

/-- The preimage of a dense open set under `s ↦ σs` is dense and open. -/
theorem isOpen_dense_preimage_permutedParameter (σ : Equiv.Perm (Fin B.length))
    {W : Set (Fin (permutedShape B σ).length → ℂ)} (hW : IsOpen W ∧ Dense W) :
    IsOpen (permutedParameter σ ⁻¹' W) ∧ Dense (permutedParameter σ ⁻¹' W) :=
  ⟨hW.1.preimage (permutedParameterCLM σ).continuous,
    hW.2.preimage ((permutedParameterCLM σ).isOpenMap (permutedParameter_surjective σ))⟩

set_option maxHeartbeats 8000000 in
/-- **One telescoping step.** For an involution `t` with `ℓ(tw) = ℓ(t) + ℓ(w)` and
`ℓ(w⁻¹t) = ℓ(w⁻¹) + ℓ(t)`, the relations for `(w, w⁻¹)` on `π` and for `(t, t)` on `wπ` give
the relation for `(tw, w⁻¹t)` on `π`, with the product scalar. -/
theorem inverseScalarOn_step
    (hint : IntegralCocycleStatement.{uF, uV})
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {w t : Equiv.Perm (Fin B.length)} (ht : t * t = 1)
    (hlenσ : permutationInversionCount B.length (t * w) =
      permutationInversionCount B.length t + permutationInversionCount B.length w)
    (hlenτ : permutationInversionCount B.length (w⁻¹ * t) =
      permutationInversionCount B.length w⁻¹ + permutationInversionCount B.length t)
    (h₁ : w⁻¹ * (t * t) * w = 1) (h₂ : w⁻¹ * t * (t * w) = 1)
    {cw : (Fin B.length → ℂ) → ℂ} {ct : (Fin (permutedShape B w).length → ℂ) → ℂ}
    (hIH : InverseScalarOn (ν := ν) w (w⁻¹ * (t * t)) h₁ π cw)
    (hadj : InverseScalarOn (ν := ν) (B := permutedShape B w) t t ht (permutedBlocks w π) ct) :
    InverseScalarOn (ν := ν) (t * w) (w⁻¹ * t) h₂ π
      (fun s => cw s * ct (permutedParameter w s)) := by
  intro P Q hP hQ
  have hwπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible ((permutedBlocks w π) i).representation ∧
        ((permutedBlocks w π) i).IsAdmissible := fun i => hπ _
  have hσπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible ((permutedBlocks (t * w) π) i).representation ∧
        ((permutedBlocks (t * w) π) i).IsAdmissible := fun i => hπ _
  have htσπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible ((permutedBlocks (B := permutedShape B (t * w)) t
        (permutedBlocks (t * w) π)) i).representation ∧
        ((permutedBlocks (B := permutedShape B (t * w)) t
          (permutedBlocks (t * w) π)) i).IsAdmissible := fun i => hπ _
  obtain ⟨Pw, hPw⟩ := hM p F ψ ν N B π hπ w
  obtain ⟨Pt, hPt⟩ := hM p F ψ ν N _ _ hwπ t
  obtain ⟨Qt, hQt⟩ := hM p F ψ ν N _ _ hσπ t
  obtain ⟨Qr, hQr⟩ := hM p F ψ ν N _ _ htσπ w⁻¹
  obtain ⟨E, hE⟩ := hM p F ψ ν N _ _ hwπ (t * t)
  obtain ⟨H, hH⟩ := hM p F ψ ν N _ _ hwπ (w⁻¹ * (t * t))
  obtain ⟨W₁, hW₁o, hW₁d, hW₁⟩ := hIH Pw H hPw hH
  obtain ⟨W₂, hW₂o, hW₂d, hW₂⟩ := hadj Pt Qt hPt hQt
  have hR₁ := isOpen_dense_regular P id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hR₂ := isOpen_dense_regular Q (permutedParameter (t * w))
    (permutedParameterCLM (t * w)) (fun _ => rfl) (permutedParameter_surjective (t * w))
  have hR₃ := isOpen_dense_regular Qr
    (fun s => permutedParameter (B := permutedShape B (t * w)) t (permutedParameter (t * w) s))
    ((permutedParameterCLM (B := permutedShape B (t * w)) t).comp
      (permutedParameterCLM (t * w))) (fun _ => rfl)
    ((permutedParameter_surjective (B := permutedShape B (t * w)) t).comp
      (permutedParameter_surjective (t * w)))
  have hpre := isOpen_dense_preimage_permutedParameter w ⟨hW₂o, hW₂d⟩
  have hd := isOpen_dense_inter ⟨hW₁o, hW₁d⟩
    (isOpen_dense_inter hpre (isOpen_dense_inter hR₁ (isOpen_dense_inter hR₂ hR₃)))
  refine ⟨_, hd.1, hd.2, ?_⟩
  rintro s ⟨hs₁, hs₂, hPs, hQs, hQrs⟩
  obtain ⟨hPws, hHs, hIHs⟩ := hW₁ s hs₁
  obtain ⟨hPts, hQts, hadjs⟩ := hW₂ _ hs₂
  refine ⟨hPs, hQs, ?_⟩
  have hlenE : permutationInversionCount B.length (w⁻¹ * (t * t)) =
      permutationInversionCount B.length w⁻¹ + permutationInversionCount B.length (t * t) := by
    rw [ht, mul_one, permutationInversionCount_one, add_zero]
  obtain ⟨hEs, hEv⟩ := unnormalized_value_of_eq_one (ν := ν) (B := permutedShape B w)
    (π := permutedBlocks w π) (σ := t * t) ht E hE (permutedParameter w s)
  have v₁ := unnormalizedValue_of_length_additive (ν := ν) hint hπ hlenσ Pw Pt P hPw hPt hP
    hPws hPts hPs
  have v₂ := unnormalizedValue_of_length_additive (ν := ν) hint hσπ hlenτ Qt Qr Q hQt hQr hQ
    hQts hQrs hQs
  have v₃ := unnormalizedValue_of_length_additive (ν := ν) hint hwπ hlenE E Qr H hE hQr hH
    hEs hQrs hHs
  exact intertwining_telescope_algebra v₁ v₂ v₃ hEv hadjs hIHs

set_option maxHeartbeats 8000000 in
/-- **Telescoping.** Suppose that for every `w` and every adjacent pair `k, k + 1`, the
composite of the two adjacent intertwiners on `wπ` is the identity after multiplication by
`κ (w⁻¹ k) (w⁻¹ (k + 1)) (s'_k - s'_{k+1})`. Then for `ρσ = 1` the composite
`M(ρ, σπ, σs) ∘ M(σ, π, s)` is the identity after multiplication by the product of
`κ i j (s_i - s_j)` over the inversions `(i, j)` of `σ`. -/
theorem inverseScalarOn_telescope
    (hint : IntegralCocycleStatement.{uF, uV})
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (κ : Fin B.length → Fin B.length → ℂ → ℂ)
    (hadj : ∀ (w : Equiv.Perm (Fin B.length)) (k l : Fin B.length), k.val + 1 = l.val →
      InverseScalarOn (ν := ν) (B := permutedShape B w) (Equiv.swap k l) (Equiv.swap k l)
        (Equiv.swap_mul_self k l) (permutedBlocks w π)
        (fun s' => κ (w⁻¹ k) (w⁻¹ l) (s' k - s' l)))
    (σ ρ : Equiv.Perm (Fin B.length)) (h : ρ * σ = 1) :
    InverseScalarOn (ν := ν) σ ρ h π
      (fun s => ∏ ij ∈ permutationInversions B.length σ, κ ij.1 ij.2 (s ij.1 - s ij.2)) := by
  classical
  generalize hn : permutationInversionCount B.length σ = n
  induction n generalizing σ ρ with
  | zero =>
    have hσ : σ = 1 := by
      by_contra hσ
      obtain ⟨k, hk, hd⟩ := SegmentFullJacquet.exists_descent_of_ne_one hσ
      have hmem : ((⟨k, by omega⟩ : Fin B.length), (⟨k + 1, hk⟩ : Fin B.length)) ∈
          permutationInversions B.length σ := by
        rw [mem_permutationInversions_iff]
        exact ⟨by simp [Fin.lt_def], hd⟩
      rw [permutationInversionCount_eq_card_permutationInversions, Finset.card_eq_zero] at hn
      simp [hn] at hmem
    subst hσ
    have hρ : ρ = 1 := by simpa using h
    subst hρ
    intro P Q hP hQ
    refine ⟨Set.univ, isOpen_univ, dense_univ, fun s _ => ?_⟩
    obtain ⟨hPs, hPv⟩ := unnormalized_value_of_eq_one (ν := ν) rfl P hP s
    obtain ⟨hQs, hQv⟩ := unnormalized_value_of_eq_one (ν := ν) (B := permutedShape B 1)
      (π := permutedBlocks 1 π) rfl Q hQ (permutedParameter 1 s)
    refine ⟨hPs, hQs, ?_⟩
    simp only [permutationInversions_id_eq_empty, Finset.prod_empty, one_smul]
    exact intertwining_comp_eq_of_eq hPv hQv (by rfl)
  | succ n ih =>
    have hσ1 : σ⁻¹ ≠ 1 := by
      intro h1
      rw [inv_eq_one] at h1
      subst h1
      rw [permutationInversionCount_one] at hn
      omega
    obtain ⟨i, j, hij, hd⟩ : ∃ i j : Fin B.length, i.val + 1 = j.val ∧ σ⁻¹ j < σ⁻¹ i := by
      obtain ⟨k, hk, hd⟩ := SegmentFullJacquet.exists_descent_of_ne_one hσ1
      exact ⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, rfl, hd⟩
    have hdrop := permutationInversionCount_mul_simpleReflection hij hd
    have hcount_t : permutationInversionCount B.length (simpleReflection i j) = 1 :=
      permutationInversionCount_simpleReflection hij
    have ht : simpleReflection i j * simpleReflection i j = 1 := by simp [simpleReflection]
    have htinv : (simpleReflection i j)⁻¹ = simpleReflection i j := by simp [simpleReflection]
    have hinv_t : permutationInversions B.length (simpleReflection i j) = {(i, j)} :=
      permutationInversions_adjacentSwap hij
    suffices key : ∀ t : Equiv.Perm (Fin B.length),
        permutationInversionCount B.length (σ⁻¹ * t) + 1 =
          permutationInversionCount B.length σ⁻¹ →
        permutationInversionCount B.length t = 1 → ∀ ht : t * t = 1, t⁻¹ = t →
        permutationInversions B.length t = {(i, j)} →
        (∀ w : Equiv.Perm (Fin B.length),
          InverseScalarOn (ν := ν) (B := permutedShape B w) t t ht (permutedBlocks w π)
            (fun s' => κ (w⁻¹ i) (w⁻¹ j) (s' i - s' j))) →
        InverseScalarOn (ν := ν) σ ρ h π
          (fun s => ∏ ij ∈ permutationInversions B.length σ, κ ij.1 ij.2 (s ij.1 - s ij.2)) from
      key _ hdrop hcount_t ht htinv hinv_t fun w => hadj w i j hij
    clear hadj hd hσ1 hdrop hcount_t ht htinv hinv_t
    intro t hdrop hcount_t ht htinv hinv_t hadj'
    obtain ⟨w, rfl⟩ : ∃ w, σ = t * w := ⟨t * σ, by rw [← mul_assoc, ht, one_mul]⟩
    have hwinv : (t * w)⁻¹ * t = w⁻¹ := by rw [mul_inv_rev, htinv, mul_assoc, ht, mul_one]
    rw [hwinv, permutationInversionCount_inv, permutationInversionCount_inv] at hdrop
    have hw : permutationInversionCount B.length w = n := by omega
    have hlenσ : permutationInversionCount B.length (t * w) =
        permutationInversionCount B.length t + permutationInversionCount B.length w := by
      rw [hcount_t]
      omega
    have hlenτ : permutationInversionCount B.length (w⁻¹ * t) =
        permutationInversionCount B.length w⁻¹ + permutationInversionCount B.length t := by
      rw [show w⁻¹ * t = (t * w)⁻¹ by rw [mul_inv_rev, htinv], permutationInversionCount_inv,
        permutationInversionCount_inv, hcount_t]
      omega
    obtain rfl : ρ = w⁻¹ * t := by
      calc ρ = ρ * (t * w) * (t * w)⁻¹ := by group
        _ = (t * w)⁻¹ := by rw [h, one_mul]
        _ = w⁻¹ * t := by rw [mul_inv_rev, htinv]
    have h₁ : w⁻¹ * (t * t) * w = 1 := by rw [ht, mul_one, inv_mul_cancel]
    have hIH := ih w (w⁻¹ * (t * t)) h₁ hw
    have hstep := inverseScalarOn_step (ν := ν) hint hM hπ ht hlenσ hlenτ h₁ h hIH (hadj' w)
    refine hstep.congr h rfl fun s => ?_
    have hU := permutationInversions_mul_of_length_additive t w hlenσ
    rw [hU.1, Finset.prod_union hU.2, Finset.prod_map, hinv_t, Finset.prod_singleton]
    rfl

end Langlands.NormalizedIntertwining
