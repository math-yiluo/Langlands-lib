import Langlands.Endoscopy.Cover.PinnedLabel
import Langlands.Endoscopy.Cover.PinnedLatticeProof
import Langlands.Endoscopy.Cover.AdaptedPinningProof
import Langlands.Endoscopy.Cover.AdaptedSignsProof
import Langlands.Endoscopy.Cover.EndoscopicLabelProof

/-! # The two-torsion ambiguity for all adapted pinnings -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic LocalDuality Parameter Rigid TransferFactor EndoscopicPair

universe u

section Labels

variable {Γ N Y J : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup N] [AddCommGroup Y] {n : ℕ}
    {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ Y} {f : τ.IntertwiningMap ρ}
    {e : Module.Basis J ℤ N} {π : Γ →* Equiv.Perm J} {j : DualPoints Y →* ComplexGL n}
    {m : Γ → ComplexGL n} {Q : (J → ℂ → ComplexGL n) → Prop}

private theorem change_signs {U : J → ℂ → ComplexGL n} (hi : ∀ i, Function.Injective (U i))
    (hπ : ∀ σ i, τ σ (e i) = e (π σ i)) {p p' : HyperCocycle f}
    (h : IsEndoscopicLabel f e π j m U p) {d : J → ℂˣ} (hd : ∀ i, d i ^ 2 = 1)
    (h' : IsEndoscopicLabel f e π j m (scaleRoots U d) p') :
    ∃ t : DualPoints N, t ^ 2 = 1 ∧ ∀ σ,
      (HyperCocycle.snd f p σ)⁻¹ * HyperCocycle.snd f p' σ = t * dualAct τ σ t⁻¹ := by
  refine ⟨adjointPoint e d, ?_, fun σ => ?_⟩
  · apply basis_ext e
    intro i
    rw [MonoidHom.pow_apply, adjointPoint_basis, hd, MonoidHom.one_apply]
  apply basis_ext e
  intro i
  let k := (π σ)⁻¹ i
  let a := HyperCocycle.snd f p σ (ofAdd (e i))
  let a' := HyperCocycle.snd f p' σ (ofAdd (e i))
  have hc : a * d k = d i * a' := by
    have he := h'.2 σ i 1
    simp only [scaleRoots, mul_one] at he
    apply Units.ext
    exact hi i ((h.2 σ i (d k)).symm.trans he)
  change a⁻¹ * a' = adjointPoint e d (ofAdd (e i)) *
    (adjointPoint e d (ofAdd (τ σ⁻¹ (e i))))⁻¹
  rw [hπ, map_inv, adjointPoint_basis, adjointPoint_basis]
  have hinv (l) : (d l)⁻¹ = d l := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hd])
  change a⁻¹ * a' = d i * (d k)⁻¹
  rw [hinv, inv_mul_eq_iff_eq_mul, ← mul_assoc, mul_comm a, mul_assoc, hc, ← mul_assoc,
    ← pow_two, hd, one_mul]

private theorem common_label (hj : Function.Injective j)
    (hπ : ∀ σ i, τ σ (e i) = e (π σ i)) (hQ : ∃ U, Q U)
    (hall : ∀ U, Q U → (∀ i, Function.Injective (U i)) ∧
      (∀ U', Q U' → ∃ d : J → ℂˣ, (∀ i, d i ^ 2 = 1) ∧ U' = scaleRoots U d) ∧
      ∃ p : HyperCocycle f, IsEndoscopicLabel f e π j m U p ∧
        (∀ p', IsEndoscopicLabel f e π j m U p' → p' = p) ∧ p ^ 2 = 1) :
    HasCommonLabel f e π j m Q := by
  refine ⟨hQ, fun U hU => ?_⟩
  obtain ⟨hi, hscale, p, h, hu, hp⟩ := hall U hU
  refine ⟨p, h, hu, hp, fun U' hU' p' h' => ?_⟩
  obtain ⟨-, -, p'', -, hu', hp''⟩ := hall U' hU'
  have hp' : p' ^ 2 = 1 := (hu' p' h').symm ▸ hp''
  obtain ⟨d, hd, rfl⟩ := hscale U' hU'
  have hz : HyperCocycle.fst f p = HyperCocycle.fst f p' := by
    apply (TwoCocycle.rep ρ).injective
    apply Subtype.ext
    funext w
    exact hj (mul_right_cancel ((h.1 w.1 w.2).symm.trans (h'.1 w.1 w.2)))
  obtain ⟨t, ht, hdiff⟩ := change_signs hi hπ h hd h'
  have hc : SameHyperClass f p p' := ⟨hz, t, hdiff⟩
  exact ⟨hz, ⟨t, ht, hdiff⟩, (hyperClass_eq f p p').mpr hc, hp',
    (hyperCocycle.{u,u,u,u} f).2.2.2.2.1 2 p p' hp hp' hc⟩

end Labels

private theorem section_locally_constant {Γ I X Y : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Fintype I] [AddCommGroup X] [AddCommGroup Y]
    {n : ℕ} {L : Subgroup (ComplexGL n × Γ)}
    {P : RootPairing I ℤ X Y} [P.IsReduced] {b : P.Base}
    {ρ : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut P}
    {j : DualPoints Y →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}
    {s : Γ → ComplexGL n} (V : DualTits.TwistData L P b ρ δ (.id Γ) j x s)
    (hs : IsLocallyConstant s) (hρ : IsLocallyConstant ρ) :
    IsLocallyConstant (fun σ => V.lift σ * s σ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hri : IsLocallyConstant (fun w : Γ => ρ w⁻¹) := hρ.comp_continuous continuous_inv
  filter_upwards [hs.eventually_eq σ, hri.eventually_eq σ] with w hw hw'
  have he : V.omega w = V.omega σ := by
    apply V.eq_omega
    intro t
    have ha := V.omega_spec w t
    simp only [MonoidHom.id_apply, hw, hw'] at ha
    exact ha
  rw [DualTits.TwistData.lift, he, hw]
  rfl

theorem pinnedLabel : PinnedLabelStatement.{u} := by
  intro F K _ _ _ _ H _ _ hH d I _ P hred b L D δ s B y j ρ q V hB hy hs m a f R c
  obtain ⟨-, -, -, hρ, e, ⟨he, π, ⟨hp, hπ⟩, -⟩, -⟩ :=
    pinnedLattice F K H hH d hy.rational
  have hm : IsLocallyConstant m := section_locally_constant V hs hρ
  have hact (σ t) : m σ * j t * (m σ)⁻¹ = j (dualAct ρ σ t) := by
    refine Eq.trans ?_ ((V.isGaloisWeylTwist σ).2 t)
    dsimp only [m]
    group
  have hperm (σ) (i : c.support) : ρ (q σ) (R.coroot i) = R.coroot (π σ i) := by
    refine (congrArg (ρ σ) (he i).symm).trans ?_
    exact (a.corootMap_galois K σ (e i)).trans
      ((congrArg f (hπ σ i)).trans (he (π σ i)))
  let Q := fun U : c.support → ℂ → ComplexGL L.n =>
    ∃ Z y', IsWeakChevalley V.lifts Z ∧ IsDualGroupData B d q j y' ∧
      IsAdaptedAtOne P Z c U ∧ U = fun i r => y' i.val (ofAdd r)
  have hQ : ∃ U, Q U := by
    obtain ⟨x, -, -, hx, -⟩ := weakChevalley F K d.torus I P b _ L D V.lifts
    let Z := fun k => D.matrix (x (D.datum.indexEquiv.symm k)).unitPoint
    obtain ⟨t, ht, ha⟩ :=
      adaptedPinning F K H d I P b _ q L D B V.lifts Z y hB hx hy
    exact ⟨_, Z, _, hx, ht, ha, rfl⟩
  have hall (U) (hU : Q U) :
      (∀ σ, (m σ, σ) ∈ B) ∧
      (∀ i, Function.Injective (U i)) ∧
      (∀ U', Q U' → ∃ r : c.support → ℂˣ, (∀ i, r i ^ 2 = 1) ∧ U' = scaleRoots U r) ∧
      ∃ p : HyperCocycle f, IsEndoscopicLabel f e π j m U p ∧
        (∀ p', IsEndoscopicLabel f e π j m U p' → p' = p) ∧ p ^ 2 = 1 := by
    obtain ⟨Z, y', hz, hy', ha, rfl⟩ := hU
    obtain ⟨hsign, hscale⟩ :=
      (adaptedSigns V Z hz).2 R c B π y' hperm hy'.root_hom ha
    obtain ⟨hmem, p, hl, hu, hsq, -⟩ := @endoscopicLabel F K _ _ _ (K ≃ₐ[F] K) _ _ _
      L.n L.group B H _ _ d q I _ _ _ P hred b δ j D.rootEmbedding y' s V
      (a.scLattice K) _ (torusAction F K a.scTorus) f e π hB hy' hm he hπ hp hsign
    refine ⟨hmem, fun i => (hy'.root_injective i.val i.property).comp ofAdd.injective,
      ?_, p, hl, hu, hsq⟩
    rintro U' ⟨Z', y'', hz', hy'', ha', rfl⟩
    exact (hscale Z' y'' hz' hy''.root_hom).mp ha'
  obtain ⟨U, hU⟩ := hQ
  exact ⟨hm, (hall U hU).1, hact, e, π, he, hp, hπ,
    common_label hy.injective hπ ⟨U, hU⟩ (fun u hu => (hall u hu).2)⟩

end Langlands.Endoscopy.Cover
