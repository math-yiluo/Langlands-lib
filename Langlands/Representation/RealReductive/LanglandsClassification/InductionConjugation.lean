import Langlands.Representation.RealReductive.LanglandsClassification
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

/-!
# Compact conjugation of normalized induction

Right translation by a compact conjugating element, followed by the inducing
equivalence, intertwines the induced Hilbert representations.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {P P' : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup} {ν' : P'.ComplexDual}

private theorem isSmoothAlong_translate_conjugation (k : G) (e : σ.Space ≃L[ℂ] σ'.Space)
    {F : G → σ.Space} (hF : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) (fun x => e (F (x * k))) := by
  obtain ⟨D, hD0, hDc, hDd⟩ := hF
  let a := R.adjoint k⁻¹
  refine ⟨fun l x => e (D (l.map a) (x * k)), funext fun x => ?_,
    fun l => e.continuous.comp ((hDc _).comp (continuous_id.mul continuous_const)),
    fun X l x => ?_⟩
  · change e (D [] (x * k)) = e (F (x * k))
    rw [hD0]
  · have harg (t : ℝ) :
        x * R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t) * k =
          (x * k) * R.coverOneParameter (MonoidHom.id G) (a X) (Multiplicative.ofAdd t) := by
      simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply, a,
        ← map_smul, R.exp_adjoint_eq, inv_inv]
      group
    rw [show (fun t => e (D (l.map a)
      (x * R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t) * k))) =
        (fun t => e (D (l.map a)
          ((x * k) * R.coverOneParameter (MonoidHom.id G) (a X) (Multiplicative.ofAdd t)))) from
      funext fun t => by rw [harg]]
    exact (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
      (hDd (a X) (l.map a) (x * k))

private theorem sectionTransport_mem (k : G)
    (hP : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj k).toMonoidHom)
    (hA : P.splitPart.map (R.ad k) = P'.splitPart)
    (hν : ∀ (H : P.splitPart) (H' : P'.splitPart), (H' : 𝔸) = R.ad k H → ν' H' = ν H)
    (hM : P'.zeroLeviSubgroup = P.zeroLeviSubgroup.map (MulAut.conj k).toMonoidHom)
    (e : σ.Space ≃L[ℂ] σ'.Space)
    (he : ∀ (m : P.zeroLeviSubgroup) (m' : P'.zeroLeviSubgroup),
      (m' : G) = MulAut.conj k m → ∀ x, e (σ.action m x) = σ'.action m' (e x))
    (F : P.normalizedInductionSmooth σ ν) :
    (fun x => e (F.1 (x * k))) ∈ P'.normalizedInductionSmooth σ' ν' := by
  have ⟨hN, hρ⟩ := parabolicConjugation (R := R) P P' k hP hA
  refine ⟨isSmoothAlong_translate_conjugation k e F.2.1, fun x m' H' n' => ?_⟩
  obtain ⟨H, rfl⟩ := (ParabolicPair.conjugateSplitEquiv P hA).surjective H'
  let H' := ParabolicPair.conjugateSplitEquiv P hA H
  have hm' : (m' : G) ∈ P.zeroLeviSubgroup.map (MulAut.conj k).toMonoidHom :=
    hM ▸ (P'.coverMIdHom m').property
  obtain ⟨m, hm, hmc⟩ := Subgroup.mem_map.mp hm'
  change MulAut.conj k m = (m' : G) at hmc
  let m₀ : P.coverM (MonoidHom.id G) := ⟨m, hm⟩
  have hn' : (n' : G) ∈ P.nilradicalSubgroup.map (MulAut.conj k).toMonoidHom := by
    rw [hN, ← P'.coverN_id]
    exact n'.property
  obtain ⟨n, hn, hnc⟩ := Subgroup.mem_map.mp hn'
  change MulAut.conj k n = (n' : G) at hnc
  let n₀ : P.coverN (MonoidHom.id G) := ⟨n, P.coverN_id ▸ hn⟩
  have ha : P'.coverA (MonoidHom.id G) H' =
      MulAut.conj k (P.coverA (MonoidHom.id G) H) := by
    rw [P'.coverA_id, P.coverA_id, MulAut.conj_apply, ← R.exp_adjoint_eq]
    congr 1
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    exact ParabolicPair.coe_conjugateSplitEquiv hA H
  change e (F.1 ((x * (m' : G) * P'.coverA (MonoidHom.id G) H' * (n' : G)) * k)) = _
  have hx : (x * (m' : G) * P'.coverA (MonoidHom.id G) H' * (n' : G)) * k =
      (x * k) * (m₀ : G) * P.coverA (MonoidHom.id G) H * (n₀ : G) := by
    rw [← hmc, ha, ← hnc]
    simp only [MulAut.conj_apply]
    change (x * (k * m * k⁻¹) * (k * P.coverA (MonoidHom.id G) H * k⁻¹) *
      (k * n * k⁻¹)) * k = (x * k) * m * P.coverA (MonoidHom.id G) H * n
    group
  have hmi : ((P'.coverMIdHom m')⁻¹ : G) =
      MulAut.conj k ((P.coverMIdHom m₀)⁻¹ : P.zeroLeviSubgroup) := by
    change (m' : G)⁻¹ = MulAut.conj k m⁻¹
    rw [map_inv, hmc]
  rw [hx, F.2.2 (x * k) m₀ H n₀, map_smul,
    hν H H' (ParabolicPair.coe_conjugateSplitEquiv hA H), hρ H]
  congr 1
  exact he _ _ hmi _

private def transportLp (k : R.maximalCompact) (e : σ.Space ≃L[ℂ] σ'.Space) :
    Lp σ.Space 2 R.maximalCompactHaar →L[ℂ] Lp σ'.Space 2 R.maximalCompactHaar :=
  (e.toContinuousLinearMap.compLpL 2 R.maximalCompactHaar).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (· * k)
      (R.measurePreserving_mul_right_maximalCompactHaar k)).toContinuousLinearMap

private theorem coeFn_transportLp (k : R.maximalCompact) (e : σ.Space ≃L[ℂ] σ'.Space)
    (f : Lp σ.Space 2 R.maximalCompactHaar) :
    transportLp k e f =ᵐ[R.maximalCompactHaar] fun x => e (f (x * k)) := by
  let h := R.measurePreserving_mul_right_maximalCompactHaar k
  have h₁ := e.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := R.maximalCompactHaar)
    (Lp.compMeasurePreserving (· * k) h f)
  have h₂ := Lp.coeFn_compMeasurePreserving f h
  exact h₁.trans (h₂.mono fun _ hx => congrArg e hx)

private theorem transportLp_inverse (k : R.maximalCompact) (e : σ.Space ≃L[ℂ] σ'.Space)
    (f : Lp σ.Space 2 R.maximalCompactHaar) :
    transportLp k⁻¹ e.symm (transportLp k e f) = f := by
  apply Lp.ext
  refine (coeFn_transportLp k⁻¹ e.symm (transportLp k e f)).trans ?_
  have h := (R.measurePreserving_mul_right_maximalCompactHaar k⁻¹).quasiMeasurePreserving.ae_eq_comp
    (coeFn_transportLp k e f)
  filter_upwards [h] with x hx
  change transportLp k e f (x * k⁻¹) = e (f ((x * k⁻¹) * k)) at hx
  rw [hx, e.symm_apply_apply, inv_mul_cancel_right]

private theorem transportLp_restrict (k : R.maximalCompact)
    (e : σ.Space ≃L[ℂ] σ'.Space) (F : P.normalizedInductionSmooth σ ν)
    (F' : P'.normalizedInductionSmooth σ' ν') (hF' : ∀ x, F'.1 x = e (F.1 (x * (k : G)))) :
    transportLp k e (P.normalizedInductionRestrict σ ν F) =
      P'.normalizedInductionRestrict σ' ν' F' := by
  apply Lp.ext
  refine (coeFn_transportLp k e _).trans ?_
  have h := (R.measurePreserving_mul_right_maximalCompactHaar k).quasiMeasurePreserving.ae_eq_comp
    (P.coeFn_normalizedInductionRestrict σ ν F)
  filter_upwards [h, P'.coeFn_normalizedInductionRestrict σ' ν' F'] with x hx hx'
  change (P.normalizedInductionRestrict σ ν F) (x * k) = F.1 ((x : G) * (k : G)) at hx
  rw [hx, hx', hF']

private def inductionTransport (k : R.maximalCompact)
    (e : σ.Space ≃L[ℂ] σ'.Space)
    (h : ∀ F : P.normalizedInductionSmooth σ ν,
      (fun x => e (F.1 (x * (k : G)))) ∈ P'.normalizedInductionSmooth σ' ν') :
    P.normalizedInductionSpace σ ν →L[ℂ] P'.normalizedInductionSpace σ' ν' := by
  have hmap : Set.MapsTo (transportLp k e) (LinearMap.range (P.normalizedInductionRestrict σ ν))
      (LinearMap.range (P'.normalizedInductionRestrict σ' ν')) := by
    rintro _ ⟨F, rfl⟩
    exact ⟨⟨_, h F⟩, (transportLp_restrict k e F ⟨_, h F⟩ (fun _ => rfl)).symm⟩
  exact (transportLp k e).restrict (p := P.normalizedInductionSpace σ ν)
    (q := P'.normalizedInductionSpace σ' ν')
    (fun _ hx => (hmap.closure (transportLp k e).continuous) hx)

private theorem inductionTransport_embed (k : R.maximalCompact) (e : σ.Space ≃L[ℂ] σ'.Space)
    (h : ∀ F : P.normalizedInductionSmooth σ ν,
      (fun x => e (F.1 (x * (k : G)))) ∈ P'.normalizedInductionSmooth σ' ν')
    (F : P.normalizedInductionSmooth σ ν) :
    inductionTransport k e h (P.normalizedInductionEmbed σ ν F) =
      P'.normalizedInductionEmbed σ' ν' ⟨_, h F⟩ :=
  Subtype.ext (transportLp_restrict k e F ⟨_, h F⟩ (fun _ => rfl))

private theorem inductionTransport_commutes (k : R.maximalCompact) (e : σ.Space ≃L[ℂ] σ'.Space)
    (h : ∀ F : P.normalizedInductionSmooth σ ν,
      (fun x => e (F.1 (x * (k : G)))) ∈ P'.normalizedInductionSmooth σ' ν')
    (g : G) (f : (P.normalizedInduction σ ν).Space) :
    inductionTransport k e h ((P.normalizedInduction σ ν).action g f) =
      (P'.normalizedInduction σ' ν').action g (inductionTransport k e h f) := by
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
    ((inductionTransport k e h).continuous.comp ((P.normalizedInduction σ ν).action g).continuous)
    (((P'.normalizedInduction σ' ν').action g).continuous.comp (inductionTransport k e h).continuous)
    (funext fun F => ?_)) f
  change inductionTransport k e h ((P.normalizedInduction σ ν).action g
    (P.normalizedInductionEmbed σ ν F)) =
      (P'.normalizedInduction σ' ν').action g
        (inductionTransport k e h (P.normalizedInductionEmbed σ ν F))
  rw [P.normalizedInduction_action_embed, inductionTransport_embed, inductionTransport_embed,
    P'.normalizedInduction_action_embed]
  apply congrArg (P'.normalizedInductionEmbed σ' ν')
  exact Subtype.ext (funext fun x => congrArg (fun y => e (F.1 y)) (mul_assoc g⁻¹ x (k : G)).symm)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem subgroup_conj_inv (k : G) {S T : Subgroup G}
    (h : T = S.map (MulAut.conj k).toMonoidHom) : S = T.map (MulAut.conj k⁻¹).toMonoidHom := by
  rw [h, Subgroup.map_map]
  have hc : (MulAut.conj k⁻¹).toMonoidHom.comp (MulAut.conj k).toMonoidHom =
      MonoidHom.id G := MonoidHom.ext fun x => by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hc, Subgroup.map_id]

/-- Compact-conjugate data give equivalent normalized induced Hilbert representations. -/
def InductionConjugationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual),
    IsKConjugateLanglandsData P σ ν P' σ' ν' →
    (P.normalizedInduction σ ν).IsEquivalent (P'.normalizedInduction σ' ν')

theorem inductionConjugation : InductionConjugationStatement.{u, v, w} R := by
  intro P σ ν P' σ' ν' h
  obtain ⟨k, hP, hA, hν, hM, e, he⟩ := h
  have hAinv : P'.splitPart.map (R.ad ((k : G)⁻¹)) = P.splitPart := by
    rw [← hA, ← Submodule.map_comp]
    have hid : (R.ad ((k : G)⁻¹)).comp (R.ad k) = LinearMap.id := LinearMap.ext
      (fun X => by rw [LinearMap.comp_apply, ← R.ad_mul, inv_mul_cancel, R.ad_one, LinearMap.id_apply])
    rw [hid, Submodule.map_id]
  have hνinv (H' : P'.splitPart) (H : P.splitPart)
      (hH : (H : 𝔸) = R.ad ((k : G)⁻¹) H') : ν H = ν' H' := by
    symm
    apply hν
    rw [hH, ← R.ad_mul, mul_inv_cancel, R.ad_one]
  have heinv (m' : P'.zeroLeviSubgroup) (m : P.zeroLeviSubgroup)
      (hm : (m : G) = MulAut.conj ((k : G)⁻¹) m') (x : σ'.Space) :
      e.symm (σ'.action m' x) = σ.action m (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he m m' ?_, e.apply_symm_apply]
    change (m' : G) = MulAut.conj (k : G) (m : G)
    rw [hm, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
    group
  let hfor := sectionTransport_mem (k : G) hP hA hν hM e he
  let hinv := sectionTransport_mem ((k : G)⁻¹) (subgroup_conj_inv (k : G) hP)
    hAinv hνinv (subgroup_conj_inv (k : G) hM) e.symm heinv
  let T := inductionTransport k e hfor
  let S := inductionTransport k⁻¹ e.symm hinv
  let E : (P.normalizedInduction σ ν).Space ≃L[ℂ] (P'.normalizedInduction σ' ν').Space :=
    { toLinearEquiv :=
        { T.toLinearMap with
          invFun := S
          left_inv := fun f => Subtype.ext (transportLp_inverse k e f.1)
          right_inv := fun f => Subtype.ext (by
            change transportLp k e (transportLp k⁻¹ e.symm f.1) = f.1
            simpa only [inv_inv, ContinuousLinearEquiv.symm_symm] using
              transportLp_inverse k⁻¹ e.symm f.1) }
      continuous_toFun := T.continuous
      continuous_invFun := S.continuous }
  exact ⟨E, inductionTransport_commutes k e hfor⟩

end Langlands.RealReductive
