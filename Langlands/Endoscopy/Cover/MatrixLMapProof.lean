import Langlands.Endoscopy.Cover.MatrixLMap
import Langlands.Endoscopy.Cover.MatrixCorrectionProof
import Langlands.Endoscopy.Cover.CentralDefectProof
import Langlands.Endoscopy.Cover.SectionTwistProof

/-! # The map to the ambient matrix group and its transitions -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.Topology Generic Parameter Multiplicative CoveredLGroup
open scoped SemidirectProduct

namespace MatrixLMap

universe u

variable {Γ Y N M : Type u} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup Y] [AddCommGroup N] [AddCommGroup M] {ρ : Representation ℤ Γ Y}
  {τ : Representation ℤ Γ N} {υ : Representation ℤ Γ M}
  {f : τ.IntertwiningMap ρ} {g : ρ.IntertwiningMap υ}

omit [TopologicalSpace Γ] in
private theorem pull_embedding (hg : Function.Surjective g.toLinearMap) :
    IsEmbedding (analyticPull g) := by
  choose d hd using hg
  let r := fun a : AnalyticDual ρ => fun m => AnalyticDual.coordinates ρ a (d m)
  have hr : Continuous r := continuous_pi fun m => (continuous_apply (d m)).comp
    (show Continuous (AnalyticDual.coordinates ρ) from continuous_induced_dom)
  apply IsEmbedding.of_comp (analyticPull g).continuous hr
  have h : r ∘ analyticPull g = AnalyticDual.coordinates υ := by
    funext a m
    change AnalyticDual.character υ a (ofAdd (g.toLinearMap (d m))) = _
    rw [hd]
    rfl
  change IsEmbedding (r ∘ analyticPull g)
  rw [h]
  refine ⟨⟨rfl⟩, ?_⟩
  intro a b he
  apply (AnalyticDual.character υ).injective
  exact MonoidHom.ext fun x => congrFun he x.toAdd

omit [TopologicalSpace Γ] in
private theorem lift_character (hg : Function.Surjective g.toLinearMap)
    (hex : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap)
    (a : DualPoints Y) (ha : adjointMap f a = 1) : ∃ d, adjointMap g d = a := by
  let π := g.toLinearMap.toAddMonoidHom.toMultiplicative
  have hπ : Function.Surjective π := by
    intro m
    obtain ⟨y,hy⟩ := hg m.toAdd
    exact ⟨ofAdd y, congrArg ofAdd hy⟩
  have hker : π.ker ≤ a.ker := by
    intro y hy
    have h : y.toAdd ∈ LinearMap.ker g.toLinearMap := congrArg toAdd (MonoidHom.mem_ker.mp hy)
    rw [hex] at h
    obtain ⟨n,hn⟩ := h
    have he := DFunLike.congr_fun ha (ofAdd n)
    change a (ofAdd (f.toLinearMap n)) = 1 at he
    rw [hn] at he
    exact he
  refine ⟨π.liftOfSurjective hπ ⟨a,hker⟩, MonoidHom.ext fun y => ?_⟩
  exact π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨a,hker⟩ y

omit [TopologicalSpace Γ] in
private theorem centre {H : Type*} [Group H] [TopologicalSpace H] (J : DualPoints Y →* H)
    (hg : Function.Surjective g.toLinearMap)
    (hex : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap)
    (he : IsEmbedding (fun a : AnalyticDual ρ => J (AnalyticDual.character ρ a)))
    (hz : ∀ h : H, h ∈ Subgroup.center H ↔ ∃ a, adjointMap f a = 1 ∧ J a = h) :
    ∃ C : AnalyticDual υ →ₜ* H, IsEmbedding C ∧ C.toMonoidHom.range = Subgroup.center H ∧
      ∀ z, C z = J (adjointMap g (AnalyticDual.character υ z)) := by
  let i : AnalyticDual ρ →ₜ* H := {
    toFun a := J (AnalyticDual.character ρ a)
    map_one' := by rw [map_one (AnalyticDual.character ρ), map_one J]
    map_mul' a b := by rw [map_mul (AnalyticDual.character ρ), map_mul J]
    continuous_toFun := he.continuous }
  let C := i.comp (analyticPull g)
  refine ⟨C, he.comp (pull_embedding hg), ?_, fun _ => rfl⟩
  apply Subgroup.ext
  intro h
  rw [hz]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨adjointMap g (AnalyticDual.character υ z), ?_, rfl⟩
    apply MonoidHom.ext
    intro n
    have h : g.toLinearMap (f.toLinearMap n.toAdd) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hex]
      exact ⟨n.toAdd,rfl⟩
    change AnalyticDual.character υ z (ofAdd (g.toLinearMap (f.toLinearMap n.toAdd))) = 1
    rw [h, ofAdd_zero, map_one]
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨d,rfl⟩ := lift_character hg hex a ha
    exact ⟨(AnalyticDual.character υ).symm d, rfl⟩

variable {B : MatrixLGroup Γ} {L : Subgroup (ComplexGL B.n × Γ)}
  {j : DualPoints Y →* ComplexGL B.n} {m : Γ → ComplexGL B.n}
  {hj : ∀ a, j a ∈ B.dual} {hm : ∀ w, (m w, w) ∈ B.group}
  {θ : Γ →* MulAut B.dual} {A : DualExtension υ (ContinuousMonoidHom.id Γ) (splitDualRow θ)}
  {t t' : TwoCocycle υ} {l k : Γ → DualPoints Y}

private theorem coords {e : CoveredLGroup A t ≃ₜ* B.group}
    (he : RealizesSection (matrixSection B hj hm l) e) (x : CoveredLGroup A t) :
    (e x).val = (x.val.left.val * (j (l x.val.right))⁻¹ * m x.val.right, x.val.right) := by
  rw [he]
  change (x.val.left.val * ((j (l x.val.right))⁻¹ * m x.val.right), 1 * x.val.right) = _
  rw [mul_assoc, one_mul]

private theorem ambient (hB : B.group ≤ L) {e : CoveredLGroup A t ≃ₜ* B.group}
    (he : RealizesSection (matrixSection B hj hm l) e) :
    (∃! ξ : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ) ∧
    ∀ ξ : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ →
      IsEmbedding ξ ∧ (L.subtype.comp ξ.toMonoidHom).range = B.group ∧
      ∀ x, (ξ x).val = (e x).val := by
  let ξ : CoveredLGroup A t →ₜ* L := ⟨(Subgroup.inclusion hB).comp e.toMonoidHom,
    (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  have hξ : IsMatrixLMap j m l ξ := coords he
  have hu : ∀ ξ' : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ' → ξ' = ξ :=
    fun ξ' hξ' => ContinuousMonoidHom.ext fun x => Subtype.ext ((hξ' x).trans (hξ x).symm)
  refine ⟨⟨ξ,hξ,hu⟩, ?_⟩
  intro ξ' hξ'
  rw [hu ξ' hξ']
  refine ⟨?_, ?_, fun _ => rfl⟩
  · apply (show IsEmbedding (Subtype.val : L → _) from .subtypeVal).of_comp_iff.mp
    exact (show IsEmbedding (Subtype.val : B.group → _) from .subtypeVal).comp
      e.toHomeomorph.isEmbedding
  · apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hy
      exact ⟨e.symm ⟨y,hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)⟩

private theorem compare_sections (hc : ∀ z, A.center z =
    matrixTorus B hj (adjointMap g (AnalyticDual.character υ z))) {b : Γ → AnalyticDual υ}
    (hb : ∀ w, adjointMap g (AnalyticDual.character υ (b w)) = (l w)⁻¹ * k w) (w : Γ) :
    matrixSection B hj hm l w = (matrixRow B hm).inl (A.center (b w)) *
      matrixSection B hj hm k w := by
  rw [hc, hb]
  apply Subtype.ext
  apply Prod.ext
  · change (j (l w))⁻¹ * m w = j ((l w)⁻¹ * k w) * ((j (k w))⁻¹ * m w)
    rw [map_mul j, map_inv j, ← mul_assoc, mul_inv_cancel_right]
  · exact (one_mul w).symm

private theorem factor_eq {p : HyperCocycle f}
    (hc : ∀ z, A.center z = matrixTorus B hj (adjointMap g (AnalyticDual.character υ z)))
    (ht : IsCentralFactor g p l t) (w v : Γ) :
    A.center (factor (.id Γ) t w v) =
      matrixTorus B hj (correctedFactor ρ (HyperCocycle.fst f p) l w v) := by
  rw [hc]
  exact congrArg (matrixTorus B hj) (ht w v)

private theorem transport {ξ : CoveredLGroup A t →ₜ* L} {ξ' : CoveredLGroup A t' →ₜ* L}
    {e : CoveredLGroup A t ≃ₜ* B.group} {e' : CoveredLGroup A t' ≃ₜ* B.group}
    (hx : ∀ x, (ξ x).val = (e x).val) (hx' : ∀ x, (ξ' x).val = (e' x).val)
    {b : Γ → AnalyticDual υ} (hb : IsLocallyConstant b)
    (h1 : b 1 = 1)
    (hb' : ∀ w, adjointMap g (AnalyticDual.character υ (b w)) = (l w)⁻¹ * k w)
    (hc : IsTransition (.id Γ) t t' (centralCochain (.id Γ) b hb))
    (h : ∃! T : CoveredLGroup A t ≃ₜ* CoveredLGroup A t',
      (∀ x, (T x).val = κ A (b (projection A t x)) * x.val) ∧ ∀ x, e' (T x) = e x) :
    MatrixLMapTransition g l k ξ ξ' := by
  obtain ⟨T, ⟨hT, hT'⟩, hu⟩ := h
  refine ⟨b, hb, h1, hb', hc, T, ⟨hT, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    rw [hx', hx, hT']
  · rintro R ⟨hR, hR'⟩
    refine hu R ⟨hR, fun x => Subtype.ext ?_⟩
    rw [← hx', ← hx, hR']

end MatrixLMap

open MatrixLMap

universe u

/-- The corrected maps identify the covered L-groups with the specified
full subgroup, compatibly with the system of transitions. -/
theorem matrixLMap : MatrixLMapStatement.{u} := by
  intro Γ Y N M I _ _ _ _ _ _ _ ρ τ υ f g e π B L j m U p hj hm J hB hρ hf hg hex hp hl ha hu he hz
  obtain ⟨hlift, hfac, hchange⟩ := centralDefect.{u,u,u,u} f g hρ hf hg hex p
  refine ⟨hlift, ?_⟩
  obtain ⟨l₀, h₀⟩ := hlift
  obtain ⟨hi, hr, θ, ⟨hθ, htor, hs⟩, _⟩ := matrixCorrection f e π B j m U p hj hm hp hl ha hu
    (fun a h => (hz _).mpr ⟨a,h,rfl⟩) ⟨l₀,h₀.1,h₀.2.2⟩
  obtain ⟨C, hC, hZ, hval⟩ := centre J hg hex he hz
  have hact (w : Γ) (z : AnalyticDual υ) : θ w (C z) = C (w • z) := by
    rw [hval, htor, hval]
    exact congrArg (fun a => J (AnalyticDual.character ρ a)) (analyticPull_smul g w z).symm
  obtain ⟨htop, A, hA, _, hLaw, hreal⟩ :=
    sectionTwist.{u,u,0,u} (.id Γ) θ C hθ hC hZ hact
  have hc (z) : A.center z = J (adjointMap g (AnalyticDual.character υ z)) := by
    rw [hA, hval]
  refine ⟨θ, A, htop, hLaw, hc, htor, ?_⟩
  let S := matrixRow B hm
  let s := matrixSection B hj hm
  have hsf (l) (hl : IsAdjointLift p l) (t) (ht : IsCentralFactor g p l t) :
      HasSectionFactor A t (s l) := by
    obtain ⟨hcont, hconj, _, hmul⟩ := hs l hl.1 hl.2.2
    refine ⟨hcont, hconj, ?_⟩
    intro w v
    rw [factor_eq hc ht]
    exact hmul w v
  intro l h
  have hsl := hs l h.1 h.2.2
  refine ⟨hsl.2.1, hsl.2.2.1, hfac l h, ?_⟩
  intro t ht
  obtain ⟨⟨a, ra, _⟩, hprop⟩ := hreal S hi hr t (s l) (hsf l h t ht)
  have ham := ambient hB ra
  refine ⟨ham.1, ?_⟩
  intro ξ hξ
  obtain ⟨hemb, hrange, hx⟩ := ham.2 ξ hξ
  obtain ⟨hin, _, hproj, htrans⟩ := hprop a ra
  refine ⟨hemb, hrange, ?_, ?_, ?_⟩
  · intro h
    rw [hx, hin]
    rfl
  · intro x
    rw [hx]
    exact hproj x
  · intro k hk t' ht' ξ' hξ'
    obtain ⟨a',ra',_⟩ := (hreal S hi hr t' (s k) (hsf k hk t' ht')).1
    have hx' := ((ambient hB ra').2 ξ' hξ').2.2
    obtain ⟨b, ⟨hb,h1,hb',hct⟩,_⟩ := hchange l k h hk
    have htr := hct t t' ht ht' (ContinuousMonoidHom.id Γ)
    have hcmp : ∀ w, s l w = S.inl (A.center (b w)) * s k w :=
      compare_sections (hj := hj) (hm := hm) (A := A) (g := g) hc hb'
    have hT := htrans t' (s k) a' ra' (centralCochain (.id Γ) b hb) htr hcmp
    exact transport (g := g) (A := A) (e := a) (e' := a') hx hx' hb h1 hb' htr hT

end Langlands.Endoscopy.Cover
